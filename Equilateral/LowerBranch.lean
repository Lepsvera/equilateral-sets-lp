import Equilateral.LowerPayload

/-!
# A branch of the local chart

The system solution fixes one affine shift of the hidden word. This file
separates the phase into a channel sign, a marker sign, a common linear word,
and the quadratic form for the desired tag operation. In particular the
retained tag dual enters by simple translation.
-/

noncomputable section
open scoped Classical symmDiff
open Finset

namespace Equilateral.Lower.Frame

variable {K I E W D : Type} [AddCommGroup I] [Module Bit I] [AddCommGroup E] [Module Bit E]
  [Field W] [Field D] [Module Bit W] [Module Bit D] {m : ℕ}
  (A : Frame W D) (e : W ≃ₗ[Bit] Pack K I E)
  (b : D ≃ₗ[Bit] Bits m) (τ : Label W)

/-- Project the recovered field word to the embedded copy of W. -/
def decode : Space D →ₗ[Bit] Pack K I E :=
  binaryMap (fun y ↦ e (A.e.symm y.1.2.2).1) (by
    intro y z
    simp [A.e_symm_add])

@[simp] theorem decode_answer (u : W × W) (x : Pack K I E) :
    A.decode e (A.answer b τ u (e.symm x)) = x := by
  have h (w : W) : A.e.symm (A.φ w) = (w,0) := by
    rw [Equiv.symm_apply_eq]
    simp [A.expansion]
  simp [decode, h]

/-- A literal tag frequency, inserted into the raw word. -/
def tagLabel (ζ : Tag E) : Label (Space D) :=
  binaryMap (fun y ↦ polar ζ (A.decode e y).2.2.1) (by
    intro y z
    simp only [map_add, Prod.fst_add, Prod.snd_add, polar_add'])

/-- The part of the address contributed by the two hidden measurements. -/
def response (u : W × W) (η : Label (Space D)) : Label (Pack K I E) :=
  binaryMap (fun x ↦ τ (u.1 * e.symm x) + η (A.answer b τ u (e.symm x))) (by
    intro x y
    rw [map_add, mul_add, A.answer_add, map_add, map_add, add_add_add_comm])

variable [Fintype K]

/-- The two visible inputs for a fixed channel character. -/
def inputs (d : Label I) : Input D I :=
  fun y i ↦ (A.left e (A.decode e y) i, A.right e (A.decode e y) d)

/-- This linear form is independent of the channel and of the marker. -/
def wordLabel (u : W × W) (η : Label (Space D)) (t : Label D) (r : D) (y : Space D) :
    Label (Pack K I E) :=
  A.response e b τ u η + Pack.derivative (A.decode e y) + A.errorWord e (A.e u) r t

/-- The remaining constant is common to both markers in a mixed pairing. -/
def phaseConstant (u : W × W) (η : Label (Space D)) (t : Label D) (r : D) (y : Space D)
    (ζ : Tag E) (lookup : Bool) (d : Label I) : Bit :=
  let q := A.decode e y
  η y + A.response e b τ u η (Pack.offset q) + polar ζ q.2.2.1 +
  Pack.quad lookup (Pack.shift q) + d q.2.1.1 +
  A.errorWord e (A.e u) r t (Pack.shift q) + A.errorMarker e (A.e u) r q.2.1.1 +
    (t (A.right e 0 d / A.e u) + t (r / (A.selector lookup * A.e u ^ 2)))

omit [Fintype K] in
/-- The two shifts have been chosen so that the decoder and the tag operation
see the same translated coordinates. -/
theorem shifted_decode (u : W × W) (y : Space D) (x : Pack K I E) :
    A.decode e (y + A.answer b τ u (e.symm (x + Pack.offset (A.decode e y)))) =
    x + Pack.shift (A.decode e y) := by
  rw [map_add, A.decode_answer, add_comm, add_assoc, Pack.offset_shift]

omit [Fintype K] in
private theorem hidden_phase (u : W × W) (η : Label (Space D)) (ζ : Tag E)
    (y : Space D) (x : Pack K I E) :
    τ (u.1 * e.symm (x + Pack.offset (A.decode e y))) +
      (η + A.tagLabel e ζ) (y + A.answer b τ u (e.symm (x + Pack.offset (A.decode e y)))) =
    η y + A.response e b τ u η x + A.response e b τ u η (Pack.offset (A.decode e y)) +
      (polar ζ x.2.2.1 + polar ζ (A.decode e y).2.2.1) := by
  rw [LinearMap.add_apply, tagLabel, binaryMap_apply, A.shifted_decode]
  rw [map_add η, Prod.snd_add, Prod.snd_add, Prod.fst_add, polar_add']
  rw [add_assoc (η y) (A.response e b τ u η x), ← map_add (A.response e b τ u η)]
  simp only [response, binaryMap_apply, Pack.shift]
  abel

private theorem visible_split (u : W × W) (η : Label (Space D)) (σ : Label I)
    (t : Label D) (r : D) (y : Space D) (ζ : Tag E) (lookup : Bool) (d : Label I)
    (i : I) (x : Pack K I E) :
    A.visibleSign τ u (η + A.tagLabel e ζ) σ t r (A.selector lookup) (A.inputs e d)
      (y + A.answer b τ u (e.symm (x + Pack.offset (A.decode e y))))
      (i + (A.decode e y).2.1.1) (e.symm (x + Pack.offset (A.decode e y))) =
    (chi (A.decode e y).2.1.1 σ *
      walshSign (A.phaseConstant e b τ u η t r y ζ lookup d)) *
    (chi i (A.errorMarker e (A.e u) r) * chi i σ * chi i d) *
    walshSign (Pack.quad lookup x + A.wordLabel e b τ u η t r y x + polar ζ x.2.2.1) := by
  unfold visibleSign
  rw [A.hidden_phase e b τ u η ζ y x]
  simp only [inputs, A.shifted_decode, A.effective_split, Pack.quad_shift,
    chi, ← walshSign_add]
  congr 1
  simp only [wordLabel, phaseConstant, LinearMap.add_apply, map_add]
  abel

variable [Fintype I] [Fintype E]

/-- Dual coordinates of the common linear form. -/
def wordDual (u : W × W) (η : Label (Space D)) (t : Label D) (r : D) (y : Space D) :
    Pack.Dual K I E :=
  Pack.dual.symm (A.wordLabel e b τ u η t r y)

theorem wordDual_apply (u : W × W) (η : Label (Space D)) (t : Label D) (r : D)
    (y : Space D) (x : Pack K I E) :
    Pack.dual (A.wordDual e b τ u η t r y) x = A.wordLabel e b τ u η t r y x := by
  rw [wordDual, LinearEquiv.apply_symm_apply]

/-- The visible assignment for a profile in a single channel. -/
def amplitude (lookup : Bool) (S : I → Finset K) (P : I → Tag E → ℝ)
    (y : Space D) (i : I) (w : W) : ℝ :=
  Pack.payload lookup S P (A.decode e y) i (e w)

variable [Fintype W] [DecidableEq K]

omit [Fintype K] [Fintype I] [Fintype E] [DecidableEq K] [Fintype W] in
private theorem shifted_amplitude (u : W × W) (y : Space D) (lookup : Bool)
    (S : I → Finset K) (P : I → Tag E → ℝ) (i : I) (x : Pack K I E) :
    A.amplitude e lookup S P (y + A.answer b τ u (e.symm (x + Pack.offset (A.decode e y))))
      (i + (A.decode e y).2.1.1) (e.symm (x + Pack.offset (A.decode e y))) =
      Pack.core lookup (S i) (P i) x := by
  rw [amplitude, A.shifted_decode, LinearEquiv.apply_symm_apply, Pack.payload_core]

/-- The histogram condition is exact, including channels with zero entries. -/
theorem amplitude_histogram (lookup : Bool) (S : I → Finset K) (P : I → Tag E → ℝ) :
    ∃ v : Atom, ∀ y i, ∑ w, Equilateral.D (A.amplitude e lookup S P y i w) = v := by
  refine ⟨∑ p : Pack K I E, Equilateral.D
    (if Aperture.supp (S p.2.1.1) p.1 then P p.2.1.1 p.2.2.1 else 0), fun y i ↦ ?_⟩
  rw [← Pack.payload_histogram lookup S P (A.decode e y) i]
  exact e.toEquiv.sum_comp (fun p ↦ Equilateral.D (Pack.payload lookup S P (A.decode e y) i p))

/-- A branch, reindexed by its actual stage and independent word coordinates. -/
theorem branch_reindex (u : W × W) (η : Label (Space D)) (σ : Label I)
    (t : Label D) (r : D) (y : Space D) (ζ : Tag E) (lookup : Bool) (d : Label I)
    (S : I → Finset K) (P : I → Tag E → ℝ) :
    A.branch b τ u (η + A.tagLabel e ζ) σ t r (A.selector lookup) (A.inputs e d)
      (A.amplitude e lookup S P) y =
    ∑ i, ((chi (A.decode e y).2.1.1 σ *
        walshSign (A.phaseConstant e b τ u η t r y ζ lookup d)) *
      (chi i (A.errorMarker e (A.e u) r) * chi i σ * chi i d)) •
      ∑ x : Pack K I E,
        walshSign (Pack.quad lookup x + Pack.dual (A.wordDual e b τ u η t r y) x +
          polar ζ x.2.2.1) • Equilateral.D (Pack.core lookup (S i) (P i) x) := by
  rw [branch, ← Equiv.sum_comp (Equiv.addRight (A.decode e y).2.1.1)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← e.symm.toEquiv.sum_comp, ← Equiv.sum_comp (Equiv.addRight (Pack.offset (A.decode e y))),
    smul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [Equiv.coe_addRight, LinearEquiv.coe_toEquiv, A.visible_split,
    A.shifted_amplitude, A.wordDual_apply, smul_smul]

end Equilateral.Lower.Frame
