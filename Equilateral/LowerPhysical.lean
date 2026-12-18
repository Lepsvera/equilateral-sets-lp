import Equilateral.LowerAddress

/-!
# Evaluating the physical table on the nonzero macro frequencies

Visible bits determine a field product and the amplitude assigned at a hidden
word. Summing first in the two multipliers eliminates them. The visible
decoder can then be translated by its particular solution, leaving either
one or at most two terms.
-/

noncomputable section

open scoped Classical
open Finset

namespace Equilateral.Lower

variable {X Y R S : Type} [AddCommGroup X] [Module Bit X] [AddCommGroup Y] [Module Bit Y]

theorem binary_double (x : X) : x + x = 0 := by
  rw [← two_nsmul]
  exact ZModModule.char_nsmul_eq_zero 2 x

theorem binary_cancel (x y : X) : x + y + y = x := by rw [add_assoc, binary_double, add_zero]

theorem binary_shift (x y z : X) : x + y = z ↔ x = z + y := by
  constructor <;> intro h
  · rw [← h, binary_cancel]
  · rw [h, binary_cancel]

private def pairLabel (e : R ≃ Label X) (f : S ≃ Label Y) :
    R × S ≃ Label (X × Y) :=
  (e.prodCongr f).trans (prodLabel X Y).toEquiv

namespace Frame

variable {W D I : Type} [Field W] [Field D] [Module Bit W] [Module Bit D]
    [AddCommGroup I] [Module Bit I] {m : ℕ}

/-- The last three visible words are multipliers and an auxiliary field input. -/
abbrev Auxiliary (D : Type) [Field D] [Module Bit D] := Label (Space D) × D × Label D

abbrev Visible (D I : Type) [Field D] [Module Bit D] := Space D × I × Auxiliary D

abbrev Raw (D I : Type) [Field D] [Module Bit D] [AddCommGroup I] [Module Bit I] :=
  Label (Space D) × Label I × Space D × Label D × D

abbrev Freq (W D I : Type) [Field D] [Module Bit D] [AddCommGroup I] [Module Bit I] :=
  (W × W) × Raw D I

variable [Fintype D] [Fintype I]

/-- Reassemble the visible data as one label in the dual of the raw frequency space. -/
def visibleLabel : Visible D I ≃ Label (Raw D I) :=
  pairLabel (Module.evalEquiv Bit (Space D)).toEquiv
    (pairLabel (Module.evalEquiv Bit I).toEquiv
      (pairLabel (Equiv.refl (Label (Space D)))
        (pairLabel (Module.evalEquiv Bit D).toEquiv (Equiv.refl (Label D)))))

theorem visibleLabel_apply (η : Label (Space D)) (σ : Label I) (ξ : Space D)
    (t : Label D) (r : D) (y : Space D) (i : I) (α : Label (Space D)) (U : D) (β : Label D) :
    visibleLabel (y,i,α,U,β) (η,σ,ξ,t,r) = η y + (σ i + (α ξ + (t U + β r))) := rfl

variable (A : Frame W D) (b : D ≃ₗ[Bit] Bits m) (τ : Label W)
    [CharP D 2]

/-- The product can depend on the visible solution and on the visible stage word. -/
abbrev Input (D I : Type) [Field D] [Module Bit D] := Space D → I → Label D × D

def offset (c : D) (B : Input D I) (v : Visible D I) : Label (W × W) :=
  let y := v.1
  let i := v.2.1
  let α := v.2.2.1
  let U := v.2.2.2.1
  let β := v.2.2.2.2
  binaryMap (fun u ↦ α (A.sys b u y) + productPhase c (B y i).1 (B y i).2 U β (A.e u)) (by
    intro u u'
    rw [A.sys_add, A.e_add, map_add, map_add, add_add_add_comm])

def address (c : D) (B : Input D I) (v : Visible D I) (w : W) : Label (W × W) :=
  A.offset b c B v + A.hidden τ v.2.2.1 w

/-- The actual physical table, with a single real value at each address. -/
def table [Fintype W] (c : D) (B : Input D I) (P : Space D → I → W → ℝ) : Label (Freq W D I) → ℝ :=
  assign visibleLabel (A.address b τ c B) (fun v ↦ P v.1 v.2.1)

omit [Fintype D] [Fintype I] [AddCommGroup I] [Module Bit I] in
theorem address_injective [CharP W 2] (hτ : τ 1 = 1)
    (c : D) (B : Input D I) (v : Visible D I) :
    Function.Injective (A.address b τ c B v) :=
  A.addresses_injective τ hτ _ _

omit [Fintype D] [Fintype I] in
/-- The effective phase after eliminating both multipliers. -/
def visibleSign (u : W × W) (η : Label (Space D)) (σ : Label I) (t : Label D)
    (r c : D) (B : Input D I) (y : Space D) (i : I) (w : W) : ℝ :=
  walshSign (τ (u.1*w) + η y + σ i + effective (A.e u) c (B y i).1 (B y i).2 r t)

private theorem separate_phase (u : W × W)
    (η : Label (Space D)) (σ : Label I) (ξ : Space D) (t : Label D)
    (r c : D) (B : Input D I) (y : Space D) (i : I) (w : W)
    (α : Label (Space D)) (U : D) (β : Label D) :
    chi u (A.address b τ c B (y,i,α,U,β) w) *
        chi (η,σ,ξ,t,r) (visibleLabel (y,i,α,U,β)) =
      walshSign (τ (u.1*w) + η y + σ i) *
        (chi (A.sys b u y + A.source τ u w) α * chi ξ α) *
        (walshSign (productPhase c (B y i).1 (B y i).2 U β (A.e u)) * chi U t * chi r β) := by
  simp only [chi, visibleLabel_apply, address, offset, LinearMap.add_apply, binaryMap_apply, hidden,
    map_add, walshSign_add]
  ring

/-- Only solutions of the affine system remain in the sum. -/
theorem auxiliary_sum {u : W × W} (hu : u ≠ 0)
    (η : Label (Space D)) (σ : Label I) (ξ : Space D) (t : Label D)
    (r : D) {c : D} (hc : c ≠ 0) (B : Input D I) (y : Space D) (i : I) (w : W) :
    (∑ a : Auxiliary D, chi u (A.address b τ c B (y,i,a) w) *
        chi (η,σ,ξ,t,r) (visibleLabel (y,i,a))) =
      if A.sys b u y = ξ + A.source τ u w then
        (Fintype.card (Space D) : ℝ) * Fintype.card D * A.visibleSign τ u η σ t r c B y i w
      else 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, A.separate_phase b τ, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum, chi_orthogonal_label, product_sum (A.e_ne_zero hu) hc,
    binary_shift]
  split
  · simp only [visibleSign, walshSign_add]
    ring
  · simp

variable [Fintype W] [CharP W 2]

/-- At zero macro, a common histogram suffices to kill every nonconstant row. -/
theorem table_zero_macro (hτ : τ 1 = 1) (c : D) (B : Input D I)
    (P : Space D → I → W → ℝ) (v : Atom) (hv : ∀ y i, ∑ w, Equilateral.D (P y i w) = v)
    {f : Raw D I} (hf : f ≠ 0) :
    row (A.table b τ c B P) (0,f) = 0 :=
  row_assign_zero visibleLabel _ (A.address_injective b τ hτ c B)
    (fun z ↦ P z.1 z.2.1) v (fun z ↦ hv z.1 z.2.1) hf

omit [Fintype W] [Fintype I] in
def solutions (u : W × W) (ξ : Space D) : Finset (Space D) :=
  univ.filter fun y ↦ A.sys b u y = ξ

omit [Fintype W] [Fintype I] [CharP W 2] in
theorem solutions_card {u : W × W} (hu : u ≠ 0) (ξ : Space D) :
    (A.solutions b u ξ).card ≤ 2 := by
  simpa [solutions, Fintype.card_subtype] using A.card_solutions b hu ξ

omit [Fintype W] [Fintype I] [CharP W 2] in
theorem solutions_singleton {u : W × W} (hs : u.2 ≠ 0) (ξ : Space D) :
    ∃ y, A.solutions b u ξ = {y} := by
  obtain ⟨y, hy⟩ := (A.sys_bijective b hs).surjective ξ
  refine ⟨y, ?_⟩
  ext x
  simp [solutions, ← hy, (A.sys_bijective b hs).injective.eq_iff]

omit [AddCommGroup I] [Module Bit I] in
private theorem translate_sum {u : W × W} (hu : u ≠ 0) (ξ : Space D)
    (H : Space D → I → W → Atom) :
    (∑ y, ∑ i, ∑ w, if A.sys b u y = ξ + A.source τ u w then H y i w else 0) =
      ∑ y ∈ A.solutions b u ξ, ∑ i, ∑ w, H (y + A.answer b τ u w) i w := by
  rw [solutions, sum_filter]
  simp only [ite_sum_zero]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun y i ↦
    ∑ w, if A.sys b u y = ξ then H (y + A.answer b τ u w) i w else 0)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm, sum_comm (f := fun y w ↦
    if A.sys b u y = ξ then H (y + A.answer b τ u w) i w else 0)]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.addRight (A.answer b τ u w))]
  simp only [Equiv.coe_addRight, A.translate_solution b τ hu]

/-- Contribution of a single solution of the homogeneous address constraints. -/
def branch (u : W × W) (η : Label (Space D)) (σ : Label I) (t : Label D)
    (r c : D) (B : Input D I) (P : Space D → I → W → ℝ) (y : Space D) : Atom :=
  ∑ i : I, ∑ w : W,
    A.visibleSign τ u η σ t r c B (y + A.answer b τ u w) i w •
      Equilateral.D (P (y + A.answer b τ u w) i w)

/-- The normalization is common to all channels. -/
def normalizer (W D I : Type) [Field W] [Field D] [Module Bit D] [AddCommGroup I]
    [Module Bit I] [Fintype W] [Fintype D] [Fintype I] : ℝ :=
  (Fintype.card (Freq W D I) : ℝ)⁻¹ *
    ((Fintype.card (Space D) : ℝ) * Fintype.card D)

theorem table_row (hτ : τ 1 = 1) {u : W × W} (hu : u ≠ 0)
    (η : Label (Space D)) (σ : Label I) (ξ : Space D) (t : Label D)
    (r : D) {c : D} (hc : c ≠ 0) (B : Input D I) (P : Space D → I → W → ℝ) :
    row (A.table b τ c B P) (u,η,σ,ξ,t,r) =
    normalizer W D I • ∑ y ∈ A.solutions b u ξ, A.branch b τ u η σ t r c B P y := by
  rw [table, row_assign _ _ (A.address_injective b τ hτ c B), normalizer, mul_smul]
  congr 1
  let H (y : Space D) (i : I) (w : W) : Atom :=
    A.visibleSign τ u η σ t r c B y i w • Equilateral.D (P y i w)
  change _ = _ • ∑ y ∈ A.solutions b u ξ, ∑ i, ∑ w, H (y + A.answer b τ u w) i w
  rw [← A.translate_sum b τ hu ξ H, Fintype.sum_prod_type, Finset.smul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm, Finset.smul_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  dsimp only
  rw [← Finset.sum_smul, A.auxiliary_sum b τ hu η σ ξ t r hc]
  split <;> simp [H, smul_smul]

end Frame

end Equilateral.Lower
