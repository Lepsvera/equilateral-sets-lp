import Equilateral.LowerPack
import Equilateral.Dilation

/-!
# The payload and its character sums

The same assignment has two useful forms. At zero macro, reindexing by a
visible-dependent translation proves that all histograms agree. At a nonzero
macro, the decoder output equals the hidden word plus a fixed offset. The
resulting sum factors into an ordinary aperture sum, a marker sum, and the
chosen operation on the two tags.
-/

noncomputable section

open scoped Classical symmDiff
open Finset

namespace Equilateral.Lower.Pack

variable {K I E : Type} [AddCommGroup I] [Module Bit I] [AddCommGroup E] [Module Bit E]

/-- Physical scalar at decoded visible word q, literal stage i and hidden word p. -/
def payload (lookup : Bool) (S : I → Finset K) (P : I → Tag E → ℝ)
    (q : Pack K I E) (i : I) (p : Pack K I E) : ℝ :=
  let j := i + (p.2.1.1 + q.2.1.1)
  let z := p.2.2.1 + q.2.2.1 + q.2.2.2
  if Aperture.supp (S j) p.1 then P j (if lookup then z else p.2.2.1) else 0

/-- A fixed simultaneous shift puts all the zero-macro payloads in the same order. -/
def pivot (lookup : Bool) (q : Pack K I E) (i : I) : Pack K I E :=
  (0, (i + q.2.1.1, 0), (if lookup then q.2.2.1 + q.2.2.2 else 0), 0)

theorem payload_pivot (lookup : Bool) (S : I → Finset K) (P : I → Tag E → ℝ)
    (q : Pack K I E) (i : I) (p : Pack K I E) :
    payload lookup S P q i (p + pivot lookup q i) =
      if Aperture.supp (S p.2.1.1) p.1 then P p.2.1.1 p.2.2.1 else 0 := by
  have hs : i + (p.2.1.1 + (i + q.2.1.1) + q.2.1.1) = p.2.1.1 := by
    rw [← add_assoc p.2.1.1, binary_cancel, add_left_comm, binary_double, add_zero]
  cases lookup <;>
    simp only [payload, pivot, Prod.fst_add, Prod.snd_add, hs, add_zero,
      Bool.false_eq_true, ↓reduceIte]
  rw [add_assoc (p.2.2.1 + _), binary_cancel]

/-- A nonzero branch has a single visible stage and two independent tags. -/
def core (lookup : Bool) (S : Finset K) (P : Tag E → ℝ) (x : Pack K I E) : ℝ :=
  if Aperture.supp S x.1 then P (if lookup then x.2.2.2 else x.2.2.1) else 0

theorem payload_core (lookup : Bool) (S : I → Finset K) (P : I → Tag E → ℝ)
    (e : Pack K I E) (i : I) (x : Pack K I E) :
    payload lookup S P (x + shift e) (i + e.2.1.1) (x + offset e) =
      core lookup (S i) (P i) x := by
  have hs : i + e.2.1.1 + (x.2.1.1 + (x.2.1.1 + e.2.1.1)) = i := by
    rw [← add_assoc x.2.1.1, binary_double, zero_add, binary_cancel]
  have hz : x.2.2.1 + (x.2.2.1 + e.2.2.1) + (x.2.2.2 + e.2.2.1) = x.2.2.2 := by
    rw [← add_assoc x.2.2.1, binary_double, zero_add, add_left_comm, binary_double, add_zero]
  simp only [payload, core, offset, shift, Prod.fst_add, Prod.snd_add, add_zero, hs, hz]

variable [Fintype K] [DecidableEq K] [Fintype I] [Fintype E]

theorem payload_histogram (lookup : Bool) (S : I → Finset K) (P : I → Tag E → ℝ)
    (q : Pack K I E) (i : I) :
    ∑ p, D (payload lookup S P q i p) = ∑ p : Pack K I E,
      D (if Aperture.supp (S p.2.1.1) p.1 then P p.2.1.1 p.2.2.1 else 0) := by
  rw [← Equiv.sum_comp (Equiv.addRight (pivot lookup q i))]
  simp only [Equiv.coe_addRight, payload_pivot]

/-- Dual coordinates of the word, represented by actual tags on the two
hyperbolic factors. -/
abbrev Dual (K I E : Type) [AddCommGroup I] [Module Bit I] [AddCommGroup E] [Module Bit E] :=
  Label (Aperture.Words K) × Tag I × Tag E × Tag E

def dual : Dual K I E ≃ₗ[Bit] Label (Pack K I E) :=
  ((LinearEquiv.refl Bit _).prodCongr
    (((tagDual I).prodCongr (((tagDual E).prodCongr (tagDual E)).trans
      (prodLabel (Tag E) (Tag E)))).trans
      (prodLabel (Tag I) (Tag E × Tag E)))).trans
    (prodLabel (Aperture.Words K) (Tag I × Tag E × Tag E))

omit [Fintype K] [DecidableEq K] in
theorem dual_apply (l : Dual K I E) (x : Pack K I E) :
    dual l x = l.1 x.1 +
      (polar l.2.1 x.2.1 + (polar l.2.2.1 x.2.2.1 + polar l.2.2.2 x.2.2.2)) := rfl

theorem sum_pack (f : Pack K I E → Atom) : ∑ x, f x =
    ∑ a : Aperture.Words K, ∑ j : Tag I, ∑ t : Tag E, ∑ z : Tag E, f (a,j,t,z) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

omit [DecidableEq K] in
private theorem sign_decompose (lookup : Bool) (l : Dual K I E) (ζ : Tag E)
    (a : Aperture.Words K) (j : Tag I) (t z : Tag E) :
    walshSign (quad lookup (a,j,t,z) + dual l (a,j,t,z) + polar ζ t) =
      walshSign (Aperture.phase a + l.1 a) *
        (walshSign (chirp j + polar l.2.1 j) *
          walshSign (tagPhase lookup t z +
            (polar (l.2.2.1 + ζ) t + polar l.2.2.2 z))) := by
  rw [← walshSign_add, ← walshSign_add, dual_apply, quad, polar_add]
  congr 1
  abel

/-- The three independent character sums factor with exact magnitudes. -/
theorem core_sum (lookup : Bool) (S Z : Finset K) (P : Tag E → ℝ)
    (l : Dual K I E) (ζ : Tag E) :
    (∑ x : Pack K I E, walshSign (quad lookup x + dual l x + polar ζ x.2.2.1) •
      D (core lookup (S ∆ Z) P x)) =
    ((2 : ℝ) ^ (S ∆ Z).card * (Aperture.sign l.1 S * Aperture.sign l.1 Z)) •
      (((Fintype.card I : ℝ) * walshSign (chirp l.2.1)) •
        ((tagGain E lookup * tagSign lookup (l.2.2.1 + ζ) l.2.2.2) •
          readTag lookup P (l.2.2.1 + ζ))) := by
  rw [sum_pack]
  simp only [sign_decompose]
  have h (a : Aperture.Words K) :
      (∑ j : Tag I, ∑ t : Tag E, ∑ z : Tag E,
        (walshSign (Aperture.phase a + l.1 a) *
          (walshSign (chirp j + polar l.2.1 j) *
            walshSign (tagPhase lookup t z +
              (polar (l.2.2.1 + ζ) t + polar l.2.2.2 z)))) •
          D (core lookup (S ∆ Z) P (a,j,t,z))) =
      (if Aperture.supp (S ∆ Z) a then walshSign (Aperture.phase a + l.1 a) else 0) •
        (((Fintype.card I : ℝ) * walshSign (chirp l.2.1)) •
          ((tagGain E lookup * tagSign lookup (l.2.2.1 + ζ) l.2.2.2) •
            readTag lookup P (l.2.2.1 + ζ))) := by
    by_cases ha : Aperture.supp (S ∆ Z) a
    · simp only [core, ite_eq_left ha, mul_smul, ← smul_sum, ← sum_smul,
        tag_sum, tag_gauss]
    · simp [core, ha]
  simp_rw [h]
  rw [← sum_smul, Aperture.aperture_switch]

end Equilateral.Lower.Pack
