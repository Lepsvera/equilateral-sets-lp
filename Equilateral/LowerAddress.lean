import Equilateral.LowerDecode
import Equilateral.Field

/-!
# Assigning a single scalar at each physical address

An injective hidden word address lets us regard a scalar Walsh row as a sum
over those words. An auxiliary field equation inserts a product of two
visible inputs into the phase. Its two linear errors are independent of the
nonzero multiplier used to select the product.
-/

noncomputable section
open scoped Classical
open Finset

namespace Equilateral.Lower

section Assignment

variable {A F X W : Type} [AddCommGroup A] [Module Bit A]
    [AddCommGroup F] [Module Bit F] [Fintype W]

/-- A disjoint assignment, extended by the scalar zero. -/
def place (addr : W → Label A) (P : W → ℝ) (a : Label A) : ℝ :=
  ∑ w, if addr w = a then P w else 0

theorem place_D (addr : W → Label A) (ha : Function.Injective addr)
    (P : W → ℝ) (a : Label A) :
    D (place addr P a) = ∑ w, if addr w = a then D (P w) else 0 := by
  by_cases h : ∃ w, addr w = a
  · obtain ⟨w, rfl⟩ := h
    simp [place, ha.eq_iff]
  · push Not at h
    simp [place, h]

/-- Visible data are parametrized by X. The first component of the label
records the hidden word. -/
def assign (e : X ≃ Label F) (addr : X → W → Label A) (P : X → W → ℝ)
    (u : Label (A × F)) : ℝ :=
  let z := (prodLabel A F).symm u
  place (addr (e.symm z.2)) (P (e.symm z.2)) z.1

variable [Fintype A] [Fintype X] [Fintype F]

theorem row_assign (e : X ≃ Label F) (addr : X → W → Label A)
    (ha : ∀ x, Function.Injective (addr x)) (P : X → W → ℝ) (a : A) (f : F) :
    row (assign e addr P) (a,f) =
      (Fintype.card (A × F) : ℝ)⁻¹ •
        ∑ x, ∑ w, (chi a (addr x w) * chi f (e x)) • D (P x w) := by
  unfold row
  rw [← (prodLabel A F).toEquiv.sum_comp, Fintype.sum_prod_type, sum_comm]
  congr 1
  rw [← e.sum_comp]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [LinearEquiv.coe_toEquiv, assign, LinearEquiv.symm_apply_apply, Equiv.symm_apply_apply,
    chi_prodLabel, place_D _ (ha x), smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun w _ ↦ by simp [smul_ite]

theorem row_assign_zero (e : X ≃ Label F) (addr : X → W → Label A)
    (ha : ∀ x, Function.Injective (addr x)) (P : X → W → ℝ) (v : Atom)
    (hv : ∀ x, ∑ w, D (P x w) = v) {f : F} (hf : f ≠ 0) :
    row (assign e addr P) (0,f) = 0 := by
  rw [row_assign e addr ha]
  simp only [zero_chi, one_mul, ← smul_sum, hv, ← sum_smul]
  rw [e.sum_comp (chi f), sum_chi_label_of_ne_zero hf, zero_smul, smul_zero]

end Assignment

section Products

variable {L : Type} [Field L] [Module Bit L] [CharP L 2]

/-- A linear phase as a function of the macro word γ. -/
def productPhase (c : L) (A : Label L) (B U : L) (α : Label L) : Label L :=
  binaryMap (fun γ ↦ α (c * γ^2 * U + c * γ * B) + A (c * γ * U)) (by
    intro x y
    simp [CharTwo.add_sq, add_mul, mul_add]
    abel)

/-- The product, its two linear offsets, and a remaining constant. -/
def effective (γ c : L) (A : Label L) (B ξ : L) (η : Label L) : Bit :=
  A (c * B) + A (ξ / γ) + η (B / γ) + η (ξ / (c * γ^2))

omit [Module Bit L] in
private theorem select_product {γ c : L} (hγ : γ ≠ 0) (hc : c ≠ 0)
    (B U ξ : L) : c * γ^2 * U + c * γ * B = ξ ↔
      U = B / γ + ξ / (c * γ^2) := by
  have he : c * γ^2 * (B / γ + ξ / (c * γ^2)) = c * γ * B + ξ := by
    field_simp
  conv_rhs => rw [← mul_right_inj' (mul_ne_zero hc (pow_ne_zero 2 hγ)), he]
  rw [CharTwo.add_eq_iff_eq_add, add_comm ξ]

variable [Fintype L]

/-- The multiplier enforces one equation, leaving a unique field word. -/
theorem product_sum {γ c : L} (hγ : γ ≠ 0) (hc : c ≠ 0)
    (A : Label L) (B ξ : L) (η : Label L) :
    (∑ U, ∑ α : Label L, walshSign (productPhase c A B U α γ) * chi U η * chi ξ α) =
      (Fintype.card L : ℝ) * walshSign (effective γ c A B ξ η) := by
  have ht (U : L) :
      (∑ α : Label L, walshSign (productPhase c A B U α γ) * chi U η * chi ξ α) =
      (if U = B / γ + ξ / (c * γ^2) then (Fintype.card L : ℝ) else 0) *
        (walshSign (A (c * γ * U)) * chi U η) := by
    rw [← select_product hγ hc, ← chi_orthogonal_label, sum_mul]
    refine sum_congr rfl (fun α _ ↦ ?_)
    simp only [productPhase, binaryMap_apply, walshSign_add, chi]
    ring
  simp_rw [ht]
  rw [show (∑ U : L, (if U = B / γ + ξ / (c * γ^2) then (Fintype.card L : ℝ) else 0) *
      (walshSign (A (c * γ * U)) * chi U η)) = (Fintype.card L : ℝ) *
      (walshSign (A (c * γ * (B / γ + ξ / (c * γ^2)))) * chi (B / γ + ξ / (c * γ^2)) η)
      by simp [ite_mul]]
  have he : c * γ * (B / γ + ξ / (c * γ^2)) = c * B + ξ / γ := by field_simp
  simp only [he, map_add, effective, chi, walshSign_add]
  ring

end Products

end Equilateral.Lower
