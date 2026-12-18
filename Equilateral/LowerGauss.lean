import Equilateral.LowerPhysical
import Equilateral.LowerProfile
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Aperture sums and the two tag operations

The ordinary coordinates split into independent binary pairs. Their Gauss signs
multiply under symmetric difference. The two tag operations have the same
linear response to a simultaneous shift of the two tags.
-/

noncomputable section
open scoped Classical symmDiff
open Finset

namespace Equilateral.Lower

@[simp] theorem sign_sq (x : Bit) : walshSign x * walshSign x = 1 := by
  rcases bit_cases x with rfl | rfl <;> simp

namespace Aperture

abbrev Pair := Bit × Bit
abbrev Words (K : Type) := K → Pair

variable {K : Type} [Fintype K]

def phase (x : Words K) : Bit := ∑ j, (x j).1 * (x j).2

def supp (S : Finset K) (x : Words K) : Prop := ∀ j, j ∈ S ∨ x j = 0

def pairSign (z : Label Pair) : ℝ := walshSign (z (1,0) * z (0,1))

private lemma sum_bits (f : Bit → ℝ) : ∑ t, f t = f 0 + f 1 := by
  rw [show (univ : Finset Bit) = {0,1} by decide, sum_pair zero_ne_one]

theorem pair_sum (z : Label Pair) :
    (∑ p : Pair, walshSign (p.1 * p.2 + z p)) = 2 * pairSign z := by
  have h11 : z (1,1) = z (1,0) + z (0,1) := by rw [← map_add]; simp
  have h00 : z (0,0) = 0 := map_zero _
  rw [Fintype.sum_prod_type, sum_bits, sum_bits, sum_bits]
  rcases bit_cases (z (1,0)) with h | h <;> rcases bit_cases (z (0,1)) with g | g <;>
    norm_num [pairSign, h11, h00, h, g, CharTwo.add_self_eq_zero]

def slots (ξ : Label (Words K)) : K → Label Pair :=
  (piLabel (fun _ : K ↦ Pair)).symm ξ

def sign (ξ : Label (Words K)) (S : Finset K) : ℝ :=
  ∏ j ∈ S, pairSign (slots ξ j)

@[simp] theorem sign_mul_self (ξ : Label (Words K)) (S : Finset K) :
    sign ξ S * sign ξ S = 1 := by
  unfold sign
  rw [← prod_mul_distrib]
  simp [pairSign]

theorem sign_switch [DecidableEq K] (ξ : Label (Words K)) (S Z : Finset K) :
    sign ξ (S ∆ Z) = sign ξ S * sign ξ Z := by
  have h (B : Finset K) :
      sign ξ B = ∏ j, if j ∈ B then pairSign (slots ξ j) else 1 := by simp [sign]
  rw [h, h, h, ← prod_mul_distrib]
  refine prod_congr rfl (fun j _ ↦ ?_)
  by_cases hj : j ∈ S <;> by_cases hk : j ∈ Z <;>
    simp [mem_symmDiff, hj, hk, pairSign]

private theorem phase_split (ξ : Label (Words K)) (x : Words K) :
    phase x + ξ x = ∑ j, ((x j).1 * (x j).2 + slots ξ j (x j)) := by
  have h : ∑ j, slots ξ j (x j) = ξ x := by
    rw [← piLabel_apply, slots, LinearEquiv.apply_symm_apply]
  rw [sum_add_distrib, h]
  rfl

theorem aperture_sum [DecidableEq K] (ξ : Label (Words K)) (S : Finset K) :
    (∑ x, if supp S x then walshSign (phase x + ξ x) else 0) =
      (2 : ℝ) ^ S.card * sign ξ S := by
  classical
  let f (j : K) (p : Pair) :=
    if j ∈ S ∨ p = 0 then walshSign (p.1 * p.2 + slots ξ j p) else 0
  have h (x : Words K) : (if supp S x then walshSign (phase x + ξ x) else 0) =
      ∏ j, f j (x j) := by
    rw [phase_split, walshSign_sum]
    unfold f supp
    rw [Fintype.prod_ite_zero]
    split <;> simp [*]
  have h' (j : K) : (∑ p, f j p) =
      if j ∈ S then 2 * pairSign (slots ξ j) else 1 := by
    by_cases hj : j ∈ S
    · simpa [f, hj] using pair_sum (slots ξ j)
    · simp [f, hj]
  simp_rw [h]
  rw [← Fintype.prod_sum f]
  simp_rw [h']
  rw [prod_ite_mem, univ_inter, prod_mul_distrib, prod_const]
  rfl

theorem aperture_switch [DecidableEq K] (ξ : Label (Words K)) (S Z : Finset K) :
    (∑ x, if supp (S ∆ Z) x then walshSign (phase x + ξ x) else 0) =
      (2 : ℝ) ^ (S ∆ Z).card * (sign ξ S * sign ξ Z) := by
  rw [aperture_sum, sign_switch]

end Aperture

section Tags

variable {E : Type} [AddCommGroup E] [Module Bit E]

theorem polar_comm (x y : Tag E) : polar x y = polar y x := add_comm _ _

theorem polar_add (x y z : Tag E) : polar (x+y) z = polar x z + polar y z := by
  simp [polar]
  abel

theorem polar_add' (x y z : Tag E) : polar x (y+z) = polar x y + polar x z := by
  rw [polar_comm, polar_add, polar_comm _ x, polar_comm z]

@[simp] theorem polar_self (x : Tag E) : polar x x = 0 := binary_double _

theorem chirp_add (x y : Tag E) : chirp (x+y) = chirp x + chirp y + polar x y := by
  simp [chirp, polar]
  abel

/-- The two quadratic forms used to read a signed sum or a lookup. -/
def tagPhase (lookup : Bool) (t z : Tag E) : Bit :=
  if lookup then polar t z else chirp t + chirp z

/-- Their common linear response to translating both inputs. -/
theorem tagPhase_shift (lookup : Bool) (t z a : Tag E) :
    tagPhase lookup (t+a) (z+a) = tagPhase lookup t z + (polar a t + polar a z) := by
  cases lookup
  · simp only [tagPhase, Bool.false_eq_true, ↓reduceIte, chirp_add, polar_comm t a, polar_comm z a]
    rw [add_add_add_comm, add_add_add_comm (chirp t), binary_double, add_zero]
  · simp only [tagPhase, ↓reduceIte, polar_add, polar_add', polar_self, add_zero]
    rw [polar_comm t a, add_assoc, add_comm (polar a z)]

variable [Fintype E]

/-- Self-duality of the hyperbolic tag space. -/
def tagDual (E : Type) [AddCommGroup E] [Module Bit E] [Fintype E] :
    Tag E ≃ₗ[Bit] Label (Tag E) :=
  (LinearEquiv.prodComm Bit E (Label E)).trans
    (((LinearEquiv.refl Bit (Label E)).prodCongr (Module.evalEquiv Bit E)).trans
      (prodLabel E (Label E)))

@[simp] theorem tagDual_apply (β t : Tag E) : tagDual E β t = polar β t := rfl

theorem polar_orthogonal (β γ : Tag E) :
    (∑ t, walshSign (polar β t + polar γ t)) =
      if β = γ then (Fintype.card (Tag E) : ℝ) else 0 := by
  simpa only [chi, tagDual_apply, walshSign_add, (tagDual E).injective.eq_iff]
    using chi_orthogonal (tagDual E β) (tagDual E γ)

/-- The sign character of a hyperbolic quadratic form has flat transform. -/
theorem tag_gauss (β : Tag E) :
    ∑ t, walshSign (chirp t + polar β t) =
      (Fintype.card E : ℝ) * walshSign (chirp β) := by
  have h : ∑ t : Tag E, walshSign (chirp t) = (Fintype.card E : ℝ) := by
    rw [Fintype.sum_prod_type]
    change (∑ a : E, ∑ b : Label E, chi a b) = _
    have h' (a : E) : ∑ b : Label E, chi a b =
        if a = 0 then (Fintype.card E : ℝ) else 0 := by
      simpa only [zero_chi, mul_one] using chi_orthogonal_label a 0
    simp [h']
  rw [← h, ← Equiv.sum_comp (Equiv.addRight β) (fun t ↦ walshSign (chirp t)), sum_mul]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [Equiv.coe_addRight, chirp_add, polar_comm t β, add_right_comm (chirp t)]
  rw [walshSign_add _ (chirp β), mul_assoc, sign_sq, mul_one]

def tagGain (E : Type) [AddCommGroup E] [Module Bit E] [Fintype E] (lookup : Bool) : ℝ :=
  if lookup then Fintype.card (Tag E) else Fintype.card E

def tagSign (lookup : Bool) (β ν : Tag E) : ℝ :=
  walshSign (if lookup then polar ν β else chirp ν)

theorem tag_sum (lookup : Bool) (P : Tag E → ℝ) (β ν : Tag E) :
    (∑ t : Tag E, ∑ z : Tag E,
      walshSign (tagPhase lookup t z + (polar β t + polar ν z)) •
        D (P (if lookup then z else t))) =
    (tagGain E lookup * tagSign lookup β ν) • readTag lookup P β := by
  cases lookup
  · simp only [tagPhase, Bool.false_eq_true, ↓reduceIte, tagGain, tagSign, readTag, smul_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    simp_rw [add_add_add_comm (chirp t) _ (polar β t), walshSign_add (chirp t + polar β t)]
    rw [← sum_smul, ← mul_sum, tag_gauss, smul_smul, mul_comm]
  · simp only [tagPhase, ↓reduceIte, tagGain, tagSign, readTag]
    rw [sum_comm]
    have h (z : Tag E) : ∑ t : Tag E,
        walshSign (polar t z + (polar β t + polar ν z)) • D (P z) =
        (if z = β then (Fintype.card (Tag E) : ℝ) else 0) •
          (walshSign (polar ν z) • D (P z)) := by
      have hs (t : Tag E) :
          walshSign (polar t z + (polar β t + polar ν z)) =
          walshSign (polar z t + polar β t) * walshSign (polar ν z) := by
        rw [polar_comm t z, ← add_assoc, walshSign_add _ (polar ν z)]
      simp_rw [hs]
      rw [← sum_smul, ← sum_mul, polar_orthogonal, smul_smul]
    simp_rw [h]
    simp [ite_smul, smul_smul]

end Tags

end Equilateral.Lower
