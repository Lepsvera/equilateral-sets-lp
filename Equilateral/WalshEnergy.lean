import Equilateral.WalshDistance
import Equilateral.WalshTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Exact energy sums and small scalar tables

These identities hold without any assumptions on the signs of the individual
energies. The common scaling is the normalized Walsh convention of `row`.
-/

noncomputable section
open scoped Classical

namespace Equilateral

variable {F : Type} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] {p : ℝ}

/-- Sum of all row energies, including the anchored histogram. -/
theorem sum_gram (hp : 0 < p) (P : Label F → ℝ) :
    (∑ f, gram p P f f) = 2 * (Fintype.card F : ℝ)⁻¹ * ∑ u, |P u| ^ p := by
  let j : F →ₗ[ZMod 2] F := LinearMap.id
  have h := (walsh_mixed p P j j 0 0).trans
    (collision_self _ _ (show Function.Injective j from Function.injective_id) _)
  simp only [j, LinearMap.comp_id, add_zero, Q_D_self hp, ← Finset.mul_sum] at h
  rw [← h]
  ring

/-- Anchored histogram energy, expressed by two independent label sums. -/
theorem gram_zero (hp : 0 < p) (P : Label F → ℝ) :
    gram p P 0 0 = 2 * (Fintype.card F : ℝ)⁻¹ * (∑ u, |P u| ^ p) -
      (Fintype.card F : ℝ)⁻¹ ^ 2 * ∑ u, ∑ v, |P u - P v| ^ p := by
  have hn : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [gram, row_zero, Q_smul_left, map_smul, smul_eq_mul, Q_sum_left]
  simp only [map_sum, Q_D_D hp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, card_label, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp
  ring

/-- The nonzero rows give the mean pairwise distance power. -/
theorem sum_gram_nonzero (hp : 0 < p) (P : Label F → ℝ) :
    (∑ f ∈ Finset.univ.erase (0 : F), gram p P f f) =
      (Fintype.card F : ℝ)⁻¹ ^ 2 * ∑ u, ∑ v, |P u - P v| ^ p := by
  have h := sum_gram hp P
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), gram_zero hp] at h
  linarith

/-- Even part of a scalar dipole. -/
def evenAtom (a : ℝ) : Atom := (2 : ℝ)⁻¹ • (D a + D (-a))

/-- Odd part of a scalar dipole. -/
def oddAtom (a : ℝ) : Atom := (2 : ℝ)⁻¹ • (D a - D (-a))

omit [Fintype F] in
theorem D_mul_chi (a : ℝ) (f : F) (u : Label F) :
    D (a * chi f u) = evenAtom a + chi f u • oddAtom a := by
  rcases chi_sign f u with h | h <;> rw [h] <;>
    simp only [mul_one, mul_neg_one, one_smul, neg_smul, evenAtom, oddAtom] <;> module

theorem row_character (a : ℝ) (f g : F) :
    row (fun u => a * chi f u) g =
      (if g = 0 then evenAtom a else 0) + (if g = f then oddAtom a else 0) := by
  refine row_unique _ (fun t => (if t = 0 then evenAtom a else 0) +
    (if t = f then oddAtom a else 0)) (fun u => ?_) g
  simp [D_mul_chi, smul_add, smul_ite, Finset.sum_add_distrib]

private theorem Q_opposite (hp : 0 < p) (a : ℝ) :
    Q p (D a) (D (-a)) = 2 * |a| ^ p - 2 ^ p * |a| ^ p := by
  rw [Q_D_D hp, abs_neg, sub_neg_eq_add, ← two_mul, ← two_mul,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg a)]

theorem Q_oddAtom (hp : 0 < p) (a : ℝ) :
    Q p (oddAtom a) (oddAtom a) = 2 ^ p / 2 * |a| ^ p := by
  simp only [oddAtom, LinearMap.smul_apply, map_smul, smul_eq_mul, map_sub, LinearMap.sub_apply,
    Q_D_self hp, Q_comm p (D (-a)) (D a), Q_opposite hp, abs_neg]
  ring

theorem Q_evenAtom (hp : 0 < p) (a : ℝ) :
    Q p (evenAtom a) (evenAtom a) = (2 - 2 ^ p / 2) * |a| ^ p := by
  simp only [evenAtom, LinearMap.smul_apply, map_smul, smul_eq_mul, map_add, LinearMap.add_apply,
    Q_D_self hp, Q_comm p (D (-a)) (D a), Q_opposite hp, abs_neg]
  ring

theorem gram_character_at (hp : 0 < p) (a : ℝ) {f : F} (hf : f ≠ 0) :
    gram p (fun u => a * chi f u) f f = 2 ^ p / 2 * |a| ^ p := by
  simp [gram, row_character, hf, Q_oddAtom hp]

theorem gram_character_zero (hp : 0 < p) (a : ℝ) {f : F} (hf : f ≠ 0) :
    gram p (fun u => a * chi f u) 0 0 = (2 - 2 ^ p / 2) * |a| ^ p := by
  simp [gram, row_character, Ne.symm hf, Q_evenAtom hp]

theorem row_character_off (a : ℝ) {f g : F} (hg : g ≠ 0) (hgf : g ≠ f) :
    row (fun u => a * chi f u) g = 0 := by
  simp [row_character, hg, hgf]

/-- A two-character table is zero when the signs differ and equals the common
sign otherwise. The four terms are indexed by 0, `a+b`, `a` and `b`. -/
theorem row_two_character (a b g : F) :
    row (fun u => (chi a u + chi b u) / 2) g =
      ((if g = 0 then (2 : ℝ)⁻¹ • evenAtom 1 else 0) +
       (if g = a + b then (2 : ℝ)⁻¹ • evenAtom 1 else 0)) +
      ((if g = a then (2 : ℝ)⁻¹ • oddAtom 1 else 0) +
       (if g = b then (2 : ℝ)⁻¹ • oddAtom 1 else 0)) := by
  refine row_unique _ (fun t =>
    ((if t = 0 then (2 : ℝ)⁻¹ • evenAtom 1 else 0) +
     (if t = a + b then (2 : ℝ)⁻¹ • evenAtom 1 else 0)) +
    ((if t = a then (2 : ℝ)⁻¹ • oddAtom 1 else 0) +
     (if t = b then (2 : ℝ)⁻¹ • oddAtom 1 else 0))) (fun u => ?_) g
  simp only [smul_add, smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, zero_chi, chi_add_left]
  rcases chi_sign a u with ha | ha <;> rcases chi_sign b u with hb | hb <;>
    norm_num [ha, hb, evenAtom, oddAtom] <;> module

end Equilateral
