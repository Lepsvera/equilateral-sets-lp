import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Nat.Dist
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform finite geometric sums

No estimate below depends on the number of stages. A given positive
distance from a stage occurs on at most two sides.
-/

noncomputable section
open Finset
namespace Equilateral.Higher

variable {z : ℝ} {n : ℕ}

lemma lag_sum {ι : Type} {s : Finset ι} (hz : 0 ≤ z) (hz' : z ≤ 1/2)
    (d : ι → ℕ) (hinj : Set.InjOn d s) (hd : ∀ i ∈ s, 0 < d i) :
    ∑ i ∈ s, z ^ d i ≤ 2*z := by
  classical
  let m := s.sup d + 1
  have hs : s.image d ⊆ Ico 1 m := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_Ico.mpr ⟨hd i hi, Nat.lt_succ_of_le (le_sup hi)⟩
  rw [← sum_image (f := fun j ↦ z ^ j) hinj]
  have ht : z < 1 := by linarith
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ ↦ pow_nonneg hz i)).trans
    ((geom_sum_Ico_le_of_lt_one hz ht).trans ?_)
  rw [pow_one, div_le_iff₀ (by linarith : 0 < 1-z)]
  nlinarith

lemma dist_erase (k : Fin n) (hz : 0 ≤ z) (hz' : z ≤ 1/2) :
    ∑ j ∈ univ.erase k, z ^ Nat.dist j.val k.val ≤ 4*z := by
  let f (j : Fin n) := Nat.dist j.val k.val
  let S := univ.erase k
  have hpos {j : Fin n} (hj : j ∈ S) : 0 < f j :=
    Nat.dist_pos_of_ne (fun he ↦ (mem_erase.mp hj).1 (Fin.ext he))
  rw [← sum_filter_add_sum_filter_not S (fun j ↦ j < k)]
  have hL : Set.InjOn f ↑(S.filter (fun j ↦ j < k)) := by
    intro a ha b hb he
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    unfold f Nat.dist at he
    omega
  have hR : Set.InjOn f ↑(S.filter (fun j ↦ ¬j < k)) := by
    intro a ha b hb he
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    unfold f Nat.dist at he
    omega
  refine (add_le_add (lag_sum hz hz' f hL ?_) (lag_sum hz hz' f hR ?_)).trans_eq (by ring)
  · exact fun _ h ↦ hpos (mem_filter.mp h).1
  · exact fun _ h ↦ hpos (mem_filter.mp h).1

lemma dist_sum (k : Fin n) (hz : 0 ≤ z) (hz' : z ≤ 1/2) :
    ∑ j : Fin n, z ^ Nat.dist j.val k.val ≤ 3 := by
  rw [← add_sum_erase _ _ (mem_univ k), Nat.dist_self,pow_zero]
  linarith [dist_erase k hz hz']

/-- The `(k,k)` entry is the principal term. All remaining entries are
uniformly small in the sum of absolute values. -/
lemma double_remainder (k : Fin n) (hz : 0 ≤ z) (hz' : z ≤ 1/2)
    {A : ℝ} (ha : 0 ≤ A) (T : Fin n → Fin n → ℝ)
    (h : ∀ j l, |T j l| ≤ A * z ^ Nat.dist j.val l.val * z ^ Nat.dist l.val k.val) :
    |(∑ j, ∑ l, T j l) - T k k| ≤ 16 * A * z := by
  have hall (l : Fin n) : |∑ j, T j l| ≤ A * 3 * z ^ Nat.dist l.val k.val := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ ↦ h j l)).trans ?_)
    rw [← sum_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (dist_sum l hz hz') ha)
      (by positivity)
  have he : |∑ l ∈ univ.erase k, ∑ j, T j l| ≤ A * 3 * (4*z) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun l _ ↦ hall l)).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (dist_erase k hz hz') (by positivity)
  have hk : |∑ j ∈ univ.erase k, T j k| ≤ A * (4*z) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ ↦ h j k)).trans ?_)
    simp only [Nat.dist_self, pow_zero, mul_one, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (dist_erase k hz hz') ha
  have heq : (∑ j, ∑ l, T j l) - T k k =
      (∑ j ∈ univ.erase k, T j k) + (∑ l ∈ univ.erase k, ∑ j, T j l) := by
    rw [sum_comm, ← add_sum_erase _ _ (mem_univ k)]
    rw [← add_sum_erase univ (fun j ↦ T j k) (mem_univ k)]
    ring
  rw [heq]
  exact ((abs_add_le _ _).trans (add_le_add hk he)).trans_eq (by ring)

end Equilateral.Higher
