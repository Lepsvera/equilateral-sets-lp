import Equilateral.LowerEdgeBounds
import Equilateral.LowerEdgeFace

/-!
# Accumulation of sparse corrections

Each test contributes once, at its first appearance in the frequency
prefix. A later change in the prefix leaves that contribution unchanged.
-/
noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Lower.Plan
open Stage

variable {p : ℝ} {b M J : ℕ} [NeZero J] (P : Plan p b M J)

def sparse (x : P.Cube) (β : P.Word) (i k : Stage J b) : ℝ :=
  ∑ v, if P.fail v β = none then 0 else P.band x β v i k

theorem sparse_cont (β : P.Word) (i k : Stage J b) :
    Continuous (fun x ↦ P.sparse x β i k) := by
  apply continuous_finsetSum
  intro v _
  by_cases hf : P.fail v β = none
  · simp [hf, continuous_const]
  · simp only [ite_eq_right hf]
    exact P.band_cont β v i k

theorem sparse_range {x : P.Cube} (hx : x ∈ P.box) (β : P.Word) (i : Stage J b) :
    0 ≤ P.sparse x β i i ∧ P.sparse x β i i ≤ 128 * P.ε := by
  constructor
  · exact sum_nonneg fun v _ ↦ by split; exact le_rfl; exact P.band_nonneg _ _ _ _
  · calc
      _ ≤ ∑ v, 128 * P.allowance v := by
        refine sum_le_sum fun v _ ↦ ?_
        split
        · exact mul_nonneg (by norm_num) (P.allowance_pos _).le
        · exact P.band_le hx _ _ _
      _ ≤ 128 * P.ε := by rw [← mul_sum]; gcongr; exact P.sum_allowance

theorem sparse_clip (x : P.Cube) (β : P.Word) (i k : Stage J b) (n : ℕ) :
    P.sparse x (P.clip n β) i k =
      ∑ v : Fin J, if v.val < n then
        (if P.fail v β = none then 0 else P.band x β v i k) else 0 := by
  apply sum_congr rfl
  intro v _
  split
  · rename_i hf
    split
    · rename_i hv
      rw [P.fail_clip_lt β hv] at hf
      rw [ite_eq_left hf]
    · rfl
  · rename_i hf
    split
    · rename_i hv
      rw [P.fail_clip_lt β hv] at hf
      rw [ite_eq_right hf,P.band_clip _ _ _ _ _ hv]
    · rename_i hv
      exact False.elim (hf (P.fail_clip_ge β (not_lt.mp hv)))

theorem sparse_step (x : P.Cube) (β : P.Word) (i k : Stage J b) (v : Fin J) :
    P.sparse x (P.clip (v.val+1) β) i k - P.sparse x (P.clip v.val β) i k =
      if P.fail v β = none then 0 else P.band x β v i k := by
  rw [P.sparse_clip, P.sparse_clip, ← sum_sub_distrib, sum_eq_single v]
  · simp
  · intro w _ hne
    rcases lt_or_gt_of_ne hne with h|h
    · simp only [ite_eq_left (show w.val < v.val+1 by omega),
        ite_eq_left (show w.val < v.val from h), sub_self]
    · simp only [ite_eq_right (show ¬ w.val < v.val+1 by omega),
        ite_eq_right (show ¬ w.val < v.val by omega), sub_self]
  · simp

theorem sparse_change {x : P.Cube} (hx : x ∈ P.box) (β : P.Word) (i : Stage J b)
    (v : Fin J) :
    |P.sparse x (P.clip (v.val+1) β) i i - P.sparse x (P.clip v.val β) i i| ≤
      128 * P.allowance v := by
  rw [P.sparse_step]
  split
  · rw [abs_zero]; exact mul_nonneg (by norm_num) (P.allowance_pos _).le
  · rw [abs_of_nonneg (P.band_nonneg _ _ _ _)]
    exact P.band_le hx β v i

theorem sparse_small (h : Estimates P.toConstants) {x : P.Cube} (hx : x ∈ P.box)
    (β : P.Word) {i k : Stage J b} (hi : P.n k < P.n i) :
    |P.sparse x (P.clip (level i k).val β) i k| * (P.H i / P.H k) ≤ 2 * P.ε := by
  have ha := div_pos (P.Hpos i) (P.Hpos k)
  have ht : P.tol (level i k) ≤ 1 := inv_le_one_of_one_le₀ (by
    exact_mod_cast P.rpos (level i k))
  have he := P.εpos
  rw [P.sparse_clip]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) ha.le).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ v : Fin J, 2 * P.ε * frac b v := by
      refine sum_le_sum fun v _ ↦ ?_
      have hf := frac_pos b v
      split
      · rename_i hv
        split
        · rw [abs_zero, zero_mul]; positivity
        · exact (P.band_off h hx β hi (show v < level i k from hv)).trans
            (mul_le_of_le_one_right (by positivity) ht)
      · rw [abs_zero, zero_mul]; positivity
    _ ≤ 2 * P.ε := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (by positivity) (sum_frac P.B.hb)

end Equilateral.Lower.Plan
