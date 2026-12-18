import Equilateral.LowerMainEnergy
import Equilateral.LowerDistant

/-!
# The remote part of a contact equation

All entries of the prefix and of its contracted copies lie far from the
new head. The two cancelled moments permit use of the remote kernel
estimate for their entire sum. This is the only place where one must
follow nonzero locations individually through all previous resets.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Lower.Plan

open Stage
variable {p : ℝ} {b M J : ℕ} (P : Plan p b M J)

/-- Remote remainder constant at a given band. -/
def remCost (j : Fin J) := P.C * P.ratio j ^ (p-2)

theorem remCost_pos (j : Fin J) : 0 < P.remCost j :=
  mul_pos P.Cpos (Real.rpow_pos_of_pos (by linarith [P.ratio_ge j]) _)

theorem remCost_small (j : Fin J) :
    128 * (P.q j : ℝ) * P.r j * P.remCost j ≤ P.tol j := by
  refine le_trans (le_of_eq ?_) (P.ratio_small j)
  unfold remCost
  ring

theorem multi_le (j : Fin J) : (P.B.m j : ℝ) + 1 ≤ P.q j := by
  have hr : 1 ≤ P.r j ^ 4 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (P.rpos j).ne')
  have h : P.B.m j + 1 ≤ P.q j :=
    (Nat.le_mul_of_pos_right _ hr).trans (P.B.allocated j).le
  exact_mod_cast h

theorem contract_remote (h : Estimates P.toConstants) {j : Fin J} {a y : ℝ} (ha : 0 < a)
    (hy : y = 0 ∨ P.lower j.val * P.sep j * a ≤ |y|) :
    Distant p a (P.contract j (D y)) (2 * (P.q j : ℝ) * P.remCost j) := by
  have hR := P.B.reset_pos j
  have hd : P.B.R j * y = 0 ∨ P.ratio j * a ≤ |P.B.R j * y| := by
    rcases hy with rfl|hy
    · exact .inl (mul_zero _)
    · right
      rw [abs_mul, abs_of_pos hR, ratio, lower_succ, mul_assoc, mul_assoc,
        ← mul_assoc (P.lower j.val)]
      exact mul_le_mul_of_nonneg_left hy hR.le
  have hn : -(P.B.R j * y) = 0 ∨ P.ratio j * a ≤ |-(P.B.R j * y)| := by
    rwa [neg_eq_zero, abs_neg]
  have h₁ : Distant p a (D (P.B.R j * y)) (P.remCost j) :=
    Distant.atom h ha (P.ratio_ge j) hd
  have h₂ : Distant p a (D (-(P.B.R j * y))) (P.remCost j) :=
    Distant.atom h ha (P.ratio_ge j) hn
  have hp := P.remCost_pos j
  rw [contract, reset_D, D_zero]
  refine (((h₂.sub h₁).smul (P.B.m j : ℝ)).add ((Distant.zero p a).sub h₁)).mono ?_
  rw [Nat.abs_cast]
  nlinarith [P.multi_le j]

variable [NeZero J]

namespace Main

variable {P} (T : P.Main) (h : Estimates P.toConstants)
  (x : P.Cube) (hx : x ∈ P.box) (β : P.Word) {i k : Stage J b} {j : Fin J}

include h hx in
theorem prefix_remote (hik : P.n k < P.n i) (hj : level i k = j) :
    Distant p (P.a k) (T.row x β i j.val) ((P.r j : ℝ) * P.remCost j) := by
  have hy (z : P.Pref j.val) :
      T.f i x z.val = 0 ∨ P.ratio j * P.a k ≤ |T.f i x z.val| := by
    exact (P.radius_far hik hj ((T.ok i).radius x hx _ j.isLt.le z)).imp_right fun hz =>
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (P.lower_anti j)
        (P.sep_pos j).le) (P.apos k).le).trans hz
  have hd (z : P.Pref j.val) :
      Distant p (P.a k) (D (T.f i x z.val)) (P.remCost j) :=
    Distant.atom h (P.apos k) (P.ratio_ge j) (hy z)
  unfold row raw
  refine (Distant.sum_const (s := univ) (fun z _ => (hd z).sign (P.W_abs β z.val))).mono ?_
  rw [card_univ]
  exact mul_le_mul_of_nonneg_right (P.count_le j) (P.remCost_pos j).le

include h hx in
theorem contract_prefix_remote (hik : P.n k < P.n i) (hj : level i k = j) :
    Distant p (P.a k) (P.contract j (T.row x β i j.val))
      ((P.r j : ℝ) * (2 * P.q j * P.remCost j)) := by
  have hd (z : P.Pref j.val) := P.contract_remote h (P.apos k)
    (P.radius_far hik hj ((T.ok i).radius x hx _ j.isLt.le z))
  unfold row raw
  simp only [map_sum, map_smul]
  refine (Distant.sum_const (s := univ) (fun z _ => (hd z).sign (P.W_abs β z.val))).mono ?_
  rw [card_univ]
  have hp := P.remCost_pos j
  exact mul_le_mul_of_nonneg_right (P.count_le j) (by positivity)

include h hx in
theorem contract_reference_remote (hik : P.n k < P.n i) (hj : level i k = j) :
    Distant p (P.a k) (P.contract j (P.reference j (T.f i x) β))
      ((P.r j : ℝ) * (2 * P.q j * P.remCost j)) := by
  unfold reference
  split
  · rw [map_zero]
    have hp := P.remCost_pos j
    exact (Distant.zero _ _).mono (by positivity)
  · exact T.contract_prefix_remote h x hx _ hik hj

include h hx in
theorem before_remote (hik : P.n k < P.n i) (hj : level i k = j) :
    Distant p (P.a k) (T.before x β i j) (5 * (P.q j : ℝ) * P.r j * P.remCost j) := by
  rw [before, map_sub]
  refine ((T.prefix_remote h x hx β hik hj).add ((T.contract_prefix_remote h x hx β hik hj).sub
    (T.contract_reference_remote h x hx β hik hj))).mono ?_
  have hp := P.remCost_pos j
  have hq := le_mul_of_one_le_left
    (show 0 ≤ (P.r j : ℝ) * P.remCost j by positivity) (P.q_ge j)
  linarith

include h hx in
theorem before_bound (hik : P.n k < P.n i) (hj : level i k = j) :
    |Q p (T.before x β i j) (T.row x β k J)| ≤ P.tol j * P.H k ^ 2 := by
  have he := (T.before_remote h x hx β hik hj).Q_le (P.apos k)
    (T.before_neutral x β i hx j) (T.row_coarse x hx β k)
  rw [P.a_half] at he
  have hp := P.remCost_pos j
  refine he.trans ?_
  calc
    _ = (10 * (P.q j : ℝ) * P.r j * P.remCost j) * P.H k ^ 2 := by ring
    _ ≤ (128 * (P.q j : ℝ) * P.r j * P.remCost j) * P.H k ^ 2 := by gcongr; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (P.remCost_small j) (sq_nonneg _)

end Main
end Equilateral.Lower.Plan
