import Equilateral.LowerMoments
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Intervals at the endpoint

Identify the anchored atom at a real number with the indicator of the
interval from zero to that number. The pairing is twice the overlap
length, and the distance is the length of the symmetric difference.
For separated scales the first-order expansion is exact at p = 1.
-/

open MeasureTheory Set
open scoped ENNReal symmDiff

namespace Equilateral

private theorem interval_pair_of_le {x y : ℝ} (h : x ≤ y) :
    Q 1 (D x) (D y) = 2 * volume.real (uIcc 0 x ∩ uIcc 0 y) := by
  rw [Q_D_D zero_lt_one, Real.rpow_one, Real.rpow_one, Real.rpow_one,
    abs_of_nonpos (sub_nonpos.mpr h)]
  unfold uIcc
  rw [Icc_inter_Icc, sup_eq_right.mpr (inf_le_inf_left (0:ℝ) h),
    inf_eq_left.mpr (sup_le_sup_left h (0:ℝ)),
    Real.volume_real_Icc_of_le (le_trans inf_le_left le_sup_left)]
  rcases le_total 0 x with hx | hx
  · have hy := hx.trans h
    rw [abs_of_nonneg hx, abs_of_nonneg hy, sup_eq_right.mpr hx, inf_eq_left.mpr hy]
    ring
  · rw [abs_of_nonpos hx, sup_eq_left.mpr hx]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy, inf_eq_left.mpr hy]; ring
    · rw [abs_of_nonpos hy, inf_eq_right.mpr hy]; ring

/-- The pairing at p = 1 is twice the length of the common interval. -/
theorem interval_pair (x y : ℝ) :
    Q 1 (D x) (D y) = 2 * volume.real (uIcc 0 x ∩ uIcc 0 y) := by
  rcases le_total x y with h | h
  · exact interval_pair_of_le h
  · rw [Q_comm, inter_comm]
    exact interval_pair_of_le h

/-- Each absolute coordinate difference is a symmetric-difference length. -/
theorem interval_distance (x y : ℝ) :
    volume.real (uIcc 0 x ∆ uIcc 0 y) = |x - y| := by
  have hx : volume (uIcc 0 x) ≠ ∞ := by rw [Real.volume_interval]; exact ENNReal.ofReal_ne_top
  have hy : volume (uIcc 0 y) ≠ ∞ := by rw [Real.volume_interval]; exact ENNReal.ofReal_ne_top
  have h₁ := measureReal_inter_add_sdiff (measurableSet_uIcc (a := 0) (b := y)) hx
  have h₂ := measureReal_inter_add_sdiff (measurableSet_uIcc (a := 0) (b := x)) hy
  have h := interval_pair x y
  rw [Q_D_D zero_lt_one, Real.rpow_one, Real.rpow_one, Real.rpow_one] at h
  rw [inter_comm, Real.volume_real_interval, sub_zero] at h₂
  rw [Real.volume_real_interval, sub_zero] at h₁
  rw [measureReal_symmDiff_eq measurableSet_uIcc measurableSet_uIcc hx hy]
  linarith

/-- On either half-line, the distant interaction has no remainder. -/
theorem Lower.remainder_one {r y : ℝ} (h : |r| ≤ |y|) :
    Lower.remainder 1 r (D y) = 0 := by
  by_cases hy : y = 0
  · simp [hy]
  rw [Lower.remainder_D _ _ hy, Q_D_D zero_lt_one, sub_self, Real.rpow_zero,
    Real.rpow_one, Real.rpow_one, Real.rpow_one]
  rcases lt_or_gt_of_ne hy with hy | hy
  · rw [abs_of_neg hy] at h
    have hr : y ≤ r := by linarith [(abs_le.mp h).1]
    rw [abs_of_neg hy, abs_of_nonneg (sub_nonneg.mpr hr), Real.sign_of_neg hy]
    ring
  · rw [abs_of_pos hy] at h
    rw [abs_of_pos hy, abs_of_nonpos (sub_nonpos.mpr (abs_le.mp h).2), Real.sign_of_pos hy]
    ring

end Equilateral
