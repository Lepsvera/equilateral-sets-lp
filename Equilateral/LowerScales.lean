import Equilateral.LowerBudget
import Equilateral.LowerAlphabet
import Equilateral.LowerMasks

/-!
# The hierarchy of scales

The full gain counts binary pairs in a slow aperture. Fast apertures amplify
the exponent by a fixed odd factor. A repair aperture ignores all digits up to
its level. Exchanging the two low words proves that this truncation retains
at least half of any gap crossing two different blocks.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Lower

/-- Scale parameters independent of the number of stages. -/
structure Constants (p : ℝ) where
  hp : 1 ≤ p
  hq : p < 2
  C : ℝ
  δ : ℝ
  ε : ℝ
  L : ℕ
  hC : 1 ≤ C
  δpos : 0 < δ
  δle : δ ≤ 1
  εpos : 0 < ε
  εle : ε ≤ 1 / 1000000
  odd : Odd L
  speed : 6 ≤ (L : ℝ) * (2 / p - 1)

/-- A choice of scales and tag alphabets at one stage count. -/
structure Plan (p : ℝ) (b M J : ℕ) extends Constants p where
  B : Budget p C δ ε b M J
  S : Suite (fun j => 2 ^ B.a j) (fun j => 2 ^ B.t j) B.m

namespace Plan

open Stage

variable {p : ℝ} {b M J : ℕ} (P : Plan p b M J)

include P in
theorem ppos : 0 < p := zero_lt_one.trans_le P.hp
theorem Cpos : 0 < P.C := zero_lt_one.trans_le P.hC
theorem εle_one : P.ε ≤ 1 := P.εle.trans (by norm_num)
theorem Lpos : 0 < P.L := P.odd.pos

/-- Half the maximum number of slow pairs contributed by one digit. -/
def U (j : Fin J) : ℕ := (2 ^ b - 1) * P.B.d j

def u (i : Stage J b) (j : Fin J) : ℕ := (digits i j).val * P.B.d j

def n (i : Stage J b) := ∑ j, P.u i j

def high (i : Stage J b) (v : Fin J) := ∑ j ∈ univ.filter (v < ·), P.u i j

def low (i : Stage J b) (v : Fin J) := ∑ j ∈ univ.filter (· ≤ v), P.u i j

theorem u_le (i : Stage J b) (j : Fin J) : P.u i j ≤ P.U j :=
  Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (digits i j).isLt)

theorem n_high_low (i : Stage J b) (v : Fin J) : P.n i = P.high i v + P.low i v := by
  simpa only [high, low, n, not_lt] using
    (sum_filter_add_sum_filter_not univ (v < ·) (P.u i)).symm

theorem n_split (i : Stage J b) (v : Fin J) :
    P.n i = P.high i v + ((∑ j ∈ univ.filter (· < v), P.u i j) + P.u i v) := by
  rw [n_high_low]
  have h : univ.filter (· ≤ v) = insert v (univ.filter (· < v)) := by
    ext j
    simp [le_iff_eq_or_lt]
  rw [low, h, sum_insert (by simp), add_comm (P.u i v)]

theorem high_eq {i k : Stage J b} {v : Fin J} (h : Same v i k) :
    P.high i v = P.high k v := by
  refine sum_congr rfl fun j hj => ?_
  rw [u, u, h _ (mem_filter.mp hj).2]

theorem low_eq {i k : Stage J b} {v : Fin J} (h : res v i = res v k) :
    P.low i v = P.low k v := by
  refine sum_congr rfl fun j hj => ?_
  rw [u, u, (res_eq_iff ..).mp h j (mem_filter.mp hj).2]

theorem n_setRes (i k : Stage J b) (v : Fin J) :
    P.n (setRes v i (res v k)) = P.high i v + P.low k v := by
  rw [n_high_low _ _ v, ← P.high_eq (same_setRes v i _), P.low_eq (res_setRes ..)]

theorem gap_of_digit {v : Fin J} {i k : Stage J b} (hs : Same v i k)
    (hd : digits k v < digits i v) : P.n k + P.B.g v ≤ P.n i := by
  have hlow := sum_le_sum (s := univ.filter (· < v)) (fun j _ => P.u_le k j)
  have hcarry : P.B.g v + ∑ j ∈ univ.filter (· < v), P.U j ≤ P.B.d v := P.B.carry v
  have hstep : P.u k v + P.B.d v ≤ P.u i v := by
    unfold u
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hd
  rw [P.n_split k v, P.n_split i v, P.high_eq hs]
  omega

theorem gpos (v : Fin J) : 0 < P.B.g v := by
  have h := P.B.gain v
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he, pow_zero] at h
  norm_num at h

variable [NeZero J] {i k l : Stage J b}

theorem digit_lt (h : P.n k < P.n i) :
    digits k (level i k) < digits i (level i k) := by
  have hik : i ≠ k := fun e => h.ne (congrArg P.n e.symm)
  rcases lt_or_gt_of_ne (differ hik) with hd | hd
  · have := P.gap_of_digit (same_level i k).symm hd
    omega
  · exact hd

theorem n_injective : Function.Injective P.n := by
  intro a d h
  by_contra had
  have hp := P.gpos (level a d)
  rcases lt_or_gt_of_ne (differ had) with hd | hd
  · have := P.gap_of_digit (same_level a d).symm hd
    omega
  · have := P.gap_of_digit (same_level a d) hd
    omega

theorem gap (h : P.n k < P.n i) : P.n k + P.B.g (level i k) ≤ P.n i :=
  P.gap_of_digit (same_level _ _) (P.digit_lt h)

theorem gap_stable (h : P.n k < P.n i) (hl : level i l < level i k) :
    P.n k + P.B.g (level i k) ≤ P.n l := by
  apply P.gap_of_digit
  · exact fun j hj => (same_level i l j (hl.trans hj)).symm.trans (same_level i k j hj)
  · rw [← same_level i l _ hl]
    exact P.digit_lt h

/-- Exchange the low words. The order of the two stages is unchanged, so
twice the retained difference dominates the original one. -/
theorem high_gap (h : P.n k < P.n i) {v : Fin J} (hv : v < level i k) :
    P.n i + 2 * P.high k v ≤ P.n k + 2 * P.high i v := by
  let a := setRes v i (res v k)
  let d := setRes v k (res v i)
  have ha : Same v i a := same_setRes v i _
  have hd : Same v k d := same_setRes v k _
  have hs : Same (level i k) a d := fun j hj =>
    (ha _ (hv.trans hj)).symm.trans ((same_level i k _ hj).trans (hd _ (hv.trans hj)))
  have hg := P.gap_of_digit hs
    (show digits d (level i k) < digits a (level i k) by
      rw [← hd _ hv, ← ha _ hv]; exact P.digit_lt h)
  unfold a d at hg
  rw [P.n_setRes, P.n_setRes] at hg
  rw [P.n_high_low i v, P.n_high_low k v]
  omega

/-- The square root of the main energy scaling. -/
def H (i : Stage J b) : ℝ := 2 ^ (2 * P.n i)

/-- Physical head radius. -/
def a (i : Stage J b) : ℝ := P.H i ^ (2 / p)

def Hhigh (i : Stage J b) (v : Fin J) : ℝ := 2 ^ (2 * P.high i v)

def sep (j : Fin J) : ℝ := 2 ^ (2 * P.B.g j)

abbrev q (j : Fin J) : ℕ := 2 ^ P.B.a j
abbrev r (j : Fin J) : ℕ := 2 ^ P.B.t j
def tol (j : Fin J) : ℝ := (P.r j : ℝ)⁻¹

omit [NeZero J] in
theorem Hpos (i : Stage J b) : 0 < P.H i := by unfold H; positivity
omit [NeZero J] in
theorem Hhigh_pos (i : Stage J b) (v : Fin J) : 0 < P.Hhigh i v := by unfold Hhigh; positivity
omit [NeZero J] in
theorem apos (i : Stage J b) : 0 < P.a i := Real.rpow_pos_of_pos (P.Hpos i) _
omit [NeZero J] in
theorem qpos (j : Fin J) : 0 < P.q j := by unfold q; positivity
omit [NeZero J] in
theorem rpos (j : Fin J) : 0 < P.r j := by unfold r; positivity
omit [NeZero J] in
theorem tol_pos (j : Fin J) : 0 < P.tol j := inv_pos.mpr (by exact_mod_cast P.rpos j)
omit [NeZero J] in
theorem sep_lower (j : Fin J) : 16 ≤ P.sep j := by
  exact (P.B.gain j).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega))
omit [NeZero J] in
theorem sep_pos (j : Fin J) : 0 < P.sep j := lt_of_lt_of_le (by norm_num) (P.sep_lower j)

omit [NeZero J] in
theorem a_half (i : Stage J b) : P.a i ^ (p/2) = P.H i := by
  have hp := P.ppos
  rw [a, ← Real.rpow_mul (P.Hpos i).le, show 2 / p * (p / 2) = 1 by field_simp, Real.rpow_one]

omit [NeZero J] in
theorem a_pow (i : Stage J b) : P.a i ^ p = P.H i ^ 2 := by
  have hp := P.ppos
  rw [a, ← Real.rpow_mul (P.Hpos i).le, div_mul_cancel₀ _ hp.ne', Real.rpow_two]

omit [NeZero J] in
theorem H_scale {j : Fin J} (h : P.n k + P.B.g j ≤ P.n i) :
    P.sep j * P.H k ≤ P.H i := by
  unfold sep H
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

omit [NeZero J] in
theorem a_scale {j : Fin J} (h : P.n k + P.B.g j ≤ P.n i) :
    P.sep j * P.a k ≤ P.a i := by
  have hp := P.ppos
  have hs := P.sep_lower j
  have hk := P.Hpos k
  have he : 1 ≤ 2 / p := (one_le_div hp).mpr P.hq.le
  unfold a
  calc
    _ ≤ P.sep j ^ (2/p) * P.H k ^ (2/p) :=
      mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le (by linarith) he)
        (Real.rpow_pos_of_pos hk _).le
    _ = (P.sep j * P.H k) ^ (2/p) := (Real.mul_rpow (P.sep_pos j).le hk.le).symm
    _ ≤ _ := Real.rpow_le_rpow (mul_pos (P.sep_pos j) hk).le (P.H_scale h) (by linarith)

theorem H_ratio (h : P.n k < P.n i) :
    P.sep (level i k) ≤ P.H i / P.H k := (le_div_iff₀ (P.Hpos k)).mpr (P.H_scale (P.gap h))

theorem Hhigh_ratio (h : P.n k < P.n i) {v : Fin J} (hv : v < level i k) :
    P.H i / P.H k ≤ (P.Hhigh i v / P.Hhigh k v) ^ 2 := by
  have hk := P.Hpos k
  have hkv := P.Hhigh_pos k v
  rw [div_pow, div_le_div_iff₀ hk (by positivity)]
  unfold H Hhigh
  rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
  have := P.high_gap h hv
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Plan
end Equilateral.Lower
