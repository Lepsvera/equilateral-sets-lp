import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The renormalized kernel above the quartic exponent

Here only positive positions are needed.  The leading coefficient is evaluated by
a telescoping binomial identity.  The Taylor bound has two applications: the
half-power estimate for the energy, and decay of the pairings between packets.
-/

noncomputable section
open Finset Set
namespace Equilateral.Higher

/-- The coefficient of `z^j` in the expansion of `(1-z)^p`. -/
def coeff (p : ℝ) (j : ℕ) : ℝ :=
  (-1) ^ j * (descPochhammer ℝ j).eval p / j.factorial

@[simp] lemma coeff_zero (p : ℝ) : coeff p 0 = 1 := by simp [coeff]

lemma coeff_step (p : ℝ) (j : ℕ) :
    coeff p (j + 1) = coeff (p - 1) (j + 1) - coeff (p - 1) j := by
  have hm : (descPochhammer ℝ (j+1)).eval p =
      p * (descPochhammer ℝ j).eval (p - 1) := by
    rw [descPochhammer_succ_left]
    simp [Polynomial.eval_comp]
  have hj : (j.factorial : ℝ) ≠ 0 := by positivity
  have hj' : (j : ℝ) + 1 ≠ 0 := by positivity
  unfold coeff
  rw [hm, descPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    pow_succ]
  field_simp
  ring

lemma coeff_sum (p : ℝ) (r : ℕ) :
    ∑ j ∈ range (r + 1), coeff p j = coeff (p - 1) r := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ, ih, coeff_step p]; ring

private lemma three_lt_binom {p : ℝ} {r : ℕ} (hr : 2 ≤ r) (hp : 2 * (r : ℝ) < p) :
    3 * (r.factorial : ℝ) < (descPochhammer ℝ r).eval (p - 1) := by
  induction r, hr using Nat.le_induction with
  | base =>
    norm_num at hp
    rw [descPochhammer_succ_eval 1, descPochhammer_succ_eval 0]
    norm_num [Nat.factorial]
    nlinarith
  | succ r _ ih =>
    push_cast at hp
    have hr' : 0 < (r.factorial : ℝ) := by positivity
    rw [descPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      mul_left_comm]
    calc
      _ = (3 * (r.factorial : ℝ)) * (r + 1) := by ring
      _ < (descPochhammer ℝ r).eval (p - 1) * (p - 1 - r) :=
        mul_lt_mul_of_pos_of_nonneg' (ih (by linarith)) (by linarith) (by positivity)
          (by linarith [ih (by linarith)])

lemma coeff_gt_three {p : ℝ} {r : ℕ} (hr : 2 ≤ r) (he : Even r)
    (hp : 2 * (r : ℝ) < p) : 3 < coeff (p - 1) r := by
  rw [coeff, he.neg_one_pow, one_mul, lt_div_iff₀ (by positivity)]
  exact three_lt_binom hr hp

/-- Taylor's theorem with a uniform coefficient on a one-sided segment. -/
lemma pow_taylor {p b : ℝ} {n : ℕ} (hb : 0 < b)
    (hc : ContDiffOn ℝ (n + 1) (fun x : ℝ ↦ x ^ p) (Icc (1 - b) 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 0 < z → z ≤ b →
      |(1 - z) ^ p - ∑ j ∈ range (n + 1), coeff p j * z ^ j| ≤ C * z ^ (n+1) := by
  let f : ℝ → ℝ := fun x ↦ x ^ p
  have hd := hc.continuousOn_iteratedDerivWithin (m := n+1) (by simp) (uniqueDiffOn_Icc (by linarith))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro z hz hzb
  have hx : 1 - z < 1 := by linarith
  have hu : uIcc 1 (1-z) = Icc (1-z) 1 := uIcc_of_ge hx.le
  have hf : ContDiffOn ℝ (n + 1) f (uIcc 1 (1-z)) := by
    rw [hu]
    exact hc.mono (Icc_subset_Icc_left (by linarith))
  have eq : taylorWithinEval f n (uIcc 1 (1-z)) 1 (1-z) =
      ∑ j ∈ range (n+1), coeff p j * z ^ j := by
    rw [taylor_within_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx.ne')
      (Real.contDiffAt_rpow_const_of_ne one_ne_zero) left_mem_uIcc,
      iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, Real.one_rpow,
      smul_eq_mul, coeff, show 1-z-1 = -1 * z by ring, mul_pow]
    ring
  obtain ⟨y, hy, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx.ne' hf
  rw [uIoo_of_ge hx.le, Set.mem_Ioo] at hy
  have hym : y ∈ Icc (1-b) 1 := by constructor <;> linarith [hy.1, hy.2]
  have hyi : y ∈ Ioo (1-b) 1 := by constructor <;> linarith [hy.1, hy.2]
  have hyc : ContDiffAt ℝ (↑(n+1 : ℕ)) f y := by
    push_cast
    exact hc.contDiffAt (Icc_mem_nhds_iff.mpr hyi)
  have hC' := hC y hym
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith)) hyc hym,
    Real.norm_eq_abs] at hC'
  have hfac : (1 : ℝ) ≤ (↑(n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n+1)
  change |f (1-z) - _| ≤ _
  rw [← eq, he, abs_div, abs_mul, abs_pow, show 1-z-1 = -z by ring,
    abs_neg, abs_of_pos hz, Nat.abs_cast]
  refine (div_le_self (by positivity) hfac).trans ?_
  exact mul_le_mul_of_nonneg_right (hC'.trans (by linarith [le_abs_self C])) (by positivity)

/-- The homogeneous Taylor polynomial in the second variable. -/
def trunc (p : ℝ) (r : ℕ) (x y : ℝ) : ℝ :=
  ∑ j ∈ range (r + 1), coeff p j * x ^ (p - j) * y ^ j

lemma trunc_ratio (p : ℝ) (r : ℕ) {x y : ℝ} (hx : 0 < x) :
    trunc p r x y = x ^ p * ∑ j ∈ range (r + 1), coeff p j * (y / x) ^ j := by
  rw [trunc, Finset.mul_sum]
  refine sum_congr rfl (fun j _ ↦ ?_)
  rw [Real.rpow_sub hx, Real.rpow_natCast, div_pow]
  ring

lemma trunc_ratio' (p : ℝ) (r : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    trunc p r y x = x ^ p * ∑ j ∈ range (r + 1), coeff p j * (y / x) ^ (p - j) := by
  rw [trunc, Finset.mul_sum]
  refine sum_congr rfl (fun j _ ↦ ?_)
  rw [Real.div_rpow hy.le hx.le, Real.rpow_sub hx, Real.rpow_natCast]
  have : x ^ p ≠ 0 := by positivity
  field_simp

lemma trunc_rem {p b : ℝ} {r : ℕ} (hb : 0 < b) (hle : b ≤ 1)
    (hc : ContDiffOn ℝ (r + 1) (fun x : ℝ ↦ x ^ p) (Icc (1 - b) 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y → y / x ≤ b →
      |(|x-y| ^ p - trunc p r x y)| ≤ C * x ^ p * (y / x) ^ (r+1) := by
  obtain ⟨C, hC, ht⟩ := pow_taylor hb hc
  refine ⟨C, hC, fun x y hx hy hxy ↦ ?_⟩
  have h : y ≤ x := (div_le_one hx).mp (hxy.trans hle)
  rw [abs_of_nonneg (sub_nonneg.mpr h), trunc_ratio p r hx,
    show x-y = x * (1-y/x) by field_simp,
    Real.mul_rpow hx.le (sub_nonneg.mpr (hxy.trans hle)), ← mul_sub, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hx p), mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ht _ (by positivity) hxy) (by positivity)

/-- Add both Taylor polynomials to the negative distance-power kernel. -/
def K (p : ℝ) (r : ℕ) (x y : ℝ) : ℝ := trunc p r x y + trunc p r y x - |x - y| ^ p

theorem K_head {p : ℝ} {r : ℕ} (hr : 2 ≤ r) (he : Even r)
    (hp : 2 * (r : ℝ) < p) : 6 < K p r 1 1 := by
  have hp' : 0 < p := by linarith [Nat.cast_nonneg (α := ℝ) r]
  simp only [K, trunc, Real.one_rpow, one_pow, mul_one, coeff_sum, sub_self, abs_zero,
    Real.zero_rpow hp'.ne', sub_zero]
  linarith [coeff_gt_three hr he hp]

theorem K_half_power {p : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hp : 2 * (r : ℝ) < p) (hq : p < 2 * (r : ℝ) + 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      |K p r x y| ≤ C * x ^ (p/2) * y ^ (p/2) := by
  have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hc : ContDiffOn ℝ (r + 1) (fun x : ℝ ↦ x ^ p) (Icc (1 - 1) 1) := by
    have hd := Real.contDiff_rpow_const_of_le (n := r+1) (p := p) (by push_cast; linarith)
    simpa only [Nat.cast_add, Nat.cast_one] using hd.contDiffOn (s := Set.Icc ((1 : ℝ) - 1) 1)
  obtain ⟨C, hC, ht⟩ := trunc_rem (r := r) zero_lt_one le_rfl hc
  let D := ∑ j ∈ range (r+1), |coeff p j|
  have hD : 0 ≤ D := sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have upper (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ x) :
      |K p r x y| ≤ (C+D) * x ^ (p/2) * y ^ (p/2) := by
    have hxy : y / x ≤ 1 := (div_le_one hx).mpr hyx
    have hd : |∑ j ∈ range (r+1), coeff p j * (y / x) ^ (p - j)| ≤
        D * (y / x) ^ (p/2) := by
      unfold D
      rw [Finset.sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_)
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      have hjr : (j : ℝ) ≤ r := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (by positivity) hxy (by linarith)) (abs_nonneg _)
    have ht' : (y/x) ^ (r+1) ≤ (y/x) ^ (p/2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hxy (by push_cast; linarith)
    calc
      _ = |trunc p r y x - (|x-y| ^ p - trunc p r x y)| := by unfold K; congr 1; ring
      _ ≤ |trunc p r y x| + |(|x-y| ^ p - trunc p r x y)| := abs_sub _ _
      _ ≤ x ^ p * (D * (y/x) ^ (p/2)) + C * x ^ p * (y/x) ^ (p/2) := by
        rw [trunc_ratio' p r hx hy, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx p)]
        exact add_le_add (mul_le_mul_of_nonneg_left hd (by positivity))
          ((ht x y hx hy hxy).trans (mul_le_mul_of_nonneg_left ht' (by positivity)))
      _ = _ := by
        rw [Real.div_rpow hy.le hx.le,
          show x ^ p = x ^ (p/2) * x ^ (p/2) by rw [← Real.rpow_add hx]; ring_nf]
        have : x ^ (p/2) ≠ 0 := by positivity
        field_simp
        ring
  refine ⟨C + D, by positivity, fun x y hx hy ↦ ?_⟩
  rcases le_total y x with h|h
  · exact upper x y hx hy h
  · rw [show K p r x y = K p r y x by unfold K; rw [add_comm, abs_sub_comm x y],
      mul_right_comm]
    exact upper y x hy hx h

end Equilateral.Higher
