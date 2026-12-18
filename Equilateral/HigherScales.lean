import Equilateral.HigherContact
import Equilateral.HigherGeometric
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform estimates for the separated scales

For a pair of scales the smaller radius supplies its full energy factor.
The additional power of the ratio is strictly positive, including at odd
integer exponents.
-/

noncomputable section
open Filter
open scoped Topology
namespace Equilateral.Higher

variable {p R x y C : ℝ} {τ : Atom} {j l : ℕ}

def ratio (p R : ℝ) : ℝ := R ^ (p - (⌊p⌋₊ + 1 : ℝ))

lemma ratio_eq (p : ℝ) (hR : 0 < R) :
    ratio p R = R^p * (R⁻¹) ^ (⌊p⌋₊+1) := by
  rw [ratio, Real.rpow_sub hR, inv_pow, div_eq_mul_inv, ← Real.rpow_natCast, Nat.cast_succ]

lemma ratio_pos (p : ℝ) (hR : 0 < R) : 0 < ratio p R := Real.rpow_pos_of_pos hR _

lemma ratio_tendsto (p : ℝ) : Tendsto (ratio p) atTop (𝓝 0) := by
  have h : 0 < (⌊p⌋₊:ℝ) + 1 - p := by linarith [Nat.lt_floor_add_one p]
  unfold ratio
  simpa only [neg_sub] using tendsto_rpow_neg_atTop h

lemma ratio_upper (hp : 1 ≤ p) (hR : 1 ≤ R) : (R^p)⁻¹ ≤ ratio p R := by
  rw [← Real.rpow_neg (show 0 ≤ R by linarith), ratio]
  exact Real.rpow_le_rpow_of_exponent_le hR (by linarith [Nat.floor_le (by linarith : 0 ≤ p)])

lemma pow_rpow (hR : 0 < R) (p : ℝ) (j : ℕ) : (R^j)^p = (R^p)^j := by
  rw [← Real.rpow_natCast_mul hR.le, mul_comm, Real.rpow_mul_natCast hR.le]

lemma earlier_weight (hp : 1 ≤ p) (hR : 1 ≤ R) (hjl : j ≤ l) :
    (R^p)^j ≤ (R^p)^l * ratio p R ^ Nat.dist j l := by
  have h : 0 < R^p := Real.rpow_pos_of_pos (by linarith) p
  rw [Nat.dist_eq_sub_of_le hjl]
  calc
    _ = (R^p)^l * ((R^p)⁻¹)^(l-j) := by
      rw [inv_pow, show (R^p)^l = (R^p)^j * (R^p)^(l-j) by rw [← pow_add, Nat.add_sub_of_le hjl]]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (ratio_upper hp hR) _) (by positivity)

def atScale (τ : Atom) (R : ℝ) (j : ℕ) (x : ℝ) : Atom :=
  dilate (R ^ j * (1+x)) τ

lemma atScale_zero (τ : Atom) (R : ℝ) (j : ℕ) : atScale τ R j 0 = dilate (R^j) τ := by
  simp [atScale]

private lemma radius_ratio (hR : 1 ≤ R) (hx : Small p x) (hy : Small p y) (hjl : j ≤ l) :
    (R^j * (1+x)) / (R^l * (1+y)) ≤ 4 * (R⁻¹)^(l-j) := by
  have h : 0 < R := by linarith
  have h₁ : (1+x)/(1+y) ≤ 4 := by
    rw [div_le_iff₀ hy.pos]
    linarith [(abs_le.mp hx.1).2,(abs_le.mp hy.1).1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (pow_nonneg (by positivity) _))
  have hy' := hy.pos
  rw [inv_pow, show R^l = R^j * R^(l-j) by rw [← pow_add, Nat.add_sub_of_le hjl]]
  exact le_of_eq (by field_simp)

/-- This is the normalized contribution from one pair of packets. -/
lemma scales_ordered (hC : 0 < C)
    (h : ∀ t : ℝ, 0 < t → t ≤ 4 → |profile p τ t| ≤ C * t ^ (⌊p⌋₊+1))
    (hR : 1 ≤ R) (hx : Small p x) (hy : Small p y) (hjl : j ≤ l) :
    |Q p (atScale τ R j x) (atScale τ R l y)| ≤
      (2 * C * 4 ^ (⌊p⌋₊+1)) * (R^p)^j * ratio p R ^ (l-j) := by
  have hR' : 0 < R := by linarith
  have hx' := hx.pos
  have hy' := hy.pos
  have hb : 0 < R^l * (1+y) := by positivity
  have hr := radius_ratio hR hx hy hjl
  have h4 : 4 * (R⁻¹)^(l-j) ≤ 4 := by
    exact mul_le_of_le_one_right (by norm_num)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR))
  have hw : (R^l * (1+y))^p ≤ (R^p)^l * 2 := by
    rw [Real.mul_rpow (by positivity) (by positivity),pow_rpow hR']
    exact mul_le_mul_of_nonneg_left (by linarith [hy.2.2]) (by positivity)
  rw [atScale,atScale,profile_ratio p τ _ hb,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hb _)]
  have hpos : 0 < R^j * (1+x) / (R^l * (1+y)) := by positivity
  refine (mul_le_mul hw ((h _ hpos (hr.trans h4)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hr _) hC.le))
    (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [ratio_eq p hR', mul_pow (R^p), mul_pow (4:ℝ), ← pow_mul, ← pow_mul (R⁻¹),
    Nat.mul_comm (l-j), show (R^p)^l = (R^p)^j * (R^p)^(l-j) by
      rw [← pow_add, Nat.add_sub_of_le hjl]]
  ring

lemma scales_pair (hp : 1 ≤ p) (hC : 0 < C)
    (h : ∀ t : ℝ, 0 < t → t ≤ 4 → |profile p τ t| ≤ C * t ^ (⌊p⌋₊+1))
    (hR : 1 ≤ R) (hx : Small p x) (hy : Small p y) (j l : ℕ) :
    |Q p (atScale τ R j x) (atScale τ R l y)| ≤
      (2 * C * 4 ^ (⌊p⌋₊+1)) * (R^p)^l * ratio p R ^ Nat.dist j l := by
  rcases le_total j l with hj|hl
  · rw [Nat.dist_eq_sub_of_le hj]
    have hρ := ratio_pos p (by linarith : 0 < R)
    exact (scales_ordered hC h hR hx hy hj).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (Real.one_le_rpow hR (by linarith : 0 ≤ p)) hj) (by positivity))
        (by positivity))
  · rw [Nat.dist_eq_sub_of_le_right hl, Q_comm]
    exact scales_ordered hC h hR hy hx hl

end Equilateral.Higher
