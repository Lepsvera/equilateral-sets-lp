import Equilateral.LowerDigits
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

/-!
# Uniform reset parameters

A band with `r = 2^t` uses `m` repeated pairs and one additional slot.
Balancing the signed moment determines the radius `R` exactly for `p > 1`.
At `p = 1` the single slot already balances it and we can choose `R` directly.
-/
noncomputable section
open Finset
namespace Equilateral.Lower.Rates

structure Reset (p : ℝ) (L V r : ℕ) where
  m : ℕ
  R : ℝ
  slots : (m+1) * r^4 < r^L
  pos : 0 < R
  le : R ≤ 1
  moment : (2 * (m:ℝ) + 1) * R^(p-1) = 1
  bot : ((r:ℝ)^V)⁻¹ ≤ R
  top : R^(p/2) ≤ ((r:ℝ)^(L+4))⁻¹

private theorem reset_one (r : ℕ) (hr : 8 ≤ r) : Nonempty (Reset 1 6 20 r) := by
  have hr' : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  refine ⟨⟨0, ((r:ℝ)^20)⁻¹, ?_, by positivity, ?_, by simp, le_rfl, ?_⟩⟩
  · simpa using (Nat.pow_lt_pow_right (show 1 < r by omega) (show 4 < 6 by decide))
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ hr'.le)
  · rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by positivity),
      show (20:ℕ) * ((1:ℝ)/2) = ((6+4:ℕ):ℝ) by norm_num, Real.rpow_natCast]

private theorem space {r : ℕ} (hr : 8 ≤ r) (U : ℕ) : (r^U+1) * r^4 < r^(U+6) := by
  have hk : 0 < r^U := by exact Nat.pow_pos (by omega)
  calc
    _ ≤ r^(U+1) * r^4 := by
      rw [pow_succ r U]
      apply Nat.mul_le_mul_right
      nlinarith
    _ = r^(U+5) := by rw [← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by omega) (by omega)

private theorem reset_many {p : ℝ} (hp : 1 < p) {U V : ℕ}
    (hU : (U+10:ℝ) ≤ U * ((p-1)⁻¹ * (p/2)))
    (hV : (U+1:ℝ) * (p-1)⁻¹ ≤ V) (r : ℕ) (hr : 8 ≤ r) :
    Nonempty (Reset p (U+6) V r) := by
  have hr' : (8:ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : (1:ℝ) ≤ r := by linarith
  have hr0 : (0:ℝ) < r := by linarith
  let S := 2 * (r:ℝ)^U + 1
  have hS : 0 < S := by unfold S; positivity
  have hm := one_le_pow₀ (n := U) hr1
  have hs : (r:ℝ)^U ≤ S := by unfold S; linarith
  have hs' : S ≤ (r:ℝ)^(U+1) := by unfold S; rw [pow_succ]; nlinarith
  have he : 0 < p-1 := by linarith
  have hw := inv_pos.mpr he
  have hsw : 0 < S^((p-1)⁻¹) := by positivity
  refine ⟨⟨r^U, (S^((p-1)⁻¹))⁻¹, space hr _, by positivity,
    inv_le_one_of_one_le₀ (Real.one_le_rpow (hm.trans hs) hw.le), ?_, ?_, ?_⟩⟩
  · rw [Nat.cast_pow, Real.inv_rpow hsw.le, ← Real.rpow_mul hS.le,
      inv_mul_cancel₀ he.ne', Real.rpow_one]
    exact mul_inv_cancel₀ hS.ne'
  · apply inv_anti₀ hsw
    refine (Real.rpow_le_rpow hS.le hs' hw.le).trans ?_
    rw [← Real.rpow_natCast_mul hr0.le, ← Real.rpow_natCast _ V]
    apply Real.rpow_le_rpow_of_exponent_le hr1
    push_cast
    exact hV
  · rw [Real.inv_rpow hsw.le, ← Real.rpow_mul hS.le]
    apply inv_anti₀ (by positivity)
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hs
      (mul_nonneg hw.le (by linarith : 0 ≤ p/2)))
    rw [← Real.rpow_natCast_mul hr0.le, ← Real.rpow_natCast _ (U+6+4)]
    apply Real.rpow_le_rpow_of_exponent_le hr1
    push_cast
    linarith

theorem resets {p : ℝ} (hp : 1 ≤ p) (hq : p < 2) :
    ∃ L V : ℕ, ∀ r : ℕ, 8 ≤ r → Nonempty (Reset p L V r) := by
  rcases hp.eq_or_lt with rfl | hp
  · exact ⟨6, 20, reset_one⟩
  have he : 0 < p - 1 := by linarith
  have hs : 0 < (p-1)⁻¹ * (p/2) - 1 := by
    rw [sub_pos, lt_inv_mul_iff₀ he]
    linarith
  obtain ⟨U, hU⟩ := exists_nat_gt (10 / ((p-1)⁻¹ * (p/2) - 1))
  obtain ⟨V, hV⟩ := exists_nat_gt ((U+1:ℝ) * (p-1)⁻¹)
  refine ⟨U+6, V, reset_many hp ?_ hV.le⟩
  rw [div_lt_iff₀ hs] at hU
  linarith


/-- Convert the lower bounds on individual resets to one for the entire
prefix. The factor two is independent of the length of the prefix. -/
theorem prefix_reset {L V A N J : ℕ} {p : ℝ} (hA : 2 * (L+1) + 1 ≤ A)
    (F : ∀ l : Fin J, Reset p L V (2 ^ (N * A^l.val))) (j : Fin J) :
    (((2:ℝ)^(N * A^j.val))^(2 * V))⁻¹ ≤
      ∏ l ∈ univ.filter (· ≤ j), (F l).R := by
  refine le_trans ?_ (prod_le_prod₀ (fun _ _ ↦ by positivity) (fun l _ ↦ (F l).bot))
  simp only [Nat.cast_pow, Nat.cast_ofNat, prod_inv_distrib, ← pow_mul,
    prod_pow_eq_pow_sum, ← sum_mul]
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  rw [sum_through j (fun l ↦ N * A^l), sum_range_succ, ← mul_assoc]
  apply Nat.mul_le_mul_right
  have h := prefix_bound hA N j.val
  have h' : (∑ l ∈ range j.val, N * A ^ l) ≤ 2 * (L+1) * (∑ l ∈ range j.val, N * A ^ l) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem reset_cost {r w p : ℝ} {L : ℕ} (hr : 128 ≤ r)
    (hw : w^(p/2) ≤ (r^(L+4))⁻¹) :
    128 * r^L * r^2 * w^(p/2) ≤ r⁻¹ := by
  have hr0 : 0 < r := by linarith
  calc
    _ ≤ r * r^L * r^2 * (r^(L+4))⁻¹ := by
      refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 128 * r^L * r^2)).trans ?_
      gcongr
    _ = r⁻¹ := by rw [pow_add]; field_simp

theorem gap_cost {r C : ℝ} {H L : ℕ} (hr : 128 * C ≤ r) (hc : 1 ≤ C)
    (hH : L + 6 ≤ H) : 128 * C * r^L * r^4 / r^(2*H) ≤ r⁻¹ := by
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  calc
    _ ≤ r * r^L * r^4 / r^(L+6) := by
      exact div_le_div₀ (by positivity) (by gcongr) (by positivity)
        (pow_le_pow_right₀ hr1 (by omega))
    _ = r⁻¹ := by rw [pow_add]; field_simp

theorem separated {r δ w : ℝ} {H V : ℕ} (hr : 1 ≤ r) (hd : 0 < δ)
    (hd' : δ⁻¹ ≤ r) (hw : (r^(2*V))⁻¹ ≤ w) (hH : 2*V+1 ≤ H) :
    r^H ≤ δ * w * r^(2*H) := by
  have hr0 : 0 < r := by linarith
  have he : r⁻¹ ≤ δ := (inv_le_comm₀ hr0 hd).mpr hd'
  calc
    _ = r⁻¹ * (r^(2*V))⁻¹ * r^(H+(2*V+1)) := by
      rw [pow_add, pow_add, pow_one]; field_simp
    _ ≤ δ * w * r^(2*H) :=
      mul_le_mul (mul_le_mul he hw (by positivity) hd.le)
        (pow_le_pow_right₀ hr (by omega)) (by positivity)
        (mul_nonneg hd.le ((by positivity : 0 ≤ (r^(2*V))⁻¹).trans hw))

theorem far_cost {r C a p : ℝ} {H L : ℕ} (hr : 128 * C ≤ r) (hc : 1 ≤ C)
    (hp : p < 2) (hh : (L:ℝ) + 3 ≤ H * (2 - p)) (ha : r^H ≤ a) :
    128 * C * r^L * r * a^(p-2) ≤ r⁻¹ := by
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have h : a^(p-2) ≤ (r^(L+3))⁻¹ := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) ha (by linarith : p-2 ≤ 0)).trans ?_
    rw [← Real.rpow_natCast_mul hr0.le, ← Real.rpow_natCast _ (L+3),
      ← Real.rpow_neg hr0.le]
    apply Real.rpow_le_rpow_of_exponent_le hr1
    push_cast
    linarith
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  calc
    _ ≤ r * r^L * r * (r^(L+3))⁻¹ := by gcongr
    _ = r⁻¹ := by rw [pow_add]; field_simp

end Equilateral.Lower.Rates
