import Equilateral.LowerScale

/-!
# Choosing the parameters uniformly in the number of bands

Only the number of positions varies. The reset exponents are fixed first.
The gain exponent then absorbs the losses from all smaller radii, including
the negative power `p - 2` in the far-field estimate.
-/
noncomputable section
open Finset
namespace Equilateral.Lower
open Rates

private theorem tolerance_bound {ε : ℝ} (he : 0 < ε) {K b n : ℕ}
    (hK : (ε^2)⁻¹ ≤ 2^K) {J : ℕ} (j : Fin J)
    (hn : K + 10 * b * (j.val+1) ≤ n) :
    ((2:ℝ)^n)⁻¹ ≤ ε^2 * Stage.frac b j^10 := by
  have h : (2:ℝ)^K * (((2:ℝ)^b)^(j.val+1))^10 ≤ (2:ℝ)^n := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    convert hn using 1
    ring
  unfold Stage.frac Stage.width
  push_cast
  have h' := (mul_le_mul_of_nonneg_right hK
    (by positivity : 0 ≤ (((2:ℝ)^b)^(j.val+1))^10)).trans h
  simpa only [mul_inv, inv_inv, inv_pow] using inv_anti₀ (by positivity) h'

private theorem exp_eq (L t : ℕ) : (2:ℝ)^(L*t) = ((2:ℝ)^t)^L := by
  rw [mul_comm, pow_mul]

set_option maxHeartbeats 800000 in
/-- All constants in the rates are chosen before the number of levels. -/
theorem budgets_exist : BudgetsExist := by
  intro p C δ ε hp hq hc hd _ he _
  obtain ⟨L, V, hreset⟩ := resets hp hq
  obtain ⟨u, hu⟩ := pow_unbounded_of_one_lt (2 * (L+1) : ℕ) (show 1 < (2:ℕ) by decide)
  let A := 2^u
  let b := 2*u
  let B := 2^b
  have hB : B = A^2 := by unfold B b A; rw [mul_comm, pow_mul]
  have hA : 2 * (L+1) + 1 ≤ A := hu
  have hA' : 2 ≤ A := by omega
  have hb : 0 < b := by
    have hu' : 0 < u := Nat.pos_of_ne_zero (by
      intro hh
      rw [hh, pow_zero] at hu
      omega)
    exact Nat.mul_pos (by decide) hu'
  obtain ⟨H₀,h₀⟩ := exists_nat_gt (((L:ℝ)+3)/(2-p))
  let H := H₀ + 2*V + L + 6
  have hH : L + 6 ≤ H := by unfold H; omega
  have hV : 2 * V + 1 ≤ H := by unfold H; omega
  have hh : (L:ℝ) + 3 ≤ H * (2 - p) := by
    rw [← div_le_iff₀ (by linarith : 0 < 2 - p)]
    refine h₀.le.trans ?_
    exact_mod_cast (show H₀ ≤ H by unfold H; omega)
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (max (128*C) (max (δ⁻¹) (ε^2)⁻¹))
    (show (1:ℝ) < 2 by norm_num)
  obtain ⟨hKc,hKd,hKe⟩ : 128*C ≤ 2^K ∧ δ⁻¹ ≤ 2^K ∧ (ε^2)⁻¹ ≤ 2^K := by
    simpa only [max_le_iff] using hK.le
  let N := K + 10*b
  have hN : 0 < N := by unfold N; omega
  let M := N^2 + 2 * (H*N)
  refine ⟨b, M, hb, by unfold M; positivity, fun J ↦ ?_⟩
  let t (j : Fin J) := N * A^j.val
  have hs (j : Fin J) : K + 10*b*(j.val+1) ≤ t j := by
    have hj := growth hA' j.val
    unfold t N
    rw [add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul_left _ hj)
  have hlarge (j : Fin J) : (2:ℝ)^K ≤ 2^t j :=
    pow_le_pow_right₀ (by norm_num) ((Nat.le_add_right _ _).trans (hs j))
  have hr (j : Fin J) : 128 ≤ (2:ℝ)^t j := by
    linarith only [hc, hKc, hlarge j]
  have hrn (j : Fin J) : 8 ≤ (2:ℕ)^t j := by
    exact_mod_cast (show (8:ℝ) ≤ 2^t j by linarith only [hr j])
  let F (j : Fin J) := (hreset _ (hrn j)).some
  have hgain (j : Fin J) : 16 ≤ ((2:ℝ)^t j)^H := by
    have h16 : 16 ≤ (2:ℝ)^t j := by linarith only [hr j]
    exact h16.trans (le_self_pow₀ (by linarith only [h16]) (by omega))
  have sep (j : Fin J) : ((2:ℝ)^t j)^H ≤
      δ * (∏ l ∈ univ.filter (· ≤ j), (F l).R) * ((2:ℝ)^t j)^(2*H) :=
    separated (by linarith only [hr j]) hd (hKd.trans (hlarge j)) (prefix_reset hA F j) hV
  refine ⟨⟨fun j ↦ L * t j, t, fun j ↦ (F j).m, fun j ↦ (F j).R,
    fun j ↦ H * t j, fun j ↦ weight A B (H*N) j.val, hb,
    (tags hA hB N J).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),
    (slots hA' hB (H*N) J).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)),
    carry hA' hB H N, fun j ↦ Nat.mul_pos hN (pow_pos (by omega) _), hrn, ?_,
    (fun j ↦ by rw [mul_comm L, pow_mul 2 (t j) L]; exact (F j).slots), previous hA N, fun j ↦ (F j).pos, fun j ↦ (F j).le,
    fun j ↦ (F j).moment, fun j ↦ tolerance_bound he hKe j (hs j), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    unfold Stage.width
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have hn := hs j
    rw [mul_assoc 10] at hn
    omega
  · intro j
    rw [exp_eq]
    exact hgain j
  · intro j
    rw [← mul_assoc 2 H, exp_eq]
    exact le_trans (show (2:ℝ) ≤ ((2:ℝ)^t j)^H by linarith only [hgain j]) (sep j)
  · intro j
    rw [exp_eq]
    apply reset_cost (hr j)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (F j).top
  · intro j
    rw [← mul_assoc 2 H, exp_eq, exp_eq (2*H)]
    exact gap_cost (hKc.trans (hlarge j)) hc hH
  · intro j
    rw [← mul_assoc 2 H, exp_eq, exp_eq (2*H)]
    exact far_cost (hKc.trans (hlarge j)) hc hq hh (sep j)

end Equilateral.Lower
