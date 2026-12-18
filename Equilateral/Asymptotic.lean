import Equilateral.Paper
import Mathlib.Analysis.Asymptotics.Defs

/-!
# The asymptotic statements of Section 1

The explicit inequalities in the main theorems also give the growth laws
in mathlib's Landau notation. The last result realizes the maximum by an
actual set of rational points exceeding any prescribed linear bound.
-/

open Filter Asymptotics
namespace Equilateral

private lemma theta_of_bounds {f g : ℕ → ℝ} {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n in atTop, 0 ≤ f n ∧ 0 ≤ g n ∧ c * g n ≤ f n ∧ f n ≤ C * g n) :
    f =Θ[atTop] g := by
  constructor
  · refine IsBigO.of_bound C (h.mono fun n hn ↦ ?_)
    rw [Real.norm_of_nonneg hn.1, Real.norm_of_nonneg hn.2.1]
    exact hn.2.2.2
  · refine IsBigO.of_bound c⁻¹ (h.mono fun n hn ↦ ?_)
    rw [Real.norm_of_nonneg hn.1, Real.norm_of_nonneg hn.2.1, le_inv_mul_iff₀ hc]
    exact hn.2.2.1

variable {p : ℝ} {k : ℕ}

/-- The logarithmic branch of Corollary 1.2. -/
theorem logarithmic_theta (h₁ : 1 ≤ p) (hp : 4*(k:ℝ) < p) (hq : p < 4*(k:ℝ)+2) :
    (fun n : ℕ ↦ (equilateralNumber (ENNReal.ofReal p) n : ℝ))
      =Θ[atTop] (fun n : ℕ ↦ (n:ℝ) * Real.log n) := by
  obtain ⟨c,C,hc,_,n₀,h⟩ := logarithmic_growth h₁ hp hq
  refine theta_of_bounds (C := C) hc ?_
  filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop (1:ℕ)] with n hn hn'
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn')
  refine ⟨Nat.cast_nonneg _, mul_nonneg (Nat.cast_nonneg _) hlog, ?_⟩
  simpa only [mul_assoc] using h n hn

/-- The linear branch of Corollary 1.2, including both endpoints. -/
theorem linear_theta (hp : 4*(k:ℝ)+2 ≤ p) (hq : p ≤ 4*(k:ℝ)+4) :
    (fun n : ℕ ↦ (equilateralNumber (ENNReal.ofReal p) n : ℝ))
      =Θ[atTop] (fun n : ℕ ↦ (n:ℝ)) := by
  refine theta_of_bounds (C := ((2*k+2:ℕ):ℝ)) zero_lt_one ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  obtain ⟨hl,hu⟩ := linear_growth hp hq n
  have hub : equilateralNumber (ENNReal.ofReal p) n ≤ (2*k+2)*n := by
    calc
      _ ≤ (2*k+1)*n+1 := hu
      _ ≤ (2*k+1)*n+n := Nat.add_le_add_left hn _
      _ = _ := by ring
  refine ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, ?_, ?_⟩
  · rw [one_mul]
    exact_mod_cast (Nat.le_succ n).trans hl
  · exact_mod_cast hub

/-- The ratio to the dimension tends to infinity in every logarithmic range. -/
theorem ratio_tendsto (h₁ : 1 ≤ p) (hp : 4*(k:ℝ) < p) (hq : p < 4*(k:ℝ)+2) :
    Tendsto (fun n : ℕ ↦ (equilateralNumber (ENNReal.ofReal p) n : ℝ) / n) atTop atTop := by
  refine tendsto_atTop.2 fun B ↦ ?_
  obtain ⟨n₀,h⟩ := superlinear h₁ hp hq B
  filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop (1:ℕ)] with n hn hn'
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn')
  exact ((lt_div_iff₀ hnpos).mpr (h n hn)).le

/-- Taking A = 2 yields rational counterexamples to the 2n bound in every
sufficiently large dimension. The displayed set even attains the maximum. -/
theorem rational_superlinear (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Fin n → ℚ),
      S.card = equilateralNumber 1 n ∧ A*n < S.card ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∑ j, |x j - y j| = 1 := by
  obtain ⟨n₀,h⟩ := superlinear (p := 1) (k := 0) le_rfl (by norm_num) (by norm_num) A
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hb := h n hn
  rw [ENNReal.ofReal_one] at hb
  have hcard : A*n < equilateralNumber 1 n := by exact_mod_cast hb
  obtain ⟨x,hx⟩ := rational_maximum n
  have hi : Function.Injective x := by
    intro i j he
    by_contra hne
    have hh := hx i j hne
    rw [he] at hh
    simp at hh
  refine ⟨Finset.univ.map ⟨x,hi⟩, by simp, by simpa using hcard, ?_⟩
  intro u hu v hv huv
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
  exact hx i j (fun e ↦ huv (congrArg x e))

end Equilateral
