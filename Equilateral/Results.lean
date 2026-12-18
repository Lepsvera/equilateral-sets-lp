import Equilateral.Construction
import Equilateral.Extremal

/-!
# Growth of equilateral sets in finite-dimensional real ℓp spaces

See `number_spec` for the meaning of the maximum, `construct` for the
logarithmic lower bound as an existence theorem, and `classification` for
the complete growth statement. All finite-dimensional bounds here are
uniform in the dimension, with the exponent fixed.
-/
open scoped ENNReal
namespace Equilateral

variable {p : ℝ} {k : ℕ}

/-- At a fixed exponent, the maximum is bounded above and below by
positive multiples of n log n in all sufficiently large dimensions. -/
def LogarithmicGrowth (p : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    c * n * Real.log n ≤ (equilateralNumber (ENNReal.ofReal p) n : ℝ) ∧
    (equilateralNumber (ENNReal.ofReal p) n : ℝ) ≤ C * n * Real.log n

/-- The logarithmic growth law on every open interval (4k, 4k+2)
in the range p ≥ 1. -/
theorem logarithmic_growth (h₁ : 1 ≤ p) (hp : 4*(k:ℝ) < p) (hq : p < 4*(k:ℝ)+2) :
    LogarithmicGrowth p := by
  obtain ⟨c,hc,n₀,hlo⟩ := construct h₁ hp hq
  obtain ⟨C,hC,hhi⟩ := Upper.logarithmic h₁ hp hq
  have h₁' := ENNReal.one_le_ofReal.mpr h₁
  refine ⟨c,C,hc,hC,max n₀ 2,fun n hn ↦ ?_⟩
  obtain ⟨m,hm,h⟩ := hlo n (le_trans (le_max_left _ _) hn)
  exact ⟨hm.trans (Nat.cast_le.mpr (h.le_number h₁')),
    hhi n _ (le_trans (le_max_right _ _) hn) ((number_attained h₁' n).hasConfig h₁)⟩

/-- Every fixed linear bound is exceeded in every sufficiently large dimension. -/
theorem superlinear (h₁ : 1 ≤ p) (hp : 4*(k:ℝ) < p) (hq : p < 4*(k:ℝ)+2) (B : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → B * n < (equilateralNumber (ENNReal.ofReal p) n : ℝ) := by
  obtain ⟨c,_,hc,_,n₀,h⟩ := logarithmic_growth h₁ hp hq
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp (B/c))
  refine ⟨max n₀ m, fun n hn ↦ ?_⟩
  obtain ⟨hn₀,hmn⟩ := max_le_iff.mp hn
  have hne := hm.trans_le (Nat.cast_le.mpr hmn)
  have hnpos := (Real.exp_pos _).trans hne
  have hlog := Real.log_lt_log (Real.exp_pos _) hne
  rw [Real.log_exp] at hlog
  apply lt_of_lt_of_le _ (h n hn₀).1
  calc
    B * n < (Real.log n * c) * n := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hlog) hnpos
    _ = _ := by ring

/-- Explicit two-sided bounds, including the even endpoints. -/
theorem linear_growth (hp : 4*(k:ℝ)+2 ≤ p) (hq : p ≤ 4*(k:ℝ)+4) (n : ℕ) :
    n+1 ≤ equilateralNumber (ENNReal.ofReal p) n ∧
    equilateralNumber (ENNReal.ofReal p) n ≤ (2*k+1)*n+1 := by
  have h₁ : 1 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h₁' := ENNReal.one_le_ofReal.mpr h₁
  exact ⟨(simplex_metric n h₁).le_number h₁',
    Upper.linear hp hq ((number_attained h₁' n).hasConfig h₁)⟩

/-- The linear bounds agree throughout the first closed interval. -/
theorem exact_two_four (hp : 2 ≤ p) (hq : p ≤ 4) (n : ℕ) :
    equilateralNumber (ENNReal.ofReal p) n = n+1 := by
  obtain ⟨hl,hu⟩ := linear_growth (k := 0) (p := p) (by simpa) (by simpa) n
  exact le_antisymm (by simpa using hu) hl

/-- The maximum for the supremum norm is attained by the binary cube. -/
theorem exact_infty (n : ℕ) : equilateralNumber ∞ n = 2^n :=
  le_antisymm (number_attained le_top n).cube_le ((cube n).le_number le_top)

/-- Even an extremal set in ℓ₁ can be realized with rational coordinates. -/
theorem rational_maximum (n : ℕ) :
    ∃ x : Fin (equilateralNumber 1 n) → Fin n → ℚ,
      ∀ i j, i ≠ j → ∑ l, |x i l - x j l| = 1 := by
  have h : UnitConfig (ENNReal.ofReal 1) n (equilateralNumber 1 n) := by
    simpa using number_attained (q := 1) le_rfl n
  exact (h.hasConfig le_rfl).rational

/-- Classification at each real exponent from one up. The closed ranges
record concrete inequalities valid in every dimension. -/
theorem finite_classification (h₁ : 1 ≤ p) :
    ∃ k : ℕ, (4*(k:ℝ) < p ∧ p < 4*(k:ℝ)+2 ∧ LogarithmicGrowth p) ∨
      (4*(k:ℝ)+2 ≤ p ∧ p ≤ 4*(k:ℝ)+4 ∧
        ∀ n : ℕ, n+1 ≤ equilateralNumber (ENNReal.ofReal p) n ∧
          equilateralNumber (ENNReal.ofReal p) n ≤ (2*k+1)*n+1) := by
  obtain ⟨k,⟨hl,hu⟩ | ⟨hl,hu⟩⟩ := exponent_ranges h₁
  · exact ⟨k,Or.inl ⟨hl,hu,logarithmic_growth h₁ hl hu⟩⟩
  · exact ⟨k,Or.inr ⟨hl,hu,linear_growth hl hu⟩⟩

/-- The classification of all real ℓp norms, including the supremum norm. -/
theorem classification :
    (∀ p : ℝ, 1 ≤ p → ∃ k : ℕ,
      (4*(k:ℝ) < p ∧ p < 4*(k:ℝ)+2 ∧ LogarithmicGrowth p) ∨
      (4*(k:ℝ)+2 ≤ p ∧ p ≤ 4*(k:ℝ)+4 ∧
        ∀ n : ℕ, n+1 ≤ equilateralNumber (ENNReal.ofReal p) n ∧
          equilateralNumber (ENNReal.ofReal p) n ≤ (2*k+1)*n+1)) ∧
    (∀ n : ℕ, equilateralNumber ∞ n = 2^n) :=
  ⟨fun _ ↦ finite_classification, exact_infty⟩

end Equilateral
