import Equilateral.LowerConstruction
import Equilateral.LowerFamily
import Equilateral.Higher
import Equilateral.HigherBound
import Equilateral.Rational
import Equilateral.Elementary

/-!
# Logarithmic constructions, in the metric of real ℓp

The two construction arguments have different inputs. They both produce
the same quantified bound for all sufficiently large dimensions.
The case p = 1 also has unit distance over the rational numbers.
-/
open scoped ENNReal
namespace Equilateral

variable {p : ℝ} {k : ℕ}

/-- The lower bound before normalizing and passing to the metric. -/
theorem construct_power (h₁ : 1 ≤ p) (hp : 4*(k:ℝ) < p) (hq : p < 4*(k:ℝ)+2) :
    LogLowerBound p := by
  cases k with
  | zero =>
    have hp' : p < 2 := by simpa using hq
    exact Lower.ScalarFamily.logLowerBound h₁ hp' (Lower.scalar_family h₁ hp')
  | succ k =>
    exact Higher.Available.logLowerBound (zero_lt_one.trans_le h₁)
      (Higher.available (Nat.succ_pos _) hp hq)

/-- There are at least c n log n distinct points at pairwise distance one
in every sufficiently large dimension, with c depending only on p. -/
theorem construct (h₁ : 1 ≤ p) (hp : 4*(k:ℝ) < p) (hq : p < 4*(k:ℝ)+2) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ m : ℕ, c * n * Real.log n ≤ m ∧ UnitConfig (ENNReal.ofReal p) n m := by
  obtain ⟨c,hc,n₀,h⟩ := construct_power h₁ hp hq
  refine ⟨c,hc,n₀,fun n hn ↦ ?_⟩
  obtain ⟨m,hm,hx⟩ := h n hn
  exact ⟨m,hm,hx.unitConfig h₁⟩

/-- At p = 1 the logarithmic construction admits rational coordinates. -/
theorem construct_rational :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ m : ℕ, c * n * Real.log n ≤ m ∧
        ∃ x : Fin m → Fin n → ℚ, ∀ i j, i ≠ j → ∑ l, |x i l - x j l| = 1 := by
  obtain ⟨c,hc,n₀,h⟩ := construct_power (k := 0) (p := 1) le_rfl (by norm_num) (by norm_num)
  refine ⟨c,hc,n₀,fun n hn ↦ ?_⟩
  obtain ⟨m,hm,hx⟩ := h n hn
  exact ⟨m,hm,hx.rational⟩

end Equilateral
