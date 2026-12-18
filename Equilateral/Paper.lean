import Equilateral.Results

/-!
# Statements in the notation of the paper

The three public statements here use only types and operations from Lean and
mathlib. The proofs connect them to the internal configuration, spectrum and
extremal-number definitions. The coordinates are plain functions for the
first two statements. The last uses the actual distance on mathlib's PiLp.
-/

open scoped ENNReal
namespace Equilateral

private theorem forget_labels {V : Type} {m : ℕ} {P : V → V → Prop}
    (x : Fin m → V) (hx : ∀ i j, i ≠ j → P (x i) (x j)) (hirr : ∀ v, ¬ P v v) :
    ∃ S : Finset V, S.card = m ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → P a b := by
  have hi : Function.Injective x := by
    intro i j h
    by_contra ne
    exact hirr (x j) (h ▸ hx i j ne)
  refine ⟨Finset.univ.map ⟨x, hi⟩, by simp, ?_⟩
  intro a ha b hb hab
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hb
  exact hx i j (fun h ↦ hab (congrArg x h))

/-- The logarithmic construction as an actual finite set of real vectors. -/
theorem construct_coordinates {p : ℝ} {k : ℕ}
    (h₁ : 1 ≤ p) (hp : 4 * (k : ℝ) < p) (hq : p < 4 * (k : ℝ) + 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ S : Finset (Fin n → ℝ), c * n * Real.log n ≤ S.card ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∑ j, |x j - y j| ^ p = 1 := by
  have hp' : p ≠ 0 := (zero_lt_one.trans_le h₁).ne'
  obtain ⟨c,hc,n₀,h⟩ := construct_power h₁ hp hq
  refine ⟨c,hc,n₀,fun n hn ↦ ?_⟩
  obtain ⟨m,hm,hx⟩ := h n hn
  obtain ⟨x,he⟩ := hx.unitPower hp'
  obtain ⟨S,hS,heq⟩ := forget_labels (P := fun a b ↦ powerDist p a b = 1)
    x he (fun v ↦ by rw [powerDist_self hp']; exact zero_ne_one)
  exact ⟨S,by rwa [hS],heq⟩

/-- The endpoint construction with rational coordinates and unit distance. -/
theorem construct_rational_coordinates :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ S : Finset (Fin n → ℚ), c * n * Real.log n ≤ S.card ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∑ j, |x j - y j| = 1 := by
  obtain ⟨c,hc,n₀,h⟩ := construct_rational
  refine ⟨c,hc,n₀,fun n hn ↦ ?_⟩
  obtain ⟨m,hm,x,hx⟩ := h n hn
  obtain ⟨S,hS,heq⟩ := forget_labels (P := fun a b : Fin n → ℚ ↦ ∑ j, |a j - b j| = 1)
    x hx (fun v ↦ by simp)
  exact ⟨S,by rwa [hS],heq⟩

/-- The growth law. The first conjunct characterizes E by attainment at
unit distance and comparison to every subset at any positive distance.
The remaining conjuncts give the bounds, including the exact values. -/
theorem growth_law :
    ∃ E : ℝ≥0∞ → ℕ → ℕ,
      (∀ q : ℝ≥0∞, 1 ≤ q → ∀ n : ℕ,
        (∃ S : Set (PiLp q (fun _ : Fin n ↦ ℝ)), S.Finite ∧ S.ncard = E q n ∧
          ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = 1) ∧
        (∀ (S : Set (PiLp q (fun _ : Fin n ↦ ℝ))) (D : ℝ), 0 < D →
          (∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = D) → S.Finite ∧ S.ncard ≤ E q n)) ∧
      (∀ (p : ℝ) (k : ℕ), 1 ≤ p → 4 * (k : ℝ) < p → p < 4 * (k : ℝ) + 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
          c * n * Real.log n ≤ (E (ENNReal.ofReal p) n : ℝ) ∧
          (E (ENNReal.ofReal p) n : ℝ) ≤ C * n * Real.log n) ∧
      (∀ (p : ℝ) (k : ℕ), 4 * (k : ℝ) + 2 ≤ p → p ≤ 4 * (k : ℝ) + 4 → ∀ n : ℕ,
        n + 1 ≤ E (ENNReal.ofReal p) n ∧ E (ENNReal.ofReal p) n ≤ (2*k+1)*n + 1) ∧
      (∀ p : ℝ, 2 ≤ p → p ≤ 4 → ∀ n : ℕ, E (ENNReal.ofReal p) n = n + 1) ∧
      (∀ n : ℕ, E ∞ n = 2^n) :=
  ⟨equilateralNumber, fun _ ↦ number_spec, fun _ _ ↦ logarithmic_growth,
    fun _ _ ↦ linear_growth, fun _ ↦ exact_two_four, exact_infty⟩

end Equilateral
