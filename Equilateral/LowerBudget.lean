import Equilateral.LowerBlocks

/-!
# Parameter inequalities for the scalar construction

In each row `2 ^ (2 * g j)` is the guaranteed gain ratio at the highest
differing digit. The physical scale ratio is at least as large. The last four
inequalities reserve the stated error budget for a reset, the total weight
of contacts, and both uses of the two-scale kernel estimate.
-/

noncomputable section
open Finset
namespace Equilateral.Lower

/-- One choice of scales, finite fields and digit weights at a prescribed number
of digits. The constants `C`, `δ` and `ε` have already been fixed. -/
structure Budget (p C δ ε : ℝ) (b M J : ℕ) where
  a : Fin J → ℕ
  t : Fin J → ℕ
  m : Fin J → ℕ
  R : Fin J → ℝ
  g : Fin J → ℕ
  d : Fin J → ℕ
  hb : 0 < b
  tags : (∑ j, (a j + t j)) ^ 2 ≤ M * (2 ^ b) ^ J
  slots : (∑ j, (2 ^ b - 1) * d j) ≤ M * (2 ^ b) ^ J
  carry : ∀ j, g j + (∑ l ∈ univ.filter (· < j), (2 ^ b - 1) * d l) ≤ d j
  bits : ∀ j, 0 < t j
  room : ∀ j, 8 ≤ 2 ^ t j
  block : ∀ j, Stage.width b j ≤ 2 ^ t j
  allocated : ∀ j, (m j + 1) * (2 ^ t j) ^ 4 < 2 ^ a j
  previous : ∀ j, (∏ l ∈ univ.filter (· < j), (2 ^ a l * 2 ^ t l) ^ 2) ≤ 2 ^ t j
  reset_pos : ∀ j, 0 < R j
  reset_le : ∀ j, R j ≤ 1
  reset_exact : ∀ j, (2 * (m j : ℝ) + 1) * R j ^ (p - 1) = 1
  tolerance : ∀ j, ((2 : ℝ) ^ t j)⁻¹ ≤ ε ^ 2 * Stage.frac b j ^ 10
  gain : ∀ j, 16 ≤ (2 : ℝ) ^ g j
  separated : ∀ j, 2 ≤ (δ * (∏ l ∈ univ.filter (· ≤ j), R l)) * (2 : ℝ) ^ (2 * g j)
  reset_small : ∀ j, 128 * (2 : ℝ) ^ a j * (2 ^ t j) ^ 2 * R j ^ (p / 2) ≤
    ((2 : ℝ) ^ t j)⁻¹
  gap_small : ∀ j, 128 * C * (2 : ℝ) ^ a j * (2 ^ t j) ^ 4 / 2 ^ (2 * g j) ≤
    ((2 : ℝ) ^ t j)⁻¹
  far_small : ∀ j, 128 * C * (2 : ℝ) ^ a j * 2 ^ t j *
    ((δ * (∏ l ∈ univ.filter (· ≤ j), R l)) * 2 ^ (2 * g j)) ^ (p - 2) ≤
      ((2 : ℝ) ^ t j)⁻¹

def BudgetsExist : Prop :=
  ∀ {p C δ ε : ℝ}, 1 ≤ p → p < 2 → 1 ≤ C → 0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1 →
    ∃ b M : ℕ, 0 < b ∧ 0 < M ∧ ∀ J : ℕ, Nonempty (Budget p C δ ε b M J)

end Equilateral.Lower
