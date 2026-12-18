import Equilateral.Elementary
import Equilateral.Sets
import Equilateral.UpperBound
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The equilateral number

The definition uses a supremum of natural numbers. For every exponent
from one through infinity, we show that the supremum is attained, and
bounds all subsets with any positive common distance.
-/
noncomputable section
open scoped ENNReal
namespace Equilateral

/-- The maximum size of a unit equilateral configuration in dimension n.
The theorems below prove that this maximum exists when 1 ≤ q. -/
def equilateralNumber (q : ℝ≥0∞) (n : ℕ) := sSup {m : ℕ | UnitConfig q n m}

variable {q : ℝ≥0∞} {p : ℝ} {n m : ℕ}

/-- A multiple of four belongs to the preceding closed interval. -/
theorem exponent_ranges (h₁ : 1 ≤ p) :
    ∃ k : ℕ, (4*(k:ℝ) < p ∧ p < 4*(k:ℝ)+2) ∨
      (4*(k:ℝ)+2 ≤ p ∧ p ≤ 4*(k:ℝ)+4) := by
  let k := ⌊p/4⌋₊
  have hl : 4*(k:ℝ) ≤ p := by
    have ht : (k:ℝ) ≤ p/4 := Nat.floor_le (by linarith)
    linarith
  have hu : p < 4*(k:ℝ)+4 := by
    have ht : p/4 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  rcases hl.eq_or_lt with he | ht
  · cases hk : k with
    | zero => simp [hk] at he; linarith
    | succ j =>
      rw [hk,Nat.cast_succ] at he
      exact ⟨j, Or.inr ⟨by linarith,by linarith⟩⟩
  · rcases lt_or_ge p (4*(k:ℝ)+2) with h | h
    · exact ⟨k,Or.inl ⟨ht,h⟩⟩
    · exact ⟨k,Or.inr ⟨h,hu.le⟩⟩

theorem UnitConfig.cube_le (h : UnitConfig ∞ n m) : m ≤ 2^n := by
  obtain ⟨x,hx⟩ := h
  simpa only [Fintype.card_fin] using cube_upper x zero_lt_one hx

private theorem finite_bdd (hp : 1 ≤ p) (n : ℕ) :
    BddAbove {m : ℕ | UnitConfig (ENNReal.ofReal p) n m} := by
  obtain ⟨k,⟨hl,hu⟩ | ⟨hl,hu⟩⟩ := exponent_ranges hp
  · obtain ⟨C,_,hc⟩ := Upper.dyadic hp hl hu
    refine ⟨C * (n+1) * (Nat.log 2 (n+1) + 1), fun m hm ↦ ?_⟩
    exact hc (n+1) m (Nat.succ_pos _) ((UnitConfig.hasConfig hm hp).pad
      (zero_lt_one.trans_le hp).ne' (Nat.le_succ n))
  · exact ⟨(2*k+1)*n+1, fun _ hm ↦ Upper.linear hl hu (UnitConfig.hasConfig hm hp)⟩

theorem unit_bdd (hq : 1 ≤ q) (n : ℕ) : BddAbove {m : ℕ | UnitConfig q n m} := by
  by_cases h : q = ∞
  · subst q; exact ⟨2^n, fun _ hm ↦ UnitConfig.cube_le hm⟩
  have h₁ : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono h hq
  simpa only [ENNReal.ofReal_toReal h] using finite_bdd h₁ n

theorem UnitConfig.le_number (h : UnitConfig q n m) (hq : 1 ≤ q) :
    m ≤ equilateralNumber q n :=
  le_csSup (unit_bdd hq n) h

/-- The supremum defining the equilateral number is a maximum. -/
theorem number_attained (hq : 1 ≤ q) (n : ℕ) :
    UnitConfig q n (equilateralNumber q n) := by
  have hn : UnitConfig q n 0 :=
    ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i⟩
  exact Nat.sSup_mem ⟨0,hn⟩ (unit_bdd hq n)

/-- No finiteness assumption is needed on the competing sets. -/
theorem number_spec (hq : 1 ≤ q) (n : ℕ) :
    (∃ s : Set (Space q n), s.Finite ∧ s.ncard = equilateralNumber q n ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y = 1) ∧
    (∀ (s : Set (Space q n)) (D : ℝ), 0 < D →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y = D) →
      s.Finite ∧ s.ncard ≤ equilateralNumber q n) :=
  ⟨(number_attained hq n).toSet, fun s _ hD hs ↦
    set_upper hq (fun _ h ↦ h.le_number hq) s hD hs⟩

end Equilateral
