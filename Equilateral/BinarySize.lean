import Equilateral.WalshBasic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Counting binary words

The bit length of a finite binary vector space is its dimension over the
two-element field. This keeps size estimates integral up to interpolation.
-/
noncomputable section
open Fintype
namespace Equilateral

local notation "𝔽" => ZMod 2

abbrev bits (X : Type) [AddCommGroup X] [Module 𝔽 X] := Module.finrank 𝔽 X

theorem card_bits (X : Type) [AddCommGroup X] [Module 𝔽 X] [Fintype X] :
    card X = 2 ^ bits X := by
  rw [Module.card_eq_pow_finrank (K := 𝔽), ZMod.card]

theorem bits_from_card {X : Type} [AddCommGroup X] [Module 𝔽 X] [Fintype X]
    {d : ℕ} (h : card X = 2 ^ d) : bits X = d := by
  rw [card_bits X] at h
  exact Nat.pow_right_injective (by decide : 1 < 2) h

theorem bits_label (X : Type) [AddCommGroup X] [Module 𝔽 X] [Fintype X] :
    bits (Label X) = bits X :=
  bits_from_card ((card_label _).trans (card_bits _))

theorem bits_prod (X Y : Type) [AddCommGroup X] [Module 𝔽 X] [Fintype X]
    [AddCommGroup Y] [Module 𝔽 Y] [Fintype Y] :
    bits (X × Y) = bits X + bits Y := Module.finrank_prod

theorem binary_field (d : ℕ) (hd : 0 < d) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra 𝔽 K) (_ : Fintype K), bits K = d := by
  let K := GaloisField 2 d
  let : Fintype K := Fintype.ofFinite _
  exact ⟨K, inferInstance, inferInstance, inferInstance, GaloisField.finrank 2 hd.ne'⟩

theorem bits_le_card (X : Type) [AddCommGroup X] [Module 𝔽 X] [Fintype X] :
    bits X ≤ card X := by
  rw [card_bits]
  exact (Nat.lt_two_pow_self).le

/-- A uniform bound for the polynomial overhead of auxiliary tests. -/
theorem cube_le_two_pow (n : ℕ) : (n+1)^3 ≤ 8 * 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases h : 3 ≤ n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_succ 2]
      have h' : (3+k+1+1)^3 ≤ 2 * (3+k+1)^3 := by
        nlinarith only [show 0 ≤ k by omega, Nat.zero_le (k^2), Nat.zero_le (k^3)]
      linarith
    · interval_cases n <;> decide

theorem bits_sq_le (X : Type) [AddCommGroup X] [Module 𝔽 X] [Fintype X] :
    bits X ^ 2 ≤ 8 * card X := by
  rw [card_bits]
  refine le_trans ?_ (cube_le_two_pow _)
  exact (Nat.pow_le_pow_left (Nat.le_succ _) 2).trans (Nat.pow_le_pow_right (by omega) (by decide))

end Equilateral
