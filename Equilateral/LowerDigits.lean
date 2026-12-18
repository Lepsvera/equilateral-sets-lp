import Equilateral.LowerBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit weights for digit positions

A digit at position `j` needs an extra `H * N * A^j` bits over the cost of
all earlier positions. The choice `H * N * (2 * (A²)^j - A^j)` leaves this
margin, while its total cost through `J` positions is still O((A²)^J).
-/
noncomputable section
open Finset

namespace Equilateral.Lower.Rates

theorem sum_before {J : ℕ} (j : Fin J) (f : ℕ → ℕ) :
    (∑ l ∈ univ.filter (· < j), f l.val) = ∑ l ∈ range j.val, f l := by
  refine sum_bij (fun l _ ↦ l.val) (fun l h ↦ mem_range.mpr (mem_filter.mp h).2)
    (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun _ _ ↦ rfl)
  intro k hk
  have hk' := mem_range.mp hk
  exact ⟨⟨k, hk'.trans j.isLt⟩, mem_filter.mpr ⟨mem_univ _, hk'⟩, rfl⟩

theorem sum_through {J : ℕ} (j : Fin J) (f : ℕ → ℕ) :
    (∑ l ∈ univ.filter (· ≤ j), f l.val) = ∑ l ∈ range (j.val+1), f l := by
  refine sum_bij (fun l _ ↦ l.val)
    (fun l h ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2))
    (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun _ _ ↦ rfl)
  intro k hk
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  exact ⟨⟨k, lt_of_le_of_lt hk' j.isLt⟩, mem_filter.mpr ⟨mem_univ _, hk'⟩, rfl⟩

theorem prefix_bound {L A : ℕ} (hA : 2 * (L+1) + 1 ≤ A) (N n : ℕ) :
    2 * (L+1) * (∑ l ∈ range n, N * A^l) ≤ N * A^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    calc
      _ ≤ (2 * (L+1) + 1) * (N * A^n) := by rw [add_mul, one_mul, add_comm]; gcongr
      _ ≤ A * (N * A^n) := Nat.mul_le_mul_right _ hA
      _ = N * A^(n+1) := by ring

theorem tags {L A B : ℕ} (hA : 2 * (L+1) + 1 ≤ A) (hB : B = A^2) (N J : ℕ) :
    (∑ j : Fin J, (L * (N * A^j.val) + N * A^j.val))^2 ≤ N^2 * B^J := by
  have h := prefix_bound hA N J
  rw [← Fin.sum_univ_eq_sum_range] at h
  rw [sum_add_distrib, ← mul_sum, hB, pow_right_comm, ← mul_pow]
  apply Nat.pow_le_pow_left
  rw [mul_assoc 2, add_mul, one_mul] at h
  omega

theorem previous {L A : ℕ} (hA : 2 * (L+1) + 1 ≤ A) (N : ℕ) {J : ℕ} (j : Fin J) :
    (∏ l ∈ univ.filter (· < j), (2 ^ (L * (N * A^l.val)) * 2 ^ (N * A^l.val)) ^ 2)
      ≤ (2:ℕ) ^ (N * A^j.val) := by
  simp only [← pow_add, ← pow_mul, prod_pow_eq_pow_sum]
  rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_before j (fun l ↦ N * A^l)]
  apply Nat.pow_le_pow_right (by decide)
  convert prefix_bound hA N j.val using 1
  ring

def weight (A B T j : ℕ) := T * (2 * B^j - A^j)

private theorem weight_gap {A B : ℕ} (hA : 2 ≤ A) (hB : B = A^2) (T j : ℕ) :
    weight A B T j + T * A^j = 2 * T * B^j := by
  have h : A ≤ B := by rw [hB]; nlinarith
  have hh := Nat.pow_le_pow_left h j
  unfold weight
  rw [← mul_add, Nat.sub_add_cancel (show A^j ≤ 2 * B^j by omega)]
  ring

private theorem carry_all {A B : ℕ} (hA : 2 ≤ A) (hB : B = A^2) (T n : ℕ) :
    T * A^n + (∑ l ∈ range n, (B-1) * weight A B T l) ≤ weight A B T n := by
  have hb : 2 * A ≤ B := by rw [hB]; nlinarith
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    have hstep : B * weight A B T n + T * A^(n+1) ≤ weight A B T (n+1) := by
      have h := congrArg (B * ·) (weight_gap hA hB T n)
      have h' := weight_gap hA hB T (n+1)
      have h'' := Nat.mul_le_mul_right (T * A^n) hb
      rw [pow_succ A, pow_succ B] at h'
      rw [pow_succ A]
      linarith only [h, h', h'']
    rw [sum_range_succ, Nat.sub_mul, one_mul]
    have hw : weight A B T n ≤ B * weight A B T n :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega

theorem carry {A B : ℕ} (hA : 2 ≤ A) (hB : B = A^2) (H N : ℕ) {J : ℕ} (j : Fin J) :
    H * (N * A^j.val) + (∑ l ∈ univ.filter (· < j), (B-1) * weight A B (H*N) l.val)
      ≤ weight A B (H*N) j.val := by
  rw [sum_before j (fun l ↦ (B-1) * weight A B (H*N) l), ← mul_assoc]
  exact carry_all hA hB _ _

theorem slots {A B : ℕ} (hA : 2 ≤ A) (hB : B = A^2) (T J : ℕ) :
    (∑ l : Fin J, (B-1) * weight A B T l.val) ≤ 2 * T * B^J := by
  have h := carry_all hA hB T J
  rw [← Fin.sum_univ_eq_sum_range] at h
  have h' := weight_gap hA hB T J
  omega

theorem growth {A : ℕ} (hA : 2 ≤ A) (j : ℕ) : j + 1 ≤ A ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    nlinarith

end Equilateral.Lower.Rates
