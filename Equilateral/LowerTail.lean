import Equilateral.LowerWord
import Equilateral.LowerWeight

/-!
# Summing the budgets of all later bands

A band indexed by `v` is allowed a reciprocal field size of at most
`ε² ξᵥ¹⁰`. One factor of `ξᵥ` suffices to sum over all bands. The other
nine give the modulus of continuity in the discrete tag frequency.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Lower.Plan

open Stage
variable {p : ℝ} {b M J : ℕ} (P : Plan p b M J)

/-- All bands numbered at least `n`. -/
def tail (J n : ℕ) : Finset (Fin J) := univ.filter (fun j => n ≤ j.val)

@[simp] theorem mem_tail {n : ℕ} {j : Fin J} : j ∈ tail J n ↔ n ≤ j.val := by simp [tail]
@[simp] theorem tail_end (J : ℕ) : tail J J = ∅ := by ext; simp

theorem tail_cons (j : Fin J) : tail J j.val = insert j (tail J (j.val+1)) := by
  ext k
  rw [mem_tail, mem_insert, mem_tail, Fin.ext_iff]
  omega

theorem telescope (f : ℕ → Atom) {n : ℕ} (hn : n ≤ J) :
    ∑ j ∈ tail J n, (f (j.val+1) - f j.val) = f J - f n := by
  induction hn using Nat.decreasingInduction with
  | self => simp
  | of_succ n hn ih =>
    let j : Fin J := ⟨n,hn⟩
    rw [tail_cons j, sum_insert (by simp)]
    change (f (n+1)-f n) + (∑ l ∈ tail J (n+1), (f (l.val+1)-f l.val)) = _
    rw [ih]
    abel

theorem tol_le (j : Fin J) : P.tol j ≤ P.ε^2 * frac b j ^ 10 := by
  rw [tol,r]
  push_cast
  exact P.B.tolerance j

theorem tol_tail (n : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ j : Fin J, n ≤ j.val → frac b j ≤ q) :
    ∑ j ∈ tail J n, P.tol j ≤ P.ε^2 * q ^ 9 := by
  calc
    _ ≤ ∑ j ∈ tail J n, P.ε^2 * q^9 * frac b j := by
      refine sum_le_sum fun j hj => (P.tol_le j).trans ?_
      rw [pow_succ (frac b j) 9, ← mul_assoc]
      have hf := frac_pos b j
      gcongr
      exact h j (mem_tail.mp hj)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_of_le_one_right (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => (frac_pos b j).le)).trans
        (sum_frac P.B.hb)

theorem tol_total (n : ℕ) : ∑ j ∈ tail J n, P.tol j ≤ P.ε^2 := by
  simpa using P.tol_tail n zero_le_one (fun j _ => frac_le b j)

theorem tol_later (v : Fin J) : ∑ j ∈ tail J v.val, P.tol j ≤ P.ε^2 * frac b v ^ 9 :=
  P.tol_tail _ (frac_pos b v).le fun _ h => frac_anti b (show v ≤ _ from h)

theorem weighted_telescope (f : ℕ → Atom) {n : ℕ} (hn : n ≤ J) {a H : ℝ}
    (hH : 0 < H) {w : ℝ} (h : ∑ j ∈ tail J n, P.tol j ≤ w)
    (hf : ∀ j : Fin J, Weight p a (f (j.val+1) - f j.val) (2*P.tol j*H)) :
    Weight p a (f J - f n) (2*w*H) := by
  rw [← telescope f hn]
  refine (Weight.sum (s := tail J n) (fun j _ => hf j)).mono ?_
  rw [← sum_mul, ← mul_sum]
  gcongr

end Equilateral.Lower.Plan
