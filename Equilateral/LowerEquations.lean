import Equilateral.LowerCore
import Equilateral.Miranda

/-!
# Solving the coupled subquadratic equations

For each ordered pair of distinct scales we impose one equation at
the history before their last differing digit. After that digit, each
new failed test contributes an equation for the increment. Passing
tests make no change. At a common zero, telescoping therefore gives
orthogonality at every word, including words with many failures.
-/

noncomputable section
open scoped Classical
namespace Equilateral.Lower.Plan.Solve
open Stage

variable {p : ℝ} {b M J : ℕ} [NeZero J] (P : Plan p b M J) (T : P.Core)
  {mask : Masks P.U P.u P.L} (R : P.Lookup T.energy mask)

def pair (x : P.Cube) (β : P.Word) (i k : Stage J b) : ℝ :=
  T.pair x β i k + R.pair x β i k

theorem pair_continuous (β : P.Word) (i k : Stage J b) :
    Continuous fun x => pair P T R x β i k :=
  (T.continuous _ _ _).add (R.continuous _ _ _)

/-- Equations are indexed by the whole cube. Coordinates for unused
histories or passing tests carry the identically zero equation. -/
def system (x : P.Cube) : P.Cube := fun (i,k,β,j) =>
  if P.n k < P.n i then
    match j with
    | none =>
      if P.hist (level i k).val β = β then pair P T R x (P.clip (level i k).val β) i k
      else 0
    | some v =>
      if level i k ≤ v ∧ P.fail v β ≠ none ∧ P.clip (v.val+1) β = β then
        pair P T R x (P.clip (v.val+1) β) i k - pair P T R x (P.clip v.val β) i k
      else 0
  else 0

theorem system_continuous : Continuous (system P T R) := by
  apply continuous_pi
  rintro ⟨i,k,β,_|v⟩
  · by_cases hik : P.n k < P.n i
    · by_cases h : P.hist (level i k).val β = β
      · simpa only [system, ite_eq_left hik, ite_eq_left h] using
          pair_continuous P T R (P.clip (level i k).val β) i k
      · simp [system, hik, h, continuous_const]
    · simp [system, hik, continuous_const]
  · by_cases hik : P.n k < P.n i
    · by_cases h : level i k ≤ v ∧ P.fail v β ≠ none ∧ P.clip (v.val+1) β = β
      · simp only [system, ite_eq_left hik, ite_eq_left h]
        exact (pair_continuous P T R (P.clip (v.val+1) β) i k).sub
            (pair_continuous P T R (P.clip v.val β) i k)
      · simp only [system, ite_eq_left hik, ite_eq_right h]
        exact continuous_const
    · simp [system, hik, continuous_const]

omit [NeZero J] in
theorem change_le (v : Fin J) :
    64 * P.ε ^ 2 * frac b v ^ 9 ≤ P.ε * frac b v ^ 6 := by
  have he : 64 * P.ε ^ 2 ≤ P.ε := by nlinarith [P.εpos, P.εle]
  have hf := pow_le_pow_of_le_one (frac_pos b v).le (frac_le b v) (show 6 ≤ 9 by decide)
  exact mul_le_mul he hf (pow_nonneg (frac_pos b v).le _) P.εpos.le

private theorem signed_bound {s t a : ℝ} (hs : |s| = 1) (h : |t| ≤ a) : -a ≤ s*t := by
  apply (abs_le.mp _).1
  rw [abs_mul, hs, one_mul]
  exact h

theorem face (x : P.Cube) (hx : x ∈ P.box) (u : P.Index) (s : ℝ) (hs : |s| = 1)
    (he : x u = s) : 0 ≤ s * system P T R x u := by
  rcases u with ⟨i,k,β,j⟩
  by_cases hik : P.n k < P.n i
  · cases j with
    | none =>
      by_cases h : P.hist (level i k).val β = β
      · simp only [system, ite_eq_left hik, ite_eq_left h, pair, mul_add]
        have ht := T.faces x hx β i k hik s hs (by rw [h]; exact he)
        have hr := R.small x hx β i k hik
        have hp := div_pos (P.Hpos i) (P.Hpos k)
        have hr' : -(100 * P.ε) ≤
            s * R.pair x (P.clip (level i k).val β) i k * (P.H i / P.H k) := by
          rw [mul_assoc]
          apply signed_bound hs
          rw [abs_mul, abs_of_pos hp]
          exact hr
        apply nonneg_of_mul_nonneg_left _ hp
        rw [add_mul]
        linarith only [ht, hr', P.εpos]
      · simp only [system, ite_eq_left hik, ite_eq_right h, mul_zero, le_refl]
    | some v =>
      by_cases h : level i k ≤ v ∧ P.fail v β ≠ none ∧ P.clip (v.val+1) β = β
      · simp only [system, ite_eq_left hik, ite_eq_left h, pair]
        have ht := signed_bound hs ((T.change x hx β i k v).trans (change_le P v))
        have hr := R.faces x hx β i k v hik h.1 h.2.1 s hs (by rw [h.2.2]; exact he)
        linarith only [ht, hr]
      · simp only [system, ite_eq_left hik, ite_eq_right h, mul_zero, le_refl]
  · simp [system, hik]

theorem solve : ∃ x ∈ P.box, system P T R x = 0 := by
  apply miranda zero_lt_one _ (system_continuous P T R).continuousOn
  · intro x hx u hu
    simpa using face P T R x hx u (-1) (by norm_num) hu
  · intro x hx u hu
    simpa using face P T R x hx u 1 (by norm_num) hu

variable {x : P.Cube} {i k : Stage J b}

theorem history (hx : x ∈ P.box) (β : P.Word) (i k : Stage J b) (n : ℕ) (hn : n ≤ J) :
    pair P T R x (P.clip n β) i k = pair P T R x (P.hist n β) i k := by
  unfold pair
  rw [T.history x hx β i k n hn]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    let v : Fin J := ⟨n, by omega⟩
    rw [P.hist_succ v]
    split
    · next h => exact (R.good x hx β i k v h).trans (ih (by omega))
    · rfl

theorem base_zero (hx : x ∈ P.box) (hz : system P T R x = 0) (hik : P.n k < P.n i)
    (β : P.Word) : pair P T R x (P.clip (level i k).val β) i k = 0 := by
  let n := (level i k).val
  have hn : n ≤ J := (level i k).isLt.le
  have h := congrFun hz (i,k,P.hist n β,none)
  have hh := P.hist_truncate β (m := n) le_rfl hn
  change pair P T R x (P.clip n β) i k = 0
  rw [history P T R hx β i k n hn]
  simp only [system, ite_eq_left hik, n, ite_eq_left hh, clip_hist, Pi.zero_apply] at h
  exact h

theorem step_eq (hx : x ∈ P.box) (hz : system P T R x = 0) (hik : P.n k < P.n i)
    (β : P.Word) (v : Fin J) (hv : level i k ≤ v) :
    pair P T R x (P.clip (v.val+1) β) i k = pair P T R x (P.clip v.val β) i k := by
  by_cases h : P.fail v β = none
  · exact congrArg₂ (· + ·) (T.good x hx β i k v h) (R.good x hx β i k v h)
  have he := congrFun hz (i,k,P.clip (v.val+1) β,some v)
  have hf : level i k ≤ v ∧ P.fail v (P.clip (v.val+1) β) ≠ none ∧
      P.clip (v.val+1) (P.clip (v.val+1) β) = P.clip (v.val+1) β := by
    rw [P.fail_clip_lt β (Nat.lt_succ_self v.val)]
    exact ⟨hv,h,P.clip_clip β le_rfl⟩
  simp only [system, ite_eq_left hik, ite_eq_left hf] at he
  simp only [P.clip_clip β le_rfl,
    P.clip_clip β (Nat.le_succ v.val), Pi.zero_apply] at he
  exact sub_eq_zero.mp he

theorem pair_zero (hx : x ∈ P.box) (hz : system P T R x = 0) (hik : P.n k < P.n i)
    (β : P.Word) : pair P T R x β i k = 0 := by
  have h (n : ℕ) (h₁ : (level i k).val ≤ n) (h₂ : n ≤ J) :
      pair P T R x (P.clip n β) i k = 0 := by
    induction n, h₁ using Nat.le_induction with
    | base => exact base_zero P T R hx hz hik β
    | succ n hn ih =>
      exact (step_eq P T R hx hz hik β ⟨n,by omega⟩ hn).trans (ih (by omega))
  simpa only [clip_top] using h J (level i k).isLt.le le_rfl

end Equilateral.Lower.Plan.Solve
