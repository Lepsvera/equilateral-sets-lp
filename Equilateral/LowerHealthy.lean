import Equilateral.LowerMain
import Equilateral.LowerTail

/-!
# Healthy runs

At a healthy test the new band only depends on the old prefix. In
particular, after one healthy test the reference is exactly the current
row, so all later healthy resets vanish. The first reset kills both
moments, which is what permits a comparison with every older scale.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Lower.Plan

open Stage
variable {p : ℝ} {b M J : ℕ} (P : Plan p b M J)

theorem hist_run (β : P.Word) {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ J)
    (hg : ∀ j : Fin J, m ≤ j.val → j.val < n → P.fail j β = none) :
    P.hist n β = P.hist m β := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    let j : Fin J := ⟨n,by omega⟩
    rw [P.hist_succ j, ite_eq_left (hg j h (Nat.lt_succ_self n))]
    exact ih (by omega) fun k hk hk' => hg k hk (by omega)

theorem reference_pref (j : Fin J) (f : P.Word → ℝ) {β γ : P.Word}
    (h : P.cut j.val β = P.cut j.val γ) : P.reference j f β = P.reference j f γ := by
  have hc : P.clip (j.val-1) β = P.clip (j.val-1) γ :=
    P.clip_eq_iff.mpr fun k hk => P.cut_eq_iff.mp h k (by omega)
  simp only [reference,hc]

variable [NeZero J]

namespace Main

variable {P} (T : P.Main)

def row (x : P.Cube) (β : P.Word) (i : Stage J b) (n : ℕ) :=
  P.raw n (T.f i x) β

def before (x : P.Cube) (β : P.Word) (i : Stage J b) (j : Fin J) :=
  T.row x β i j.val + P.contract j
    (T.row x β i j.val - P.reference j (T.f i x) β)

variable (x : P.Cube) (β : P.Word) (i : Stage J b)

@[simp] theorem row_zero : T.row x β i 0 = D (P.a i) := by
  rw [row, P.raw_zero, (T.ok i).head]

theorem row_clip {n m : ℕ} (h : n ≤ m) :
    T.row x (P.clip m β) i n = T.row x β i n := P.raw_clip _ _ h

theorem before_pref {γ : P.Word} {j : Fin J} (h : P.cut j.val β = P.cut j.val γ) :
    T.before x β i j = T.before x γ i j := by
  unfold before row
  rw [P.raw_pref _ h, P.reference_pref _ _ h]

theorem row_good {j : Fin J} (hg : P.fail j β = none) :
    T.row x β i (j.val+1) = T.before x β i j + P.group i j x β :=
  (T.ok i).good x β j j.isLt hg

theorem row_good_eq {j : Fin J} {γ : P.Word} (hg : P.fail j β = none)
    (hg' : P.fail j γ = none) (h : P.cut j.val β = P.cut j.val γ) :
    T.row x β i (j.val+1) = T.row x γ i (j.val+1) := by
  rw [T.row_good x β i hg, T.row_good x γ i hg', T.before_pref x β i h,
    P.group_hist i j x (P.hist_eq h)]

theorem row_neutral (hx : x ∈ P.box) (j : Fin J) (hg : P.fail j β = none) :
    Neutral p (T.row x β i (j.val+1)) := by
  suffices h : ∀ n : ℕ, ∀ hn : n < J, ∀ γ : P.Word, P.fail ⟨n,hn⟩ γ = none →
      Neutral p (T.row x γ i (n+1)) from h j.val j.isLt β hg
  intro n
  induction n with
  | zero =>
    intro hn γ hg'
    let l : Fin J := ⟨0,hn⟩
    rw [T.row_good x γ i hg']
    refine Neutral.add ?_ (P.group_neutral i l x hx γ)
    refine reset_neutral (P.B.reset_pos l) (P.B.reset_exact l) _ ?_
    rw [reference, ite_eq_left rfl]
    exact Neutral.zero _
  | succ n ih =>
    intro hn γ hg'
    let l : Fin J := ⟨n+1,hn⟩
    rw [T.row_good x γ i hg']
    refine Neutral.add ?_ (P.group_neutral i l x hx γ)
    refine reset_neutral (P.B.reset_pos l) (P.B.reset_exact l) _ ?_
    rw [reference, ite_eq_right (show l.val ≠ 0 from Nat.succ_ne_zero n)]
    exact ih (by omega) _ (P.fail_clip_ge _ le_rfl)

theorem reference_neutral (hx : x ∈ P.box) (j : Fin J) :
    Neutral p (P.reference j (T.f i x) β) := by
  by_cases h : j.val = 0
  · rw [reference, ite_eq_left h]; exact Neutral.zero _
  · let u : Fin J := ⟨j.val-1,by omega⟩
    rw [reference, ite_eq_right h]
    have hn : j.val = u.val+1 := by dsimp [u]; omega
    have hr := T.row_neutral x (P.clip (j.val-1) β) i hx u (P.fail_clip_ge _ le_rfl)
    rw [← hn] at hr
    exact hr

theorem before_neutral (hx : x ∈ P.box) (j : Fin J) :
    Neutral p (T.before x β i j) :=
  reset_neutral (P.B.reset_pos j) (P.B.reset_exact j) _ (T.reference_neutral x β i hx j)

theorem before_eq {j l : Fin J} (h : j < l)
    (hg : ∀ k : Fin J, j ≤ k → P.fail k β = none) :
    T.before x β i l = T.row x β i l.val := by
  let u : Fin J := ⟨l.val-1,by omega⟩
  have hn : l.val = u.val+1 := by dsimp [u]; omega
  have hrow : T.row x β i l.val = P.reference l (T.f i x) β := by
    rw [reference, ite_eq_right (show l.val ≠ 0 by omega)]
    have hr := T.row_good_eq x β i (j := u) (γ := P.clip (l.val-1) β)
      (hg u (by omega)) (P.fail_clip_ge _ le_rfl) (P.cut_clip β le_rfl).symm
    rw [← hn] at hr
    exact hr
  rw [before, hrow, sub_self, map_zero, add_zero]

/-- Formula after the first healthy band in a healthy suffix. -/
theorem row_run (j : Fin J) (hg : ∀ k : Fin J, j ≤ k → P.fail k β = none) :
    T.row x β i J = T.before x β i j + ∑ k ∈ tail J j.val, P.group i k x β := by
  have h := telescope (J := J) (T.row x β i) (Nat.succ_le_of_lt j.isLt)
  have he : (∑ k ∈ tail J (j.val+1), P.group i k x β) =
      T.row x β i J - T.row x β i (j.val+1) := by
    refine Eq.trans ?_ h
    refine sum_congr rfl fun l hl => ?_
    have hj : j < l := mem_tail.mp hl
    rw [T.row_good x β i (hg l hj.le), T.before_eq x β i hj hg, add_sub_cancel_left]
  rw [tail_cons j, sum_insert (by simp), he, T.row_good x β i (hg j le_rfl)]
  abel

theorem row_run_equal (v : Fin J) (γ : P.Word)
    (h : ∀ k : Fin J, v ≤ k → P.fail k β = none)
    (h' : ∀ k : Fin J, v ≤ k → P.fail k γ = none)
    (he : P.cut v.val β = P.cut v.val γ) :
    T.row x β i J = T.row x γ i J := by
  refine (T.row_run x β i v h).trans (Eq.trans ?_ (T.row_run x γ i v h').symm)
  refine congrArg₂ (· + ·) (T.before_pref x β i he) ?_
  refine sum_congr rfl fun k hk => P.group_hist i k x ?_
  have hvk := mem_tail.mp hk
  have h₁ := P.hist_run β hvk k.isLt.le (fun u hu _ => h u hu)
  have h₂ := P.hist_run γ hvk k.isLt.le (fun u hu _ => h' u hu)
  exact h₁.trans ((P.hist_eq he).trans h₂.symm)

theorem row_change_good (v : Fin J) (hg : P.fail v β = none) :
    T.row x (P.clip (v.val+1) β) i J = T.row x (P.clip v.val β) i J := by
  refine T.row_run_equal x (P.clip (v.val+1) β) i v (P.clip v.val β) ?_ ?_ ?_
  · intro k hk
    rcases eq_or_lt_of_le hk with rfl|hk
    · exact (P.fail_clip_lt β (Nat.lt_succ_self _)).trans hg
    · exact P.fail_clip_ge _ hk
  · exact fun _ hk => P.fail_clip_ge _ hk
  · exact (P.cut_clip β (Nat.le_succ _)).trans (P.cut_clip β le_rfl).symm

theorem row_history (n : ℕ) (hn : n ≤ J) :
    T.row x (P.clip n β) i J = T.row x (P.hist n β) i J := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let j : Fin J := ⟨n,by omega⟩
    rw [P.hist_succ j]
    split
    · rename_i hg
      exact (T.row_change_good x β i j hg).trans (ih (by omega))
    · rfl

end Main
end Equilateral.Lower.Plan
