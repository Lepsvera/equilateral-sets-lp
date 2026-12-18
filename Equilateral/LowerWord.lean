import Equilateral.LowerScales

/-!
# Prefixes, histories and the cube of contact variables

A physical prefix is padded by zero, while a frequency prefix is padded
by a fixed healthy frequency. A history stores only the prefix up to and
including the last failed test. The main contact can therefore depend on
the complete history while ignoring an arbitrary healthy suffix.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Lower.Plan

variable {p : ℝ} {b M J : ℕ} (P : Plan p b M J)

/-- The product of the tag alphabets. -/
abbrev Word := ∀ j, (P.S.A j).S

def fail (j : Fin J) (β : P.Word) := (P.S.A j).fail (β j)

def cut (n : ℕ) (t : P.Word) : P.Word := fun j => if j.val < n then t j else 0

def clip (n : ℕ) (β : P.Word) : P.Word :=
  fun j => if j.val < n then β j else (P.S.A j).good

/-- Keep the prefix ending at the last failure. The explicit natural-number
recursor avoids a separate partial runtime implementation of the recursion. -/
def hist (n : ℕ) (β : P.Word) : P.Word :=
  Nat.rec (motive := fun _ ↦ P.Word) (P.clip 0 β) (fun t prev ↦
    if h : t < J then
      if P.fail ⟨t,h⟩ β = none then prev else P.clip (t+1) β
    else prev) n

theorem hist_step (n : ℕ) (β : P.Word) :
    P.hist (n+1) β = if h : n < J then
      if P.fail ⟨n,h⟩ β = none then P.hist n β else P.clip (n+1) β
    else P.hist n β := rfl

abbrev Index := Stage J b × Stage J b × P.Word × Option (Fin J)
abbrev Cube := P.Index → ℝ

def box : Set P.Cube := Set.Icc (fun _ => -1) (fun _ => 1)

theorem mem_box {x : P.Cube} (hx : x ∈ P.box) (c : P.Index) : x c ∈ Set.Icc (-1) 1 :=
  ⟨hx.1 c, hx.2 c⟩

variable {β γ t : P.Word} {n m : ℕ} {j : Fin J}

@[simp] theorem cut_zero (t : P.Word) : P.cut 0 t = 0 := by
  ext
  simp [cut]

theorem cut_lt (t : P.Word) (h : j.val < n) : P.cut n t j = t j := ite_eq_left h
theorem cut_ge (t : P.Word) (h : n ≤ j.val) : P.cut n t j = 0 := ite_eq_right h.not_gt

theorem clip_lt (β : P.Word) (h : j.val < n) : P.clip n β j = β j := ite_eq_left h
theorem clip_ge (β : P.Word) (h : n ≤ j.val) : P.clip n β j = (P.S.A j).good :=
  ite_eq_right h.not_gt

theorem fail_clip_lt (β : P.Word) (h : j.val < n) : P.fail j (P.clip n β) = P.fail j β :=
  congrArg (P.S.A j).fail (P.clip_lt β h)

theorem fail_clip_ge (β : P.Word) (h : n ≤ j.val) : P.fail j (P.clip n β) = none :=
  (congrArg (P.S.A j).fail (P.clip_ge β h)).trans (P.S.A j).good_ok

@[simp] theorem cut_top (t : P.Word) : P.cut J t = t := funext fun j => P.cut_lt t j.isLt
@[simp] theorem clip_top (β : P.Word) : P.clip J β = β := funext fun j => P.clip_lt β j.isLt

theorem cut_eq_iff : P.cut n β = P.cut n γ ↔ ∀ j : Fin J, j.val < n → β j = γ j := by
  refine ⟨fun h j hj => by rw [← P.cut_lt β hj, h, P.cut_lt γ hj], fun h => ?_⟩
  funext j
  rcases lt_or_ge j.val n with hj|hj
  · rw [P.cut_lt β hj, P.cut_lt γ hj, h j hj]
  · rw [P.cut_ge β hj, P.cut_ge γ hj]

theorem clip_eq_iff : P.clip n β = P.clip n γ ↔ ∀ j : Fin J, j.val < n → β j = γ j := by
  refine ⟨fun h j hj => by rw [← P.clip_lt β hj, h, P.clip_lt γ hj], fun h => ?_⟩
  funext j
  rcases lt_or_ge j.val n with hj|hj
  · rw [P.clip_lt β hj, P.clip_lt γ hj, h j hj]
  · rw [P.clip_ge β hj, P.clip_ge γ hj]

theorem clip_clip (β : P.Word) (h : m ≤ n) : P.clip m (P.clip n β) = P.clip m β :=
  P.clip_eq_iff.mpr fun _ hj => P.clip_lt β (hj.trans_le h)

theorem cut_cut (β : P.Word) (h : m ≤ n) : P.cut m (P.cut n β) = P.cut m β :=
  P.cut_eq_iff.mpr fun _ hj => P.cut_lt β (hj.trans_le h)

theorem cut_clip (β : P.Word) (h : m ≤ n) : P.cut m (P.clip n β) = P.cut m β :=
  P.cut_eq_iff.mpr fun _ hj => P.clip_lt β (hj.trans_le h)

theorem hist_succ (j : Fin J) (β : P.Word) :
    P.hist (j.val+1) β = if P.fail j β = none then P.hist j.val β else P.clip (j.val+1) β := by
  rw [P.hist_step, dite_eq_left j.isLt]

theorem hist_eq (h : P.cut n β = P.cut n γ) : P.hist n β = P.hist n γ := by
  induction n with
  | zero => exact P.clip_eq_iff.mpr (P.cut_eq_iff.mp h)
  | succ n ih =>
    have hn := ih (P.cut_eq_iff.mpr fun j hj => P.cut_eq_iff.mp h j (by omega))
    have hc := P.clip_eq_iff.mpr (P.cut_eq_iff.mp h)
    by_cases hl : n < J
    · let j : Fin J := ⟨n,hl⟩
      have hj : P.fail j β = P.fail j γ :=
        congrArg (P.S.A j).fail (P.cut_eq_iff.mp h j (Nat.lt_succ_self _))
      rw [P.hist_succ j, P.hist_succ j, hj, hn, hc]
    · simp only [P.hist_step, dite_eq_right hl, hn]

theorem hist_clip (β : P.Word) (h : m ≤ n) : P.hist m (P.clip n β) = P.hist m β :=
  P.hist_eq (P.cut_clip β h)

theorem hist_cut (β : P.Word) (h : m ≤ n) : P.hist m (P.cut n β) = P.hist m β :=
  P.hist_eq (P.cut_cut β h)

theorem hist_ge (β : P.Word) (h : n ≤ j.val) :
    P.hist n β j = (P.S.A j).good := by
  induction n with
  | zero => exact P.clip_ge β h
  | succ n ih =>
    rw [P.hist_succ ⟨n,by omega⟩]
    split
    · exact ih (by omega)
    · exact P.clip_ge β h

@[simp] theorem clip_hist (n : ℕ) (β : P.Word) : P.clip n (P.hist n β) = P.hist n β := by
  funext j
  rcases lt_or_ge j.val n with hj|hj
  · exact P.clip_lt _ hj
  · exact (P.clip_ge _ hj).trans (P.hist_ge _ hj).symm

theorem hist_truncate (β : P.Word) (h : m ≤ n) (hn : n ≤ J) :
    P.hist m (P.hist n β) = P.hist m β := by
  induction n generalizing m with
  | zero => exact P.hist_clip β h
  | succ n ih =>
    let j : Fin J := ⟨n,by omega⟩
    rw [P.hist_succ j]
    split
    · rename_i hgood
      rcases eq_or_lt_of_le h with rfl|hlt
      · rw [P.hist_succ j, P.hist_succ j, show P.fail j (P.hist n β) = none by
          exact (congrArg (P.S.A j).fail (P.hist_ge β (j:=j) (n:=n) le_rfl)).trans (P.S.A j).good_ok,
          ite_eq_left rfl, ite_eq_left hgood]
        exact ih le_rfl (by omega)
      · exact ih (by omega) (by omega)
    · exact P.hist_clip _ h

end Equilateral.Lower.Plan
