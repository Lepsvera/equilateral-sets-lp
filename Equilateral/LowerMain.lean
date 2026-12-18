import Equilateral.LowerReset
import Equilateral.LowerContacts

/-!
# Building the physical main tables

A fixed assignment of slots at each band works for all points of the
parameter cube. We extend tables one band at a time, preserving every
previous prefix as a literal restriction of the new one.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Lower.Plan

open Stage
variable {p : ℝ} {b M J : ℕ} [NeZero J] (P : Plan p b M J)
    (i : Stage J b) (j : Fin J)

abbrev Entry := P.ResetIndex j ⊕ P.ContactIndex i j

def kind : P.Entry i j → Bool
  | .inl d => d.2.2
  | .inr _ => false

/-- A single injection is chosen for all points of the parameter cube. -/
def location : P.Entry i j ↪ Place (P.r j) :=
  let g : P.Entry i j ↪ Fin (P.r j ^ 3) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_sum, Fintype.card_fin, add_comm]
      exact (Nat.add_le_add_left (P.card_resetIndex j) _).trans (P.index_room i j)))
  ⟨fun d => (P.kind i j d, g d), fun _ _ h => g.injective (congrArg Prod.snd h)⟩

def entries (f : P.Cube → P.Word → ℝ) (x : P.Cube) :
    P.Entry i j → P.Pref j.val → ℝ × ℝ :=
  Sum.elim (P.resetData j (f x)) (P.contactData i j x)

def next (f : P.Cube → P.Word → ℝ) (x : P.Cube) :=
  P.advance j (P.location i j) (f x) (P.entries i j f x)

theorem next_raw (f : P.Cube → P.Word → ℝ) (x : P.Cube) (β : P.Word) :
    P.raw (j.val+1) (P.next i j f x) β = P.raw j.val (f x) β +
      (P.resetRow j (fun d => P.location i j (.inl d)) (f x) β +
        P.contactRow i j (fun d => P.location i j (.inr d)) x β) := by
  rw [next, P.raw_advance, Fintype.sum_sum_type]
  rfl

theorem next_raw_good (f : P.Cube → P.Word → ℝ) (x : P.Cube) (β : P.Word)
    (hg : P.fail j β = none) :
    P.raw (j.val+1) (P.next i j f x) β = P.raw j.val (f x) β +
      P.contract j (P.raw j.val (f x) β - P.reference j (f x) β) + P.group i j x β := by
  rw [P.next_raw, P.resetRow_good j β hg _ (fun _ => rfl),
    P.contactRow_good i j β hg _ (fun _ => rfl), add_assoc]

theorem next_bound (f : P.Cube → P.Word → ℝ) (x : P.Cube) (hx : x ∈ P.box) (β : P.Word)
    (hf : ∀ z : P.Pref j.val, P.Radius i j.val (f x z.val)) :
    Weight p (P.a i) (P.raw (j.val+1) (P.next i j f x) β - P.raw j.val (f x) β)
      (2 * P.tol j * P.H i) := by
  rw [P.next_raw, add_sub_cancel_left, mul_assoc, two_mul]
  exact (P.resetRow_bound j _ (f x) β i (fun z => (hf z).1)).add
    (P.contactRow_bound i j _ x hx β)

theorem next_radius (f : P.Cube → P.Word → ℝ) (x : P.Cube) (hx : x ∈ P.box)
    (hf : ∀ z : P.Pref j.val, P.Radius i j.val (f x z.val)) (z : P.Pref (j.val+1)) :
    P.Radius i (j.val+1) (P.next i j f x z.val) := by
  refine P.advance_prop j _ _ _ z (P.radius_zero _ _)
    (fun t => P.radius_succ (hf t)) ?_
  rintro (d|d) t
  · exact P.resetData_radius j i (f x) hf d t
  · exact P.contactData_radius i j x hx d t

theorem next_continuous (f : P.Cube → P.Word → ℝ) (hf : ∀ t, Continuous fun x => f x t)
    (t : P.Word) : Continuous fun x => P.next i j f x t := by
  refine P.advance_continuous j _ f (P.entries i j f) hf ?_ t
  rintro (d|d) z
  · exact P.resetData_continuous j f hf d z
  · exact P.contactData_continuous i j d z

theorem next_pref (f : P.Cube → P.Word → ℝ) (x : P.Cube) {n : ℕ} (h : n ≤ j.val)
    (z : P.Pref n) : P.next i j f x z.val = f x z.val :=
  P.advance_pref j _ _ _ h z

theorem next_old (f : P.Cube → P.Word → ℝ) (x : P.Cube) {n : ℕ} (h : n ≤ j.val)
    (β : P.Word) : P.raw n (P.next i j f x) β = P.raw n (f x) β :=
  P.raw_advance_pref j _ _ _ h β

theorem next_ref (f : P.Cube → P.Word → ℝ) (x : P.Cube) {l : Fin J} (h : l ≤ j)
    (β : P.Word) : P.reference l (P.next i j f x) β = P.reference l (f x) β := by
  simp only [reference, P.next_old i j f x (show l.val ≤ j.val from h)]

/-- The inductive guarantees for one table at every prefix through length `n`. -/
structure Built (n : ℕ) (f : P.Cube → P.Word → ℝ) : Prop where
  continuous : ∀ t, Continuous fun x => f x t
  head : ∀ x, f x 0 = P.a i
  radius : ∀ x ∈ P.box, ∀ m ≤ n, ∀ z : P.Pref m, P.Radius i m (f x z.val)
  bound : ∀ x ∈ P.box, ∀ β, ∀ j : Fin J, j.val < n →
    Weight p (P.a i) (P.raw (j.val+1) (f x) β - P.raw j.val (f x) β)
      (2 * P.tol j * P.H i)
  good : ∀ x β, ∀ j : Fin J, j.val < n → P.fail j β = none →
    P.raw (j.val+1) (f x) β = P.raw j.val (f x) β +
      P.contract j (P.raw j.val (f x) β - P.reference j (f x) β) + P.group i j x β

theorem built_zero : P.Built i 0 (fun _ _ => P.a i) := by
  refine ⟨fun _ => continuous_const, fun _ => rfl, ?_, ?_, ?_⟩
  · intro _ _ m hm _
    rw [Nat.eq_zero_of_le_zero hm]
    exact P.radius_head i
  · intro _ _ _ _ h
    omega
  · intro _ _ _ h
    omega

theorem built_next {f : P.Cube → P.Word → ℝ} (hf : P.Built i j.val f) :
    P.Built i (j.val+1) (P.next i j f) := by
  refine ⟨P.next_continuous i j f hf.continuous, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (P.next_pref i j f x (n := 0) (Nat.zero_le _) ⟨0,by simp⟩).trans (hf.head _)
  · intro x hx m hm z
    rcases eq_or_lt_of_le hm with rfl|hm
    · exact P.next_radius i j f x hx (hf.radius x hx _ le_rfl) z
    · rw [P.next_pref i j f x (Nat.le_of_lt_succ hm) z]
      exact hf.radius x hx m (by omega) z
  · intro x hx β l hl
    rcases eq_or_lt_of_le (show l ≤ j from Nat.le_of_lt_succ hl) with rfl|hl
    · rw [P.next_old i _ f x le_rfl]
      exact P.next_bound i _ f x hx β (hf.radius x hx _ le_rfl)
    · rw [P.next_old i _ f x (show l.val+1 ≤ j.val from hl),
        P.next_old i _ f x (show l.val ≤ j.val from hl.le)]
      exact hf.bound x hx β l hl
  · intro x β l hl hg
    have hle : l ≤ j := Nat.le_of_lt_succ hl
    rw [P.next_old i _ f x (show l.val ≤ j.val from hle), P.next_ref i _ f x hle]
    rcases eq_or_lt_of_le hle with rfl|hle
    · exact P.next_raw_good i _ f x β hg
    · rw [P.next_old i _ f x (show l.val+1 ≤ j.val from hle)]
      exact hf.good x β l hle hg

theorem build_prefix (n : ℕ) (hn : n ≤ J) : ∃ f, P.Built i n f := by
  induction n with
  | zero => exact ⟨_,P.built_zero i⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih (by omega)
    exact ⟨_,P.built_next i ⟨n,by omega⟩ hf⟩

/-- One physical table per stage with no regularity conditions on the frequency. -/
structure Main where
  f : Stage J b → P.Cube → P.Word → ℝ
  ok : ∀ i, P.Built i J (f i)

theorem main_exists : Nonempty P.Main := by
  choose f hf using fun i => P.build_prefix i J le_rfl
  exact ⟨⟨f,hf⟩⟩

end Equilateral.Lower.Plan
