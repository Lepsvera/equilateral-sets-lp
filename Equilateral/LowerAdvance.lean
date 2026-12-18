import Equilateral.LowerPrefix
import Equilateral.LowerAlloc

/-!
# Adding one band to the main table

At a zero letter we keep the old value. All other letters use only the
allocation of pairs at the old prefix. Splitting off the last letter in
the transform then gives the old transform plus the sum of the assigned
contributions.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Lower.Plan

variable {p : ℝ} {b M J : ℕ} (P : Plan p b M J)

def raw (n : ℕ) (f : P.Word → ℝ) (β : P.Word) : Atom :=
  ∑ z : P.Pref n, P.W β z.val • D (f z.val)

@[simp] theorem raw_zero (f : P.Word → ℝ) (β : P.Word) : P.raw 0 f β = D (f 0) := by
  let := P.emptyPref
  simp [raw, pref_zero]

theorem raw_top (f : P.Word → ℝ) (β : P.Word) :
    P.raw J f β = readTag false (f ∘ P.S.e.symm) (P.S.e β) := by
  change _ = ∑ t, walshSign (chirp t + polar (P.S.e β) t) • D ((f ∘ P.S.e.symm) t)
  rw [← (P.fullPref.trans P.S.e).sum_comp]
  apply sum_congr rfl
  intro z _
  change _ = walshSign (chirp (P.S.e z.val) + polar (P.S.e β) (P.S.e z.val)) •
    D ((f ∘ P.S.e.symm) (P.S.e z.val))
  rw [Function.comp_apply, Equiv.symm_apply_apply, P.S.factor]
  rfl

theorem raw_pref {n : ℕ} (f : P.Word → ℝ) {β γ : P.Word} (h : P.cut n β = P.cut n γ) :
    P.raw n f β = P.raw n f γ :=
  sum_congr rfl fun z _ => by rw [P.W_pref h z]

theorem raw_clip (f : P.Word → ℝ) (β : P.Word) {n m : ℕ} (h : n ≤ m) :
    P.raw n f (P.clip m β) = P.raw n f β := P.raw_pref _ (P.cut_clip _ h)

theorem raw_congr {n : ℕ} {f g : P.Word → ℝ} (β : P.Word)
    (h : ∀ z : P.Pref n, f z.val = g z.val) : P.raw n f β = P.raw n g β :=
  sum_congr rfl fun z _ => by rw [h]

variable {ι : Type} (j : Fin J)

/-- The signed contribution of one slot. -/
def contribution (β : P.Word) (i : Place (P.r j)) (f : P.Pref j.val → ℝ × ℝ) : Atom :=
  ∑ z : P.Pref j.val, P.W β z.val • (P.S.A j).coeff (β j) i (f z)

theorem contribution_bound (β : P.Word) (i : Place (P.r j)) (f : P.Pref j.val → ℝ × ℝ)
    {a : ℝ} (h : ∀ z, |(f z).1| ≤ a ∧ |(f z).2| ≤ a) :
    Weight p a (P.contribution j β i f)
      (P.count j.val * (6 * (P.q j : ℝ) * P.r j * a ^ (p/2))) := by
  unfold count
  rw [← Finset.card_univ]
  exact Weight.sum_const fun z _ =>
    ((P.S.A j).coeff_bound (β j) i P.ppos (P.rpos j) (h z).1 (h z).2).sign (P.W_abs _ _)

theorem contribution_single (β : P.Word) (i : Place (P.r j)) (a : ℝ × ℝ)
    (z : P.Pref j.val) :
    P.contribution j β i (fun t => if z = t then a else (0,0)) =
      P.W β z.val • (P.S.A j).coeff (β j) i a := by
  unfold contribution
  rw [sum_eq_single z]
  · simp
  · intro t _ ht
    simp [ht.symm]
  · simp

variable (e : ι ↪ Place (P.r j))

/-- Extend the physical table, leaving every previous entry unchanged. -/
def advance (f : P.Word → ℝ) (a : ι → P.Pref j.val → ℝ × ℝ) (t : P.Word) : ℝ :=
  if t j = 0 then f t else (P.S.A j).allocate e (fun i => a i (P.sub j.val t)) (t j)

theorem advance_pref (f : P.Word → ℝ) (a : ι → P.Pref j.val → ℝ × ℝ) {n : ℕ}
    (h : n ≤ j.val) (z : P.Pref n) : P.advance j e f a z.val = f z.val :=
  ite_eq_left (z.property j h)

theorem raw_advance_pref (f : P.Word → ℝ) (a : ι → P.Pref j.val → ℝ × ℝ) {n : ℕ}
    (h : n ≤ j.val) (β : P.Word) :
    P.raw n (P.advance j e f a) β = P.raw n f β :=
  P.raw_congr β (P.advance_pref j e f a h)

theorem advance_prop (f : P.Word → ℝ) (a : ι → P.Pref j.val → ℝ × ℝ)
    (z : P.Pref (j.val+1)) {U : ℝ → Prop} (h0 : U 0) (hf : ∀ t : P.Pref j.val, U (f t.val))
    (ha : ∀ i t, U (a i t).1 ∧ U (a i t).2) : U (P.advance j e f a z.val) := by
  unfold advance
  split
  · rename_i h
    exact hf ⟨z.val, fun k hk => by
      rcases eq_or_lt_of_le (show j ≤ k from hk) with rfl|h'
      · exact h
      · exact z.property k h'⟩
  · exact (P.S.A j).allocate_prop _ _ _ h0 fun i => ha i _

theorem advance_continuous {X : Type} [TopologicalSpace X] (f : X → P.Word → ℝ)
    (a : X → ι → P.Pref j.val → ℝ × ℝ)
    (hf : ∀ t, Continuous fun x => f x t)
    (ha : ∀ i t, (Continuous fun x => (a x i t).1) ∧ (Continuous fun x => (a x i t).2))
    (t : P.Word) : Continuous fun x => P.advance j e (f x) (a x) t := by
  unfold advance
  by_cases h : t j = 0
  · simp only [ite_eq_left h]
    exact hf _
  · simp only [ite_eq_right h]
    exact (P.S.A j).allocate_continuous e _ _ fun i => ha i _

theorem D_advance (f : P.Word → ℝ) (a : ι → P.Pref j.val → ℝ × ℝ)
    (z : P.Pref j.val) (y : (P.S.A j).S) :
    D (P.advance j e f a (P.extend j z y).val) =
      (if y = 0 then D (f z.val) else 0) + D ((P.S.A j).allocate e (fun i => a i z) y) := by
  rw [advance, P.extend_apply, P.sub_extend]
  by_cases h : y = 0
  · subst y
    simp [P.extend_zero]
  · simp [h]

theorem raw_advance [Fintype ι] (f : P.Word → ℝ) (a : ι → P.Pref j.val → ℝ × ℝ)
    (β : P.Word) : P.raw (j.val+1) (P.advance j e f a) β =
      P.raw j.val f β + ∑ i, P.contribution j β (e i) (a i) := by
  unfold raw contribution
  rw [← (P.splitPref j).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm (s := univ) (t := (univ : Finset (P.Pref j.val)))
      (f := fun i z => P.W β z.val • (P.S.A j).coeff (β j) (e i) (a i z)),
    ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro z _
  change ∑ y, P.W β (P.extend j z y).val • D (P.advance j e f a (P.extend j z y).val) = _
  simp_rw [P.W_extend, P.D_advance, mul_smul, smul_add, smul_ite, smul_zero]
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), (P.S.A j).w_zero, one_smul,
    ← Finset.smul_sum, (P.S.A j).sum_allocate, Finset.smul_sum]

end Equilateral.Lower.Plan
