import Equilateral.LowerAlphabet
import Equilateral.LowerWeight

/-!
# Assigning ordered pairs to slots

An unused slot carries two zeros. The allocation is fixed while the
entries move. In particular each physical value is either identically zero
or a single specified entry of an ordered pair, so continuity carries over.
-/

noncomputable section
open scoped Classical
namespace Equilateral.Lower

/-- Reverse a pair of entries on a negative sign. -/
def orient (s x y : ℝ) : ℝ × ℝ := if s = 1 then (x,y) else (y,x)

theorem orient_diff {s : ℝ} (hs : |s| = 1) (x y : ℝ) :
    D (orient s x y).2 - D (orient s x y).1 = s • (D y - D x) := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with rfl | rfl
  · simp [orient]
  · norm_num [orient]

theorem orient_fixed (s : ℝ) :
    (∀ x y, orient s x y = (x,y)) ∨ (∀ x y, orient s x y = (y,x)) := by
  by_cases h : s = 1
  · exact .inl fun _ _ => ite_eq_left h
  · exact .inr fun _ _ => ite_eq_right h

theorem orient_prop {s x y : ℝ} {P : ℝ → Prop} (hx : P x) (hy : P y) :
    P (orient s x y).1 ∧ P (orient s x y).2 := by
  rcases orient_fixed s with h|h
  · rw [h]; exact ⟨hx,hy⟩
  · rw [h]; exact ⟨hy,hx⟩

theorem orient_continuous {X : Type*} [TopologicalSpace X] {s : ℝ} {x y : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) :
    (Continuous fun u => (orient s (x u) (y u)).1) ∧
    (Continuous fun u => (orient s (x u) (y u)).2) := by
  rcases orient_fixed s with h|h
  · simp only [h]; exact ⟨hx,hy⟩
  · simp only [h]; exact ⟨hy,hx⟩

namespace Alphabet

variable {q r m : ℕ} (A : Alphabet q r m)
variable {ι : Type}

def coeff (β : A.S) (i : Place r) (a : ℝ × ℝ) : Atom :=
  A.amp β i • (D a.1 + A.rel β • D a.2)

@[simp] theorem coeff_zero (β : A.S) (i : Place r) : A.coeff β i (0,0) = 0 := by
  simp [coeff]

theorem coeff_good {β : A.S} (h : A.fail β = none) (i : Place r) (a : ℝ × ℝ) :
    A.coeff β i a = (if i.1 then (m : ℝ) else 1) • (D a.2 - D a.1) := by
  rw [coeff, A.amp_good _ h, A.rel_good _ h, neg_one_smul, neg_smul, ← smul_neg,
    neg_add_rev, neg_neg, ← sub_eq_add_neg]

theorem coeff_bound (β : A.S) (i : Place r) {p a : ℝ} (hp : 0 < p) (hr : 1 ≤ r)
    {t : ℝ × ℝ} (hx : |t.1| ≤ a) (hy : |t.2| ≤ a) :
    Weight p a (A.coeff β i t) (6 * (q : ℝ) * r * a ^ (p/2)) := by
  have ha := (abs_nonneg _).trans hx
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  refine ((Weight.atom_le hp.le hx).add ((Weight.atom_le hp.le hy).smul
    (A.rel β)) |>.smul (A.amp β i)).mono ?_
  calc
    _ ≤ (3 * q) * ((r : ℝ) * a ^ (p/2) + (r : ℝ) * a ^ (p/2)) := by
      gcongr
      · exact A.amp_bound _ _
      · exact le_mul_of_one_le_left (by positivity) hr'
      · exact A.rel_bound _
    _ = _ := by ring

/-- Assign the given pairs to private slots. -/
def allocate (e : ι ↪ Place r) (f : ι → ℝ × ℝ) (t : A.S) : ℝ :=
  A.eval (Function.extend e (fun i => (f i).1) 0)
    (Function.extend e (fun i => (f i).2) 0) t

@[simp] theorem allocate_zero (e : ι ↪ Place r) (f : ι → ℝ × ℝ) :
    A.allocate e f 0 = 0 := A.eval_zero _ _

theorem allocate_fixed (e : ι ↪ Place r) (t : A.S) :
    (∀ f, A.allocate e f t = 0) ∨ (∃ i, ∀ f, A.allocate e f t = (f i).1) ∨
      (∃ i, ∀ f, A.allocate e f t = (f i).2) := by
  rcases A.eval_fixed t with h|⟨u,h⟩|⟨u,h⟩
  · exact .inl (fun _ => h _ _)
  · by_cases hu : u ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hu
      exact .inr (.inl ⟨i, fun f => (h _ _).trans (e.injective.extend_apply ..)⟩)
    · exact .inl fun f => (h _ _).trans (Function.extend_apply' _ _ _ hu)
  · by_cases hu : u ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hu
      exact .inr (.inr ⟨i, fun f => (h _ _).trans (e.injective.extend_apply ..)⟩)
    · exact .inl fun f => (h _ _).trans (Function.extend_apply' _ _ _ hu)

theorem allocate_prop (e : ι ↪ Place r) (f : ι → ℝ × ℝ) (t : A.S)
    {P : ℝ → Prop} (h0 : P 0) (h : ∀ i, P (f i).1 ∧ P (f i).2) : P (A.allocate e f t) := by
  rcases A.allocate_fixed e t with he|⟨i,he⟩|⟨i,he⟩ <;> rw [he]
  · exact h0
  · exact (h i).1
  · exact (h i).2

theorem allocate_continuous {X : Type*} [TopologicalSpace X] (e : ι ↪ Place r)
    (f : X → ι → ℝ × ℝ) (t : A.S)
    (hf : ∀ i, (Continuous fun x => (f x i).1) ∧ (Continuous fun x => (f x i).2)) :
    Continuous fun x => A.allocate e (f x) t := by
  rcases A.allocate_fixed e t with he|⟨i,he⟩|⟨i,he⟩ <;> simp only [he]
  · exact continuous_const
  · exact (hf i).1
  · exact (hf i).2

theorem sum_allocate [Fintype ι] (β : A.S) (e : ι ↪ Place r) (f : ι → ℝ × ℝ) :
    ∑ t, A.w β t • D (A.allocate e f t) = ∑ i, A.coeff β (e i) (f i) := by
  unfold allocate
  rw [A.transform]
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro u hu
    rw [Function.extend_apply' _ _ _ hu, Function.extend_apply' _ _ _ hu]
    simp
  · intro i
    rw [e.injective.extend_apply, e.injective.extend_apply]
    rfl

end Alphabet
end Equilateral.Lower
