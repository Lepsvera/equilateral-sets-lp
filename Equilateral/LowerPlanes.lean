import Equilateral.LowerBundles

/-!
# The alphabet of one band

The slot with multiplicity zero is allowed and has no physical assignment.
We index the unused first-plane slope and the distinguished second-plane
test by the same option type. This reserves a dual point that passes all
tests without a probability argument.
-/

noncomputable section
open scoped Classical
open Finset

namespace Equilateral.Lower.Plane

def count {r : ℕ} (m : ℕ) (i : Place r) := if i.1 then m else 1

abbrev Stem (r m : ℕ) := Σ i : Place r, Fin (count m i)

abbrev Name (r m : ℕ) := Option (Stem r m)

theorem card_stem (r m : ℕ) : Fintype.card (Stem r m) = (m+1) * r^3 := by
  change Fintype.card (Σ i : Place r, Fin (count m i)) = _
  rw [Fintype.card_sigma]
  trans ∑ i : Place r, count m i
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_eq_nat_card, Nat.card_fin]
  simp only [Fintype.card_fin, Place, Fintype.sum_prod_type,
    Fintype.sum_bool, count, Bool.false_eq_true, ↓reduceIte, sum_const,
    Finset.card_univ, smul_eq_mul]
  ring

theorem card_name_lt {q r m : ℕ} (hr : 0 < r) (h : (m + 1) * r^4 < q) :
    Fintype.card (Name r m) ≤ q := by
  change Fintype.card (Option (Stem r m)) ≤ q
  rw [Fintype.card_option, card_stem]
  exact Nat.succ_le_of_lt (lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by decide : 3 ≤ 4))) h)

variable {F G : Type} [Field F] [Field G] {q r m : ℕ} (s : Name r m ↪ F)

def slopes : Stem r m ↪ F :=
  ⟨fun n => s (some n), fun _ _ h ↦ Option.some.inj (s.injective h)⟩

def bundle (i : Place r) : Fin (count m i) ↪ F :=
  ⟨fun k => slopes s ⟨i,k⟩, fun _ _ h ↦ by simpa using (slopes s).injective h⟩

abbrev Symbols (F G : Type) := (F × F) × (G × G)

variable [Algebra Bit F] [Algebra Bit G] [Fintype F] [Fintype G]

def test (β : Symbols F G) (a : Name r m) : Prop :=
  match a with
  | none => hit β.2 0
  | some _ => hit β.1 (s a)

def fail (β : Symbols F G) : Option (Name r m) :=
  if h : ∃ a, test s β a then some h.choose else none

theorem test_of_fail {β : Symbols F G} {a : Name r m} (h : fail s β = some a) :
    test s β a := by
  unfold fail at h
  split at h
  · next ht =>
      rw [← Option.some.inj h]
      exact ht.choose_spec
  · contradiction

theorem no_test {β : Symbols F G} (h : fail s β = none) (a : Name r m) : ¬ test s β a := by
  intro ha
  simp [fail, show ∃ a, test s β a from ⟨a,ha⟩] at h

def good (G : Type) [Field G] : Symbols F G :=
  ((0, (binarySquare F).symm (s none)), (0,1))

theorem good_ok [CharP F 2] : fail s (good s G) = none := by
  have h : ¬ ∃ a, test s (good s G) a := by
    rintro ⟨_|a,ha⟩
    · simp [test, good, hit] at ha
    · exact miss (s.injective.ne (by simp : (none : Name r m) ≠ some a)) ha
  simp [fail, h]

def amp (β : Symbols F G) (i : Place r) : ℝ :=
  ∑ k, coeff β.1 (bundle s i k)

theorem amp_good {β : Symbols F G} (h : fail s β = none) (i : Place r) :
    amp s β i = -(if i.1 then (m : ℝ) else 1) := by
  have hn (k : Fin (count m i)) : ¬ hit β.1 (bundle s i k) := no_test s h (some ⟨i,k⟩)
  have he (k : Fin (count m i)) : coeff β.1 (bundle s i k) = -1 := by
    rw [coeff, ite_eq_right (hn k), zero_sub]
  simp only [amp, he, sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp [count]

omit [Fintype F] [Algebra Bit F] [Field F] in
theorem rel_bound (β : Symbols F G) : |coeff β.2 0| ≤ (Fintype.card G : ℝ) := by
  have h : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  rw [coeff, abs_le]
  split <;> constructor <;> linarith

def evaluate (x y : Place r → ℝ) (t : Symbols F G) : ℝ :=
  assign (slopes s) (fun n ↦ x n.1) (fun n ↦ y n.1) t

omit [Algebra Bit F] [Algebra Bit G] [Fintype F] [Fintype G] in
theorem evaluate_fixed (t : Symbols F G) :
    (∀ x y, evaluate s x y t = 0) ∨
    (∃ i, ∀ x y, evaluate s x y t = x i) ∨ (∃ i, ∀ x y, evaluate s x y t = y i) := by
  rcases assign_fixed (slopes s) t with h | ⟨n,h⟩ | ⟨n,h⟩
  · exact Or.inl fun x y => h (fun n ↦ x n.1) (fun n ↦ y n.1)
  · exact Or.inr (Or.inl ⟨n.1, fun x y => h (fun n ↦ x n.1) (fun n ↦ y n.1)⟩)
  · exact Or.inr (Or.inr ⟨n.1, fun x y => h (fun n ↦ x n.1) (fun n ↦ y n.1)⟩)

def wt (β t : Symbols F G) := weight β.1 t.1 * weight β.2 t.2

theorem wt_orthogonal (β γ : Symbols F G) :
    ∑ t, wt β t * wt γ t = if β = γ then (Fintype.card (Symbols F G) : ℝ) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [wt]
  simp_rw [mul_mul_mul_comm (weight β.1 _) (weight β.2 _), ← mul_sum, ← sum_mul, orthogonal]
  by_cases hf : β.1 = γ.1 <;> by_cases hg : β.2 = γ.2 <;>
    simp [Prod.ext_iff, hf, hg, Symbols, Fintype.card_prod]

theorem evaluate_transform (β : Symbols F G) (x y : Place r → ℝ) :
    ∑ t, wt β t • D (evaluate s x y t) =
      ∑ i, amp s β i • (D (x i) + coeff β.2 0 • D (y i)) := by
  unfold evaluate wt
  rw [assign_transform, Fintype.sum_sigma]
  simp only [amp, sum_smul]
  rfl

def alphabet [CharP F 2] (hq : Fintype.card F = q) (hr : Fintype.card G = r) :
    Alphabet q r m where
  S := Symbols F G
  size := by simp only [Symbols, Fintype.card_prod, hq, hr]; ring
  w := wt
  w_zero β := by simp [wt]
  w_unit β t := by rw [wt, abs_mul, weight_unit, weight_unit, one_mul]
  orthogonal β γ := by
    rw [wt_orthogonal]
    by_cases h : β = γ <;> simp [h]
  Name := Name r m
  fail := fail s
  good := good s G
  good_ok := good_ok s
  eval := evaluate s
  eval_zero x y := assign_zero _ _ _
  eval_fixed := evaluate_fixed s
  amp := amp s
  rel β := coeff β.2 0
  amp_bound β i := by rw [← hq]; exact bundle_bound (bundle s i) β.1
  rel_bound β := by rw [← hr]; exact rel_bound β
  amp_good _ := amp_good s
  rel_good β h := by rw [coeff, ite_eq_right (show ¬ hit β.2 0 from no_test s h none), zero_sub]
  transform := evaluate_transform s

end Equilateral.Lower.Plane
