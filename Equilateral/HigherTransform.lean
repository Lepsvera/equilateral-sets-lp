import Equilateral.HigherSelector

/-!
# Fourier sums on the selectors

The dropped word is always free. We divide its cardinality out of the
Fourier sum, leaving a product over active coordinates. This convention
makes the ordinary signs exactly +1 and -1.
-/

noncomputable section
open Finset
open scoped Classical
namespace Equilateral.Higher.Selector

variable {s u : ℕ} {j : ChartIdx s}

def denominator (u : ℕ) (j : ChartIdx s) : ℝ :=
  ∏ k, if dropped j k then q u k else 1

lemma denominator_pos (u : ℕ) (j : ChartIdx s) : 0 < denominator u j :=
  prod_pos fun k _ ↦ by split; exact q_pos u k; exact zero_lt_one

abbrev Factors (u s : ℕ) := ∀ k : Slot s, Label (Axis u k) → ℝ

def product (j : ChartIdx s) (h : Factors u s) (z : Keys u s) : ℝ :=
  ∏ k, if dropped j k then 1 else h k (z k)

def fourier (j : ChartIdx s) (h : Factors u s) (ζ : Words u s) : ℝ :=
  ∏ k, if dropped j k then (if ζ k = 0 then 1 else 0) else
    ∑ z, chi (ζ k) z * h k z

lemma full_sum {k : Slot s} (f : Axis u k) :
    (∑ z, chi f z) = if f = 0 then q u k else 0 := by
  by_cases hf : f = 0
  · rw [hf]; simp [q]
  · exact (sum_chi_label_of_ne_zero hf).trans (ite_eq_right hf).symm

lemma fourier_sum (j : ChartIdx s) (h : Factors u s) (ζ : Words u s) :
    (∑ z, chi ζ (piLabel (Axis u) z) * product j h z) =
      denominator u j * fourier j h ζ := by
  simp only [chi_piLabel,product,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k z ↦ chi (ζ k) z * (if dropped j k then 1 else h k z)),
    denominator,fourier,← prod_mul_distrib]
  refine prod_congr rfl fun k _ ↦ ?_
  by_cases hd : dropped j k
  · simp only [ite_eq_left hd,mul_one,full_sum]
    split <;> ring
  · simp [hd]

lemma fourier_unsupported (h : Factors u s) {ζ : Words u s}
    (hz : ζ ∉ (schedule u s).support j) : fourier j h ζ = 0 := by
  rw [mem_support] at hz
  push Not at hz
  obtain ⟨k,hk,hz⟩ := hz
  exact prod_eq_zero (mem_univ k) (by simp [hk,hz])

/-- The physical pattern requires the set of nonzero active words to be m. -/
def realizes (j : ChartIdx s) (m : Finset (Slot s)) (z : Keys u s) : Prop :=
  ∀ k, ¬ dropped j k → (z k ≠ 0 ↔ k ∈ m)

lemma realizes_unique {m n : Finset (Slot s)} {z : Keys u s}
    (hm : ∀ k ∈ m, upper j k) (hn : ∀ k ∈ n, upper j k)
    (hmz : realizes j m z) (hnz : realizes j n z) : m = n := by
  ext k
  by_cases hk : dropped j k
  · exact iff_of_false (fun h ↦ upper_not_dropped (hm k h) hk)
      (fun h ↦ upper_not_dropped (hn k h) hk)
  · exact (hmz k hk).symm.trans (hnz k hk)

def maskFactor (u : ℕ) (m : Finset (Slot s)) : Factors u s :=
  fun k z ↦ if (z ≠ 0 ↔ k ∈ m) then 1 else 0

lemma product_mask (j : ChartIdx s) (m : Finset (Slot s)) (z : Keys u s) :
    product j (maskFactor u m) z = if realizes j m z then 1 else 0 := by
  by_cases h : realizes j m z
  · rw [ite_eq_left h]
    refine prod_eq_one fun k _ ↦ ?_
    by_cases hd : dropped j k
    · simp [hd]
    · rw [ite_eq_right hd,maskFactor,ite_eq_left (h k hd)]
  · rw [ite_eq_right h]
    unfold realizes at h
    obtain ⟨k,hk⟩ := not_forall.mp h
    obtain ⟨hd,he⟩ := not_imp.mp hk
    exact prod_eq_zero (mem_univ k) (by rw [ite_eq_right hd,maskFactor,ite_eq_right he])

def impact (j : ChartIdx s) (m : Finset (Slot s)) (ζ : Words u s) : ℝ :=
  fourier j (maskFactor u m) ζ

lemma impact_sum (j : ChartIdx s) (m : Finset (Slot s)) (ζ : Words u s) :
    (∑ z, if realizes j m z then chi ζ (piLabel (Axis u) z) else 0) =
      denominator u j * impact j m ζ := by
  simpa only [impact,product_mask,mul_ite,mul_one,mul_zero] using
    fourier_sum j (maskFactor u m) ζ

lemma guard_sum {k : Slot s} (f : Axis u k) :
    (∑ z, chi f z * (if z = 0 then (1:ℝ) else 0)) = 1 := by
  simp [mul_ite]

lemma hit_sum {k : Slot s} (f : Axis u k) :
    (∑ z, chi f z * (if z ≠ 0 then (1:ℝ) else 0)) =
      (if f = 0 then q u k else 0) - 1 := by
  rw [← full_sum,← guard_sum f,← sum_sub_distrib]
  refine sum_congr rfl fun z _ ↦ ?_
  by_cases hz : z = 0 <;> simp [hz]

lemma impact_supported {m : Finset (Slot s)} (hm : ∀ k ∈ m, upper j k)
    {ζ : Words u s} (hz : ζ ∈ (schedule u s).support j) :
    impact j m ζ = ∏ k ∈ m, ((if ζ k = 0 then q u k else 0) - 1) := by
  unfold impact fourier
  rw [← prod_subset m.subset_univ]
  · refine prod_congr rfl fun k hk ↦ ?_
    rw [ite_eq_right (upper_not_dropped (hm k hk))]
    simpa only [maskFactor,hk,iff_true] using hit_sum (ζ k)
  · intro k _ hk
    by_cases hd : dropped j k
    · rw [ite_eq_left hd,ite_eq_left (mem_support.mp hz k hd)]
    · rw [ite_eq_right hd]
      simp only [maskFactor,hk,iff_false,not_not,guard_sum]

lemma impact_head {ζ : Words u s} (hz : ζ ∈ (schedule u s).support j) :
    impact j ∅ ζ = 1 := by
  rw [impact_supported (by simp) hz,prod_empty]

lemma impact_ordinary {m : Finset (Slot s)} (hm : ∀ k ∈ m, upper j k)
    {ζ : Words u s} (hz : (schedule u s).ordinary j ζ) :
    impact j m ζ = (-1:ℝ) ^ m.card := by
  rw [impact_supported hm hz.1,← prod_const]
  refine prod_congr rfl fun k hk ↦ ?_
  rw [ite_eq_right ((ordinary_iff.mp hz).2 k (hm k hk)),zero_sub]

lemma impact_bound {m : Finset (Slot s)} (hm : ∀ k ∈ m, upper j k)
    {ζ : Words u s} (hz : ζ ∈ (schedule u s).support j) :
    |impact j m ζ| ≤ ∏ k ∈ m, q u k := by
  rw [impact_supported hm hz,abs_prod]
  refine prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun k _ ↦ ?_)
  have h := q_one u k
  rw [abs_le]
  split <;> constructor <;> linarith

end Equilateral.Higher.Selector
