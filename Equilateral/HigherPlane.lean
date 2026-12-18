import Equilateral.HigherProduct
import Equilateral.Field
import Equilateral.WalshTransform
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Realizing a moment packet by a table on a product of binary planes

We classify a physical point as the origin, a point on a marked punctured
line, or an unmarked point. Every regular character has the same sum on each
of the three classes.
-/

noncomputable section
open Finset
open scoped Classical
namespace Equilateral.Higher

local notation "𝔽" => ZMod 2
variable {L : Type} [Field L] [Fintype L] [Algebra 𝔽 L]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Exceptional directions in the dual plane. -/
def badDirections (S : Finset L) : Finset (L × L) :=
  S.biUnion (fun a ↦ Finset.univ.image (fun b : L ↦ (-(a*b), b)))

def planeGood (S : Finset L) : Finset (L × L) := Finset.univ \ badDirections S

omit [Algebra 𝔽 L] in
lemma mem_planeGood {S : Finset L} {f : L × L} :
    f ∈ planeGood S ↔ ∀ a ∈ S, f.1 + a * f.2 ≠ 0 := by
  obtain ⟨x,y⟩ := f
  simp only [planeGood, mem_sdiff, mem_univ, true_and, badDirections, mem_biUnion,
    mem_image, Prod.mk.injEq, exists_eq_right, not_exists, not_and]
  exact forall_congr' fun a ↦ forall_congr' fun _ ↦ not_congr (by
    rw [add_eq_zero_iff_eq_neg]; exact eq_comm)

omit [Algebra 𝔽 L] in
lemma planeGood_card (S : Finset L) :
    Fintype.card L ^ 2 ≤ (planeGood S).card + S.card * Fintype.card L := by
  have h : (badDirections S).card ≤ S.card * Fintype.card L := by
    refine card_biUnion_le_card_mul S _ _ ?_
    intro a _
    exact card_image_le.trans (le_of_eq card_univ)
  have h' : (planeGood S).card + (badDirections S).card = Fintype.card L ^ 2 := by
    rw [planeGood, card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_prod,
      sq]
  omega

/-- The three classes. The first coordinate of a point on a punctured line
is nonzero, which makes the slope unique. -/
def tag (S : Finset L) (y : L × L) : Fin 3 :=
  if y = 0 then 0 else if y.1 ≠ 0 ∧ y.2 / y.1 ∈ S then 1 else 2

def planeLabel (L : Type) [Field L] [Fintype L] [Algebra 𝔽 L] :
    (L × L) ≃ₗ[𝔽] Label (L × L) :=
  let e := fieldLabel _ (trace_ne_zero L)
  (e.prodCongr e).trans (prodLabel L L)

lemma plane_line_sum {S : Finset L} {f : L × L} (hf : f ∈ planeGood S)
    {a : L} (ha : a ∈ S) :
    ∑ t ∈ Finset.univ.erase (0 : L), chi f (planeLabel L (t,a*t)) = -1 := by
  rw [show (-1:ℝ) = (if f.1 + a*f.2 = 0 then (Fintype.card L : ℝ) else 0) - 1 by
    simp [(mem_planeGood.mp hf) a ha], ← field_char_punctured _ (trace_ne_zero L)]
  refine sum_congr rfl fun t _ ↦ ?_
  change walshSign (Algebra.trace 𝔽 L (t * f.1) + Algebra.trace 𝔽 L (a * t * f.2)) = _
  rw [← map_add]
  congr 2
  ring

omit [Algebra 𝔽 L] in
lemma sum_marked (S : Finset L) (g : L × L → ℝ) :
    (∑ y, if tag S y = 1 then g y else 0) =
      ∑ a ∈ S, ∑ t ∈ Finset.univ.erase (0 : L), g (t,a*t) := by
  have ht (t y : L) : tag S (t,y) = 1 ↔ t ≠ 0 ∧ y / t ∈ S := by
    by_cases h : (t,y) = (0 : L × L)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [tag]
    simp [tag,h]
  rw [Fintype.sum_prod_type, sum_comm (s := S)]
  have h0 : (∑ y : L, if tag S (0,y) = 1 then g (0,y) else 0) = 0 := by simp [ht]
  rw [← add_sum_erase _ _ (mem_univ (0 : L)), h0, zero_add]
  refine sum_congr rfl fun t ht' ↦ ?_
  have ht0 : t ≠ 0 := (mem_erase.mp ht').1
  rw [← Equiv.sum_comp (Equiv.mulRight₀ t ht0)]
  simp [ht, ht0, mul_div_cancel_right₀]

lemma tag_character {S : Finset L} (hs : 0 ∈ S) {f : L × L} (hf : f ∈ planeGood S)
    (a : Fin 3) :
    (∑ y, if tag S y = a then chi f (planeLabel L y) else 0) =
      weight S.card a := by
  let g := fun y ↦ chi f (planeLabel L y)
  have hn : f ≠ 0 := by
    intro he
    have hu := mem_planeGood.mp hf 0 hs
    simp [he] at hu
  have h0 : (∑ y, if tag S y = 0 then g y else 0) = 1 := by
    have ht (y : L × L) : tag S y = 0 ↔ y = 0 := by
      unfold tag
      split_ifs <;> simp_all
    simp [ht,g]
  have h1 : (∑ y, if tag S y = 1 then g y else 0) = -(S.card : ℝ) := by
    rw [sum_marked]
    have hline : ∀ a ∈ S, (∑ t ∈ Finset.univ.erase (0 : L), g (t,a*t)) = -1 :=
      fun _ ha ↦ plane_line_sum hf ha
    simpa using sum_congr (s₁ := S) rfl hline
  have hall : ∑ y, g y = 0 := ((planeLabel L).toEquiv.sum_comp (chi f)).trans
    (sum_chi_label_of_ne_zero hn)
  have ht : (∑ y, if tag S y = 0 then g y else 0) +
      (∑ y, if tag S y = 1 then g y else 0) +
      (∑ y, if tag S y = 2 then g y else 0) = 0 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine Eq.trans ?_ hall
    exact sum_congr rfl fun y _ ↦ by
      generalize tag S y = b
      fin_cases b <;> norm_num
  change (∑ y, if tag S y = a then g y else 0) = _
  fin_cases a
  · exact h0
  · exact h1
  · change (∑ y, if tag S y = 2 then g y else 0) = (S.card : ℝ) - 1
    linarith

/-- Every factor must be regular. -/
def regular (ι : Type) [Fintype ι] [DecidableEq ι] (S : Finset L) :
    Finset (ι → L × L) := Fintype.piFinset (fun _ ↦ planeGood S)

omit [Algebra 𝔽 L] in
lemma mem_regular {S : Finset L} {f : ι → L × L} :
    f ∈ regular ι S ↔ ∀ i, f i ∈ planeGood S := Fintype.mem_piFinset

omit [Algebra 𝔽 L] in
lemma regular_count (S : Finset L) (h : 16 * Fintype.card ι * S.card ≤ Fintype.card L)
    (h' : S.card ≤ Fintype.card L) :
    15 / 16 * (Fintype.card (ι → L × L) : ℝ) ≤ (regular ι S).card := by
  let q := (Fintype.card L : ℝ)
  let J := (S.card : ℝ)
  let n := Fintype.card ι
  have hq : 0 < q := by unfold q; exact_mod_cast Fintype.card_pos
  have hj : J ≤ q := by unfold J q; exact_mod_cast h'
  have hn : 16 * (n:ℝ) * J ≤ q := by unfold n J q; exact_mod_cast h
  have hg : q ^ 2 ≤ (planeGood S).card + J*q := by unfold q J; exact_mod_cast planeGood_card S
  have hfrac : 0 ≤ 1 + -(J/q) := by linarith [(div_le_one hq).mpr hj]
  have hf : 15 / 16 ≤ (1 + -(J/q)) ^ n := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith) n)
    have h' : (n:ℝ) * (J/q) ≤ 1/16 := by
      rw [← mul_div_assoc, div_le_iff₀ hq]; linarith
    linarith
  have hg' : (1 + -(J/q)) * q ^ 2 ≤ (planeGood S).card := by
    field_simp
    nlinarith
  simp only [regular, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fun,
    Fintype.card_prod, Nat.cast_pow, ← sq]
  exact (mul_le_mul_of_nonneg_right hf (pow_nonneg (sq_nonneg q) n)).trans
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hfrac (sq_nonneg q)) hg' n)

omit [Algebra 𝔽 L] in
lemma zero_not_regular [Nonempty ι] {S : Finset L} (hs : 0 ∈ S) :
    (0 : ι → L × L) ∉ regular ι S := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have := mem_planeGood.mp (mem_regular.mp h i) 0 hs
  simp at this

omit [Algebra 𝔽 L] in
lemma split_regular [Nonempty ι] {S : Finset L} (h₀ : 0 ∈ S) (h₁ : 1 ∈ S)
    {f : ι → L × L} (hf : f ∈ regular ι S) :
    ∃ A B : ι → L × L, A ≠ 0 ∧ B ≠ 0 ∧ A ∉ regular ι S ∧ B ∉ regular ι S ∧ A + B = f := by
  let A := fun i ↦ ((0:L), (f i).1 + (f i).2)
  let B := fun i ↦ ((f i).1, -(f i).1)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := mem_planeGood.mp (mem_regular.mp hf i)
  refine ⟨A,B,?_,?_,?_,?_,?_⟩
  · intro e
    have := congrArg Prod.snd (congrFun e i)
    apply h 1 h₁
    simpa [A] using this
  · intro e
    have := congrArg Prod.fst (congrFun e i)
    apply h 0 h₀
    simpa [B] using this
  · intro h
    have := mem_planeGood.mp (mem_regular.mp h i) 0 h₀
    simp [A] at this
  · intro h
    have := mem_planeGood.mp (mem_regular.mp h i) 1 h₁
    simp [B] at this
  · ext j <;> simp [A,B,add_comm]

end Equilateral.Higher
