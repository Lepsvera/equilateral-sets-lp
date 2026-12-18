import Equilateral.HigherMask
import Equilateral.Field

/-!
# Binary words and selector charts

A word is a pair consisting of a binary vector and a linear form on the
same space. Its labels support a quadratic sign of constant Walsh magnitude.
An ordinary chart is recovered from the last zero word of the selector.
-/

noncomputable section
open Finset
open scoped Classical
namespace Equilateral.Higher.Selector

local notation "𝔽" => ZMod 2

abbrev Word (n : ℕ) := (Fin n → 𝔽) × Label (Fin n → 𝔽)

lemma card_word (n : ℕ) : Fintype.card (Word n) = 4 ^ n := by
  rw [Fintype.card_prod,card_label,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    ← mul_pow]
  rfl

/-- Coordinate-free bent sign on a doubled binary vector space. -/
def bend {V : Type} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
    (z : Label (V × Label V)) : ℝ :=
  let w := (prodLabel V (Label V)).symm z
  chi ((Module.evalEquiv 𝔽 V).symm w.2) w.1

lemma bend_sign {V : Type} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
    (z : Label (V × Label V)) : bend z = 1 ∨ bend z = -1 := chi_sign _ _

lemma bend_sum {V : Type} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
    (f : V × Label V) :
    (∑ z, chi f z * bend z) = Fintype.card V * chi f.1 f.2 := by
  rw [← (prodLabel V (Label V)).sum_comp (fun z ↦ chi f z * bend z),
    Fintype.sum_prod_type]
  have he := linear_sum_equiv (LinearEquiv.refl 𝔽 V) f.1 f.2
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro z _
  rw [← (Module.evalEquiv 𝔽 V).sum_comp]
  apply sum_congr rfl
  intro v _
  change chi f (prodLabel V (Label V) (z,Module.evalEquiv 𝔽 V v)) *
    bend (prodLabel V (Label V) (z,Module.evalEquiv 𝔽 V v)) = _
  rw [chi_prodLabel, bend]
  simp only [LinearEquiv.symm_apply_apply,LinearEquiv.refl_apply,chi_add_left]
  change chi f.1 z * chi v f.2 * chi v z = chi v z * chi f.1 z * chi v f.2
  ring

variable {s u : ℕ}

abbrev Axis (u : ℕ) (k : Slot s) := Word (u + 1 + k.val)
abbrev Words (u s : ℕ) := ∀ k : Slot s, Axis u k
abbrev Keys (u s : ℕ) := ∀ k : Slot s, Label (Axis u k)
abbrev Upper (j : ChartIdx s) := {k : Slot s // upper j k}

def q (u : ℕ) (k : Slot s) : ℝ := Fintype.card (Axis u k)

lemma q_eq (u : ℕ) (k : Slot s) : q u k = (4:ℝ) ^ (u + 1 + k.val) := by
  rw [q,card_word]; norm_cast

lemma q_one (u : ℕ) (k : Slot s) : 1 ≤ q u k := by
  rw [q_eq]; exact one_le_pow₀ (by norm_num)

lemma q_pos (u : ℕ) (k : Slot s) : 0 < q u k := zero_lt_one.trans_le (q_one u k)

lemma bend_sq (u : ℕ) (k : Slot s) (f : Axis u k) :
    (∑ z, chi f z * bend z) ^ 2 = q u k := by
  rw [bend_sum,mul_pow,sq (chi _ _),chi_mul_self,mul_one,q,Fintype.card_prod,
      card_label,Nat.cast_mul,sq]

def dropped (j : ChartIdx s) (k : Slot s) := k.val + 1 = j.val

lemma upper_not_dropped {j : ChartIdx s} {k : Slot s} (h : upper j k) :
    ¬ dropped j k := by unfold upper at h; unfold dropped; omega

def schedule (u s : ℕ) : Schedule s (Words u s) where
  test k := LinearMap.single 𝔽 (Axis u) k ∘ₗ LinearMap.proj k
  support j := {
    carrier := { ζ | ∀ k, dropped j k → ζ k = 0 }
    zero_mem' := fun _ _ ↦ rfl
    add_mem' := fun {x y} hx hy k hk ↦ by
      change x k + y k = 0
      rw [hx k hk,hy k hk,add_zero]
    smul_mem' := fun c x hx k hk ↦ by
      change c • x k = 0
      rw [hx k hk,smul_zero] }

lemma mem_support {ζ : Words u s} {j : ChartIdx s} :
    ζ ∈ (schedule u s).support j ↔ ∀ k, dropped j k → ζ k = 0 := Iff.rfl

lemma support_zero (ζ : Words u s) : ζ ∈ (schedule u s).support 0 := by
  rw [mem_support]; simp [dropped]

lemma support_succ {ζ : Words u s} {k : Slot s} :
    ζ ∈ (schedule u s).support k.succ ↔ ζ k = 0 := by
  rw [mem_support]
  constructor
  · exact fun h ↦ h k rfl
  · intro h l hl
    have he : l = k := Fin.ext (Nat.succ.inj hl)
    exact he.symm ▸ h

lemma test_zero {ζ : Words u s} {k : Slot s} :
    (schedule u s).test k ζ = 0 ↔ ζ k = 0 := by
  change Pi.single k (ζ k) = (0 : Words u s) ↔ _
  constructor
  · intro h; simpa using congrFun h k
  · intro h; simp [h]

lemma ordinary_iff {ζ : Words u s} {j : ChartIdx s} :
    (schedule u s).ordinary j ζ ↔
      ζ ∈ (schedule u s).support j ∧ ∀ k, upper j k → ζ k ≠ 0 := by
  simp only [Schedule.ordinary,ne_eq,test_zero]

lemma ordinary_max {ζ : Words u s} {j l : ChartIdx s}
    (h : (schedule u s).ordinary j ζ) (hl : ζ ∈ (schedule u s).support l) : l ≤ j := by
  induction l using Fin.cases with
  | zero => exact Fin.zero_le _
  | succ k =>
    have hk := support_succ.mp hl
    have hne : ¬upper j k := fun hu ↦ (ordinary_iff.mp h).2 k hu hk
    exact Nat.lt_of_not_ge hne

lemma ordinary_unique (ζ : Words u s) : ∃! j, (schedule u s).ordinary j ζ := by
  let A := univ.filter fun j ↦ ζ ∈ (schedule u s).support j
  have ha : A.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,support_zero ζ⟩⟩
  let j := A.max' ha
  have hj : ζ ∈ (schedule u s).support j := (mem_filter.mp (A.max'_mem ha)).2
  have ho : (schedule u s).ordinary j ζ := by
    refine ordinary_iff.mpr ⟨hj, ?_⟩
    intro k hk he
    have hle : k.succ ≤ j :=
      A.le_max' k.succ (mem_filter.mpr ⟨mem_univ _,support_succ.mpr he⟩)
    exact Nat.not_succ_le_self _ (Nat.le_trans hle hk)
  exact ⟨j,ho,fun l hl ↦ le_antisymm (ordinary_max ho hl.1) (ordinary_max hl hj)⟩

/-- Splitting off the dropped word gives the exact cost of a chart. -/
def splitWord (u : ℕ) (k : Slot s) :
    Words u s ≃ (↥((schedule u s).support k.succ) × Axis u k) where
  toFun ζ := (⟨ζ - Pi.single k (ζ k), support_succ.mpr (by simp)⟩,ζ k)
  invFun z := z.1.val + Pi.single k z.2
  left_inv ζ := sub_add_cancel _ _
  right_inv z := by
    have hz : z.1.val k = 0 := support_succ.mp z.1.property
    refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [hz]

lemma card_support_zero (u s : ℕ) :
    Fintype.card ((schedule u s).support 0) = Fintype.card (Words u s) :=
  Fintype.card_congr (Equiv.subtypeUnivEquiv support_zero)

lemma card_support_succ (u : ℕ) (k : Slot s) :
    Fintype.card ((schedule u s).support k.succ) * Fintype.card (Axis u k) =
    Fintype.card (Words u s) := by
  rw [← Fintype.card_prod, ← Fintype.card_congr (splitWord u k)]

end Equilateral.Higher.Selector
