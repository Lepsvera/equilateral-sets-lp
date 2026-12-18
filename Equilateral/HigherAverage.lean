import Equilateral.HigherBlock

/-!
# Averaging over nonzero core multipliers

At a fixed nonzero native core word, multiplication by the different
units runs exactly once through all nonzero local words. Splitting this
bijection into the regular and irregular classes lets us factor the
single-stage coefficient separately on each failed class.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Higher.Charts
local notation "𝔽" => ZMod 2

variable {Y Z : Type} [Field Y] [Fintype Y]

/-- Units carrying the native frequency into a specified local class. -/
def copies (μ : Y × Z) (S : Finset Y) : Finset Yˣ :=
  univ.filter fun c => (localWord c μ).1 ∈ S

@[simp] theorem mem_copies (μ : Y × Z) (S : Finset Y) (c : Yˣ) :
    c ∈ copies μ S ↔ (localWord c μ).1 ∈ S := by simp [copies]

theorem sum_copies (μ : Y × Z) (S : Finset Y) (hβ : μ.1 ≠ 0) (hz : 0 ∉ S)
    (f : Yˣ → ℝ) (g : Y → ℝ) (h : ∀ c, (localWord c μ).1 ∈ S → f c = g (localWord c μ).1) :
    ∑ c ∈ copies μ S, f c = ∑ γ ∈ S, g γ := by
  refine sum_bij (fun c _ => (localWord c μ).1)
    (fun c hc => (mem_copies μ S c).mp hc) ?_ ?_
    (fun c hc => h c ((mem_copies μ S c).mp hc))
  · intro c _ d _ hcd
    exact Units.ext (mul_right_cancel₀ hβ hcd)
  · intro γ hγ
    have hγ' : γ ≠ 0 := fun hzero => hz (hzero ▸ hγ)
    let c := Units.mk0 (γ / μ.1) (div_ne_zero hγ' hβ)
    have he : (localWord c μ).1 = γ := div_mul_cancel₀ _ hβ
    exact ⟨c,(mem_copies μ S c).mpr (he.symm ▸ hγ),he⟩

theorem split_copies (μ : Y × Z) (hβ : μ.1 ≠ 0) (S : Finset Y) (f : Yˣ → ℝ) :
    ∑ c, f c = (∑ c ∈ copies μ S, f c) + ∑ c ∈ copies μ (irregular S), f c := by
  have he : copies μ (irregular S) =
      univ.filter (fun c : Yˣ => (localWord c μ).1 ∉ S) := by
    ext c
    have hn : (localWord c μ).1 ≠ 0 := mul_ne_zero c.ne_zero hβ
    simp [irregular,hn]
  rw [he]
  exact (sum_filter_add_sum_filter_not univ (fun c => (localWord c μ).1 ∈ S) f).symm

@[simp] theorem zero_not_irregular (S : Finset Y) : 0 ∉ irregular S := by simp [irregular]

variable [Algebra 𝔽 Y]
    [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z]
    {s C M : ℕ} {p E R : ℝ} {good : Finset Y}
    (A : Charts p E R C s good Z) (I : Isolator p R M good A.toSchedule)

/-- Sum before suppressing the zero native frequency. -/
def total (j : ChartIdx s) (x : I.X) (μ : Y × Z) : ℝ :=
  ∑ c, tableGram p (A.block I j c) (x,μ) (x,μ)

/-- One regular chart contributes this amount at every nonzero core word. -/
def level : ℝ := good.card * (I.T * E)

theorem level_pos (hE : 0 < E) (hn : good.Nonempty) : 0 < A.level I :=
  mul_pos (by exact_mod_cast card_pos.mpr hn) (mul_pos I.pos hE)

variable (j : ChartIdx s) (x : I.X) (μ : Y × Z)

theorem all_regular (hβ : μ.1 ≠ 0) (hz : 0 ∉ good) (ho : A.toSchedule.ordinary j μ.2) :
    ∑ c ∈ copies μ good, tableGram p (A.block I j c) (x,μ) (x,μ) = A.level I := by
  rw [sum_copies μ good hβ hz _ (fun _ => I.T * E)
    (fun c hc => A.block_success I j c x μ hc ho), sum_const, nsmul_eq_mul, level]

theorem failed_class (hR : 1 < R) (hβ : μ.1 ≠ 0) (hs : μ.2 ∈ A.support j)
    (S : Finset Y) (hz : 0 ∉ S) (regularClass : Prop)
    (hclass : ∀ γ ∈ S, γ ∈ good ↔ regularClass)
    (hf : ¬ regularClass ∨ ¬ A.toSchedule.ordinary j μ.2)
    (he : ∀ i, ∑ γ ∈ S, energy p (A.table j i) γ μ.2 ≤ 0) :
    ∑ c ∈ copies μ S, tableGram p (A.block I j c) (x,μ) (x,μ) ≤ 0 := by
  have hμ : μ ≠ 0 := fun he => hβ (congrArg Prod.fst he)
  obtain ⟨i,a,ha,hw⟩ := I.isolate j x μ regularClass hμ hs hf
  let g := fun γ => a * (R ^ p) ^ i.val * energy p (A.table j i) γ μ.2
  have h (c : Yˣ) (hc : (localWord c μ).1 ∈ S) :
      tableGram p (A.block I j c) (x,μ) (x,μ) = g (localWord c μ).1 := by
    obtain ⟨hw',hz'⟩ := hw c (hclass _ hc)
    exact A.block_isolated I j c x μ hR i a hw' hz'
  rw [sum_copies μ S hβ hz _ g h]
  unfold g
  rw [← mul_sum]
  have hR' := zero_lt_one.trans hR
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (he i)

theorem all_irregular (hR : 1 < R) (hβ : μ.1 ≠ 0) (hs : μ.2 ∈ A.support j) :
    ∑ c ∈ copies μ (irregular good), tableGram p (A.block I j c) (x,μ) (x,μ) ≤ 0 :=
  A.failed_class I j x μ hR hβ hs _ (zero_not_irregular _) False
    (fun _ h => iff_false_intro (mem_sdiff.mp h).2) (.inl not_false)
    (fun i => A.irregular_nonpos j i μ.2 hs)

theorem failed_regular (hR : 1 < R) (hβ : μ.1 ≠ 0) (hz : 0 ∉ good)
    (hs : μ.2 ∈ A.support j) (hf : ¬ A.toSchedule.ordinary j μ.2) :
    ∑ c ∈ copies μ good, tableGram p (A.block I j c) (x,μ) (x,μ) ≤ 0 :=
  A.failed_class I j x μ hR hβ hs good hz True
    (fun _ h => iff_true_intro h) (.inr hf) (fun i => A.failed_nonpos j i μ.2 hs hf)

theorem total_le (hp : 0 < p) (hR : 1 < R) (hz : 0 ∉ good) :
    A.total I j x μ ≤ if μ.1 = 0 then 0 else
      if A.toSchedule.ordinary j μ.2 then A.level I else 0 := by
  by_cases hβ : μ.1 = 0
  · rw [ite_eq_left hβ]
    exact sum_nonpos fun c _ => A.block_core_zero I j c x μ hp hR hz hβ
  rw [ite_eq_right hβ]
  by_cases hs : μ.2 ∈ A.support j
  · rw [total, split_copies μ hβ good]
    have hir := A.all_irregular I j x μ hR hβ hs
    by_cases ho : A.toSchedule.ordinary j μ.2
    · rw [ite_eq_left ho, A.all_regular I j x μ hβ hz ho]
      exact add_le_of_nonpos_right hir
    · rw [ite_eq_right ho]
      exact add_nonpos (A.failed_regular I j x μ hR hβ hz hs ho) hir
  · rw [ite_eq_right (fun ho => hs ho.1)]
    exact (sum_eq_zero (fun c _ => A.block_outside I j c x μ hs)).le

theorem total_clean (hz : 0 ∉ good) (hc : (x,μ) ∉ I.bad) :
    A.total I j x μ = if μ.1 = 0 then 0 else
      if A.toSchedule.ordinary j μ.2 then A.level I else 0 := by
  by_cases hβ : μ.1 = 0
  · rw [ite_eq_left hβ]
    exact sum_eq_zero fun c _ => A.block_clean I j c x μ hc
      (.inl (by simp [localWord,hβ,hz]))
  rw [ite_eq_right hβ]
  by_cases ho : A.toSchedule.ordinary j μ.2
  · rw [ite_eq_left ho, total, split_copies μ hβ good, A.all_regular I j x μ hβ hz ho]
    refine add_eq_left.mpr (sum_eq_zero ?_)
    intro c hc'
    exact A.block_clean I j c x μ hc
      (.inl (mem_sdiff.mp ((mem_copies _ _ _).mp hc')).2)
  · rw [ite_eq_right ho]
    exact sum_eq_zero fun c _ => A.block_clean I j c x μ hc (.inr ho)

end Equilateral.Higher.Charts
