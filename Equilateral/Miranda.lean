import FixedPointTheorems.brouwer
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# The Poincaré–Miranda theorem and the row equations

We apply Brouwer to the coordinatewise projection of `x - f x` onto the box.
This formulation only uses continuity and boundary signs. In particular,
the size of a perturbation needs to be controlled only in value.
-/

noncomputable section

open Set

namespace Equilateral
variable {ι : Type} [Fintype ι]

/-- A continuous vector field with opposite weak signs on opposite faces
has a zero in the box. Degenerate intervals are allowed. -/
theorem miranda_rect (l u : ι → ℝ) (hlu : l ≤ u) (f : (ι → ℝ) → ι → ℝ)
    (hf : ContinuousOn f (Icc l u))
    (hl : ∀ x ∈ Icc l u, ∀ i, x i = l i → f x i ≤ 0)
    (hu : ∀ x ∈ Icc l u, ∀ i, x i = u i → 0 ≤ f x i) :
    ∃ x ∈ Icc l u, f x = 0 := by
  let B := Icc l u
  let t (x : ι → ℝ) (i : ι) : ℝ := max (l i) (min (u i) (x i - f x i))
  have ht (x : ι → ℝ) : t x ∈ B :=
    ⟨fun _ ↦ le_max_left _ _, fun i ↦ max_le (hlu i) (min_le_left _ _)⟩
  have hc : ContinuousOn t B := by
    apply continuousOn_pi.mpr
    intro i
    exact continuousOn_const.sup (continuousOn_const.inf
      ((continuous_apply i).continuousOn.sub (continuousOn_pi.mp hf i)))
  let T : C(B, B) :=
    ⟨fun x ↦ ⟨t x.val, ht _⟩, (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point B (convex_Icc l u) isCompact_Icc
    ⟨l, le_rfl, hlu⟩ T
  refine ⟨x.val, x.property, ?_⟩
  funext i
  have he : max (l i) (min (u i) (x.val i - f x.val i)) = x.val i :=
    congrArg (fun z : B ↦ z.val i) hx
  change f x.val i = 0
  rcases lt_trichotomy (f x.val i) 0 with h | h | h
  · have hi : x.val i < u i := lt_of_le_of_ne (x.property.2 i)
      (fun hi ↦ h.not_ge (hu _ x.property i hi))
    exact False.elim (he.not_gt (lt_of_lt_of_le (lt_min hi (by linarith)) (le_max_right _ _)))
  · exact h
  · have hi : l i < x.val i := lt_of_le_of_ne (x.property.1 i)
      (fun hi ↦ h.not_ge (hl _ x.property i hi.symm))
    exact False.elim (he.not_lt (max_lt hi ((min_le_right _ _).trans_lt (by linarith))))

theorem miranda {a : ℝ} (ha : 0 < a) (f : (ι → ℝ) → ι → ℝ)
    (hf : ContinuousOn f (Icc (fun _ ↦ -a) (fun _ ↦ a)))
    (hl : ∀ x ∈ Icc (fun _ ↦ -a) (fun _ ↦ a), ∀ i, x i = -a → f x i ≤ 0)
    (hu : ∀ x ∈ Icc (fun _ ↦ -a) (fun _ ↦ a), ∀ i, x i = a → 0 ≤ f x i) :
    ∃ x ∈ Icc (fun _ ↦ -a) (fun _ ↦ a), f x = 0 :=
  miranda_rect _ _ (fun _ ↦ neg_le_self ha.le) f hf hl hu

/-- The scalar functions supply a uniform sign margin at the faces. -/
theorem solve_box_faces (a d : ℝ) (ha : 0 < a)
    (f : ι → ℝ → ℝ) (r : ι → (ι → ℝ) → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (Icc (-a) a))
    (hf₁ : ∀ i, f i (-a) ≤ -(d * a)) (hf₂ : ∀ i, d * a ≤ f i a)
    (hb : ∀ i x, (∀ j, x j ∈ Icc (-a) a) → |r i x| ≤ d * a)
    (hc : ∀ i, ContinuousOn (r i) (Icc (fun _ ↦ -a) (fun _ ↦ a))) :
    ∃ x : ι → ℝ, (∀ i, x i ∈ Icc (-a) a) ∧ ∀ i, f i (x i) + r i x = 0 := by
  let S := Icc (fun _ : ι ↦ -a) (fun _ ↦ a)
  have box (x : ι → ℝ) (hx : x ∈ S) (i : ι) : x i ∈ Icc (-a) a := ⟨hx.1 i, hx.2 i⟩
  let F (x : ι → ℝ) (i : ι) := f i (x i) + r i x
  have hF : ContinuousOn F S := by
    apply continuousOn_pi.mpr
    intro i
    exact ((hf i).comp (continuous_apply i).continuousOn (fun x hx ↦ box x hx i)).add (hc i)
  have h₁ (x : ι → ℝ) (hx : x ∈ S) (i : ι) (hi : x i = -a) : F x i ≤ 0 := by
    unfold F
    rw [hi]
    linarith [hf₁ i, (abs_le.mp (hb i x (box x hx))).2]
  have h₂ (x : ι → ℝ) (hx : x ∈ S) (i : ι) (hi : x i = a) : 0 ≤ F x i := by
    unfold F
    rw [hi]
    linarith [hf₂ i, (abs_le.mp (hb i x (box x hx))).1]
  obtain ⟨x, hx, he⟩ := miranda ha F hF h₁ h₂
  exact ⟨x, box x hx, fun i ↦ congrFun he i⟩

/-- A version of the contraction lemma requiring continuity in place of a derivative bound. -/
theorem solve_box_continuous (a d : ℝ) (ha : 0 < a) (_hd : 0 < d)
    (f : ι → ℝ → ℝ) (r : ι → (ι → ℝ) → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (Icc (-a) a)) (hz : ∀ i, f i 0 = 0)
    (hs : ∀ i s t, s ∈ Icc (-a) a → t ∈ Icc (-a) a → s ≤ t →
      d * (t - s) ≤ f i t - f i s)
    (hb : ∀ i x, (∀ j, x j ∈ Icc (-a) a) → |r i x| ≤ d * a)
    (hc : ∀ i, ContinuousOn (r i) (Icc (fun _ ↦ -a) (fun _ ↦ a))) :
    ∃ x : ι → ℝ, (∀ i, x i ∈ Icc (-a) a) ∧ ∀ i, f i (x i) + r i x = 0 := by
  have h0 : (0 : ℝ) ∈ Icc (-a) a := ⟨by linarith, ha.le⟩
  have haa : -a ≤ a := by linarith
  refine solve_box_faces a d ha f r hf ?_ ?_ hb hc
  · intro i
    linarith [hs i (-a) 0 (left_mem_Icc.mpr haa) h0 h0.1, hz i]
  · intro i
    linarith [hs i 0 a h0 (right_mem_Icc.mpr haa) h0.2, hz i]

end Equilateral
