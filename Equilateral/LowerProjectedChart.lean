import Equilateral.LowerGuard
import Equilateral.LowerAssemble
import Equilateral.LowerProfile

/-!
# Projecting channels and moving the local diagonal to the graph cover

A projected collision recovers the aligned data. The conditional message
excludes the exceptional line, and injectivity on the *translated* support
then recovers the discarded tag. This is where the common shift in the
support condition matters.
-/
noncomputable section
open scoped Classical
namespace Equilateral
local notation "𝔽" => ZMod 2

theorem HasSpectrum.reindex {F V G : Type} [AddCommGroup F] [Module 𝔽 F] [Fintype F]
    [AddCommGroup V] [Module 𝔽 V] [Fintype V] {p : ℝ} {d : F → ℝ} {n : ℕ}
    (h : HasSpectrum p G n d) (e : F ≃ₗ[𝔽] V) :
    HasSpectrum p G n (fun x ↦ d (e.symm x)) := by
  convert h.push e.toLinearMap using 1
  funext x
  obtain ⟨f, rfl⟩ := e.surjective x
  rw [e.symm_apply_apply]
  exact (pushSpectrum_apply d e.injective f).symm

namespace Lower
open Fintype

variable {W R G Z K C : Type} [Field W] [Module 𝔽 W] [Fintype W]
    [AddCommGroup R] [Module 𝔽 R] [Fintype R]
    [AddCommGroup G] [Module 𝔽 G] [Fintype G]
    [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z]
    [Field K] [Algebra 𝔽 K] [Fintype K]
    [Fintype C] {p T : ℝ} {supp : C → Z → Prop}

omit [Fintype Z] in
private theorem overlap (L : Guard W R G Z K) {i j : Fin L.count}
    {f f' : Main W R G × Z} (hij : i ≠ j) (hf : f ≠ 0)
    (he : (L.J i f).1 = (L.J j f').1) :
    f.1.1 = f'.1.1 ∧ f.1.2.1 = f'.1.2.1 ∧ f.1.1.2 ≠ 0 ∧
      (f.2 = f'.2 → f.1.2.2 ≠ f'.1.2.2) := by
  obtain ⟨ha, ht, hu⟩ := L.collision i j f f' hf he
  simp only [align_apply, Prod.mk.injEq] at ha ht
  refine ⟨ha.1,ha.2.1,?_,?_⟩
  · intro hs
    exact hij (hu (ht hs).1 (ht hs).2).1
  · intro hz hg
    have h := ha.2.2
    rw [hg] at h
    exact hij (hu (add_left_cancel h) hz).1

variable {U : C → Type} [∀ c, AddCommGroup (U c)] [∀ c, Module 𝔽 (U c)] [∀ c, Fintype (U c)]
    (A : LocalChart W R G Z C p T supp) (L : Guard W R G Z K)
    (π : ∀ c, Z →ₗ[𝔽] U c) (hinj : ∀ c, Set.InjOn (π c) {z | supp c z})

namespace LocalChart

include hinj in
theorem spectrum (hp : 0 < p) :
    HasSpectrum p (Fin L.count) (card K ^ 2 * ∑ c, card (U c)) (tableDiagonal p A.P) := by
  let P (c : C) := (LinearMap.id (R := 𝔽) (M := K × K)).prodMap (π c)
  have hc : card K ^ 2 * ∑ c, card (U c) = ∑ c, card ((K × K) × U c) := by
    simp only [card_prod, pow_two, Finset.mul_sum]
  rw [hc]
  refine projected_spectrum hp A.P L.J P L.injective ?_ ?_ ?_
  · intro c i f f' he
    exact L.first_injective i (congrArg (fun y ↦ y.1.1) he)
  · intro c i j f f' hij hf _ h₁ h₂ he
    have he₁ := congrArg Prod.fst he
    change (L.J i f).1 = (L.J j f').1 at he₁
    obtain ⟨ha,hr,hs,-⟩ := overlap L hij hf he₁
    have he₂ := congrArg Prod.snd he
    change π c (L.J i f).2 = π c (L.J j f').2 at he₂
    rw [L.literal,L.literal] at he₂
    obtain ⟨β,hβ⟩ := A.support f.1.1.1 f.1.1.2 f.1.2.1 hs
    have h₂' : supp c (f'.2 + β) := by
      apply hβ c f'.1.2.2
      rw [ha, hr]
      exact h₂
    have hz := hinj c (hβ c f.1.2.2 f.2 h₁) h₂' (by rw [map_add, map_add, he₂])
    exact Prod.ext he₁ (by rw [L.literal,L.literal]; exact add_right_cancel hz)
  · intro i j f f' hij hf _ he
    obtain ⟨ha,hr,hs,hn⟩ := overlap L hij hf (congrArg Prod.fst he)
    have hz : f.2 = f'.2 := by rw [← L.literal i f, ← L.literal j f', he]
    have h := A.orthogonal f.1.1.1 f.1.1.2 f.1.2.1 f.1.2.2 f'.1.2.2 f.2 hs (hn hz)
    change tableGram p A.P f ((f.1.1, (f.1.2.1, f'.1.2.2)), f.2) = 0 at h
    rw [ha, hr, hz] at h
    exact h

def diagonal (z : (R × G) × Z) : Frame.LocalDiagonal W T where
  d x := tableDiagonal p A.P ((x,z.1),z.2)
  at_zero := A.at_zero _ _ _
  regular _ := A.regular _ _ _ _ _
  cap _ := A.cap _

include hinj in
theorem chart_spectrum (hp : 0 < p) :
    HasSpectrum p (Fin L.count) (card K ^ 2 * ∑ c, card (U c))
      (fun f : (W × W) × ((R × G) × Z) ↦ (A.diagonal f.2).d f.1) :=
  (A.spectrum L π hinj hp).reindex (LinearEquiv.prodAssoc 𝔽 (W × W) (R × G) Z)

end LocalChart
end Lower
end Equilateral
