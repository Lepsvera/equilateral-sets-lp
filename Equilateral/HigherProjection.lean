import Equilateral.HigherGram
import Equilateral.Records

/-!
# Projected coordinates for the higher-exponent construction

Primary channels need a literal word in the chart support. Auxiliary
channels keep only the core coordinate of the micro word. A shared
failure in the auxiliary test replaces the missing coordinates.
-/
noncomputable section
open scoped Classical
open Fintype
namespace Equilateral.Higher.Charts
local notation "𝔽" => ZMod 2

variable {Y Z : Type} [Field Y] [Algebra 𝔽 Y] [Fintype Y]
    [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z]
    {s C M : ℕ} {p E R : ℝ} {good : Finset Y}
    (A : Charts p E R C s good Z) (I : Isolator p R M good A.toSchedule)

abbrev LiftData (K : Type) [Field K] [Algebra 𝔽 K] [Fintype K] :=
  FieldLift I.X (Y × Z) K I.G I.X (fun g x ↦ I.align g x) (fun _ _ _ _ _ ↦ True)

/-- Project to the zero subspace for each auxiliary channel. -/
def kept (j : ChartIdx s) (t : Fin (A.width j)) : Submodule 𝔽 Z :=
  if A.aux j t = none then A.support j else ⊥

theorem kept_cost : (∑ j, ∑ t, card (A.kept j t)) ≤ C * card Z := by
  refine le_trans (le_of_eq ?_) A.cost
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : A.aux j t = none
  · simp only [kept, ite_eq_left h]
  · simp only [kept, ite_eq_right h]
    exact Fintype.card_unique

omit [Fintype Z] in
private theorem recover {H : Submodule 𝔽 Z} {x y : Z}
    (hx : x ∈ H) (hy : y ∈ H) (he : H.subtype.leftInverse x = H.subtype.leftInverse y) :
    x = y := by
  have h (z : Z) (hz : z ∈ H) : H.subtype.leftInverse z = ⟨z,hz⟩ :=
    LinearMap.leftInverse_apply_of_inj H.ker_subtype ⟨z,hz⟩
  rw [h x hx,h y hy] at he
  exact congrArg Subtype.val he

theorem keeps_word (j : ChartIdx s) (c : Yˣ) (t : Fin (A.width j))
    {x x' : I.X} {μ μ' : Y × Z} {g g' : I.G}
    (ha : I.align g x = I.align g' x') (hb : μ.1 = μ'.1)
    (hz : (A.kept j t).subtype.leftInverse μ.2 = (A.kept j t).subtype.leftInverse μ'.2)
    (ht : row (A.block I j c t) (x,μ) ≠ 0)
    (ht' : row (A.block I j c t) (x',μ') ≠ 0) : μ = μ' := by
  cases h : A.aux j t with
  | none =>
    have hs : A.kept j t = A.support j := ite_eq_left h
    exact Prod.ext hb (recover (by rw [hs]; exact A.block_supported I j c x μ ht)
      (by rw [hs]; exact A.block_supported I j c x' μ' ht') hz)
  | some k =>
    obtain ⟨i,hi,h₁⟩ := A.block_active I j c x μ ht
    obtain ⟨l,hl,h₂⟩ := A.block_active I j c x' μ' ht'
    refine (I.separate j c x x' μ μ' g g' hb ha ?_ ⟨i,hi⟩ ⟨l,hl⟩).2
    by_cases hγ : (localWord c μ).1 ∈ good
    · have hγ' : (localWord c μ').1 ∈ good := by
        simpa only [localWord,hb] using hγ
      obtain ⟨hu,he⟩ := A.auxiliary j t k h
      exact .inr ⟨k,hu,he i _ _ hγ h₁,he l _ _ hγ' h₂⟩
    · exact .inl hγ

variable {K : Type} [Field K] [Algebra 𝔽 K] [Fintype K] (L : A.LiftData I K)

theorem block_spectrum (hp : 0 < p) (j : ChartIdx s) (c : Yˣ) :
    HasSpectrum p (Fin L.count) (card K^2 * card Y * ∑ t, card (A.kept j t))
      (tableDiagonal p (A.block I j c)) := by
  let π (t : Fin (A.width j)) := (LinearMap.id (R := 𝔽) (M := K × K)).prodMap
    ((LinearMap.id (R := 𝔽) (M := Y)).prodMap (A.kept j t).subtype.leftInverse)
  have hd : card K^2 * card Y * ∑ t, card (A.kept j t) =
      ∑ t, card ((K × K) × (Y × A.kept j t)) := by
    simp only [card_prod, pow_two, Finset.mul_sum, mul_assoc]
  rw [hd]
  refine projected_spectrum hp (A.block I j c) L.J π L.injective ?_ ?_ ?_
  · intro t a f f' he
    exact L.first_injective a (congrArg (fun z ↦ z.1.1) he)
  · intro t a b f f' _ hf _ ht ht' he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg (fun z ↦ z.2.1) he
    have h₃ := congrArg (fun z ↦ z.2.2) he
    change (L.J a f).1 = (L.J b f').1 at h₁
    change (L.J a f).2.1 = (L.J b f').2.1 at h₂
    change (A.kept j t).subtype.leftInverse (L.J a f).2.2 =
      (A.kept j t).subtype.leftInverse (L.J b f').2.2 at h₃
    rw [L.literal, L.literal] at h₂ h₃
    refine Prod.ext h₁ ?_
    rw [L.literal, L.literal]
    exact A.keeps_word I j c t (L.collision a b f f' hf h₁).1 h₂ h₃ ht ht'
  · intro a b f f' hab hf _ he
    have h₁ := (L.collision a b f f' hf (congrArg Prod.fst he)).1
    have h₂ : f.2 = f'.2 := by rw [← L.literal a f, ← L.literal b f', he]
    have h := A.block_orthogonal I j c f.1 f'.1 f.2 _ _ (L.marker_ne hab hf he) h₁
    change tableGram p (A.block I j c) f (f'.1,f.2) = 0 at h
    rw [h₂] at h
    exact h

theorem spectrum (hp : 0 < p) :
    HasSpectrum p (Fin L.count)
      (card Yˣ * (card K^2 * card Y * ∑ j, ∑ t, card (A.kept j t))) (A.diagonal I) := by
  have h := HasSpectrum.sum fun j ↦ HasSpectrum.sum (A.block_spectrum I L hp j)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum] at h
  exact h

end Equilateral.Higher.Charts
