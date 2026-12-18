import Equilateral.HigherFamily

/-!
# Pairings across marker copies

On an ordinary chart the micro rows are orthogonal across stages. Their
diagonal weights cancel the digit densities in the isolator. In a failed
class two nonzero rows would instead recover the same marker, so distinct
markers have zero mixed pairing in that case as well.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Higher.Charts
local notation "𝔽" => ZMod 2

private theorem weighted_orthogonal {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {p : ℝ} (v : ι → κ → Atom) (d : ι → ℝ)
    (ho : ∀ i k, (∑ t, Q p (v i t) (v k t)) = if i = k then d i else 0)
    (a b : ι → ℝ) :
    (∑ t, Q p (∑ i, a i • v i t) (∑ k, b k • v k t)) =
      ∑ i, a i * b i * d i := by
  have expand (t : κ) :
      Q p (∑ i, a i • v i t) (∑ k, b k • v k t) =
      ∑ i, ∑ k, a i * b k * Q p (v i t) (v k t) := by
    rw [Q_sum_left]
    refine sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Q_smul_left, map_smul, smul_eq_mul, mul_assoc]
  simp_rw [expand]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, ho]
  simp [mul_ite]

variable {Y Z : Type} [Field Y] [Algebra 𝔽 Y] [Fintype Y]
    [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z]
    {s C M : ℕ} {p E R : ℝ} {good : Finset Y}
    (A : Charts p E R C s good Z) (I : Isolator p R M good A.toSchedule)

theorem block_expand (j : ChartIdx s) (c : Yˣ) (x : I.X) (μ : Y × Z) (t : Fin (A.width j)) :
    row (A.block I j c t) (x,μ) =
      ∑ i, I.w j c x μ i • dilate (R ^ i.val) (row (A.table j i t) (localWord c μ)) :=
  I.expand j c _ x μ

theorem block_active (j : ChartIdx s) (c : Yˣ) (x : I.X) (μ : Y × Z) {t : Fin (A.width j)}
    (ht : row (A.block I j c t) (x,μ) ≠ 0) :
    ∃ i, I.w j c x μ i ≠ 0 ∧ row (A.table j i t) (localWord c μ) ≠ 0 := by
  by_contra! h
  apply ht
  rw [A.block_expand]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : I.w j c x μ i = 0
  · rw [hi,zero_smul]
  · rw [h i hi,map_zero,smul_zero]

theorem block_supported (j : ChartIdx s) (c : Yˣ) (x : I.X) (μ : Y × Z)
    {t : Fin (A.width j)} (ht : row (A.block I j c t) (x,μ) ≠ 0) :
    μ.2 ∈ A.support j := by
  obtain ⟨i,_,hi⟩ := A.block_active I j c x μ ht
  exact A.supported j i t _ _ hi

/-- Ordinary mixed coefficients only see the common scalar factor. -/
theorem block_regular (j : ChartIdx s) (c : Yˣ) (x x' : I.X) (μ : Y × Z) (g g' : I.G)
    (hγ : (localWord c μ).1 ∈ good) (ho : A.toSchedule.ordinary j μ.2)
    (he : I.align g x = I.align g' x') :
    tableGram p (A.block I j c) (x,μ) (x',μ) = if g = g' then I.T * E else 0 := by
  unfold tableGram gram
  simp_rw [A.block_expand]
  have h := A.orthogonal j (localWord c μ).1 μ.2 hγ ho
  rw [weighted_orthogonal
    (fun i t => dilate (R ^ i.val) (row (A.table j i t) (localWord c μ)))
    (fun i => (R ^ p)^i.val * E) h]
  simp_rw [← mul_assoc _ _ E, ← sum_mul, I.regular j c x x' μ g g' hγ ho he]
  simp [ite_mul]

/-- A failed test separates distinct markers on aligned nonzero rows. -/
theorem block_orthogonal (j : ChartIdx s) (c : Yˣ) (x x' : I.X)
    (μ : Y × Z) (g g' : I.G) (hne : g ≠ g') (he : I.align g x = I.align g' x') :
    tableGram p (A.block I j c) (x,μ) (x',μ) = 0 := by
  by_cases h : (localWord c μ).1 ∈ good ∧ A.toSchedule.ordinary j μ.2
  · rw [A.block_regular I j c x x' μ g g' h.1 h.2 he, ite_eq_right hne]
  unfold tableGram gram
  refine sum_eq_zero fun t _ => ?_
  by_cases ht : row (A.block I j c t) (x,μ) = 0
  · rw [ht,map_zero,LinearMap.zero_apply]
  by_cases ht' : row (A.block I j c t) (x',μ) = 0
  · rw [ht',map_zero]
  have hsep : (localWord c μ).1 ∉ good ∨
      ∃ k, upper j k ∧ A.test k μ.2 = 0 ∧ A.test k μ.2 = 0 := by
    by_cases hγ : (localWord c μ).1 ∈ good
    · right
      by_contra! hh
      apply h
      exact ⟨hγ,A.block_supported I j c x μ ht,fun k hk hk' => hh k hk hk' hk'⟩
    · exact .inl hγ
  obtain ⟨i,hi,_⟩ := A.block_active I j c x μ ht
  obtain ⟨l,hl,_⟩ := A.block_active I j c x' μ ht'
  exact (hne (I.separate j c x x' μ μ g g' rfl he hsep ⟨i,hi⟩ ⟨l,hl⟩).1).elim

end Equilateral.Higher.Charts
