import Equilateral.LowerFrequency
import Equilateral.LowerRead
import Equilateral.LowerFields

/-!
# Realization of an orthogonal profile as a local chart

The tables here are ordinary scalar-valued functions on one binary space.
The theorem packages their exact diagonal, marker orthogonality, translated
tag support and dimension. The argument on the exceptional line uses the
positivity of the distance kernel on mass-zero measures.
-/

noncomputable section
open scoped Classical
open Finset

namespace Equilateral.Lower

variable {K I E W D C : Type} [AddCommGroup I] [Module Bit I] [AddCommGroup E] [Module Bit E]
  [Fintype K] [DecidableEq K] [Fintype I] [Fintype E] [Field W] [Field D]
  [Module Bit W] [Module Bit D] [Fintype W] [Fintype D] [CharP W 2] [CharP D 2]
  {m : ℕ} (A : Frame W D) (R : Profile K I E C)

namespace Frame

variable (e : W ≃ₗ[Bit] Pack K I E) (b : D ≃ₗ[Bit] Bits m) (τ : Label W)

/-- Reindex the physical scalar table so the tag word is a literal last coordinate. -/
def native (p : ℝ) (c : C) (x : Label (A.Split e)) : ℝ :=
  A.physical R e b τ p c (x.comp (A.splitFreq e).symm.toLinearMap)

theorem native_row (hτ : τ 1 = 1) (p : ℝ) (c : C) {u : W × W} (hu : u ≠ 0)
    (v : A.Rest e) (σ : Label I) (ζ : Tag E) :
    row (A.native R e b τ p c) ((u,(v,σ)),ζ) =
      ∑ y ∈ A.solutions b u v.2.1,
        A.extracted R e b τ p u v.1.val σ v.2.2.1 v.2.2.2 y ζ c := by
  unfold native
  rw [row_reindex (F' := A.Split e) (F := Freq W D I) (A.physical R e b τ p c) (A.splitFreq e), A.splitFreq_apply]
  exact A.physical_row R e b τ hτ p c hu _ _ _ _ _ _

variable [Fintype C] {p T : ℝ}

theorem native_zero (hτ : τ 1 = 1) (p : ℝ) (v : A.Rest e) (σ : Label I) (ζ : Tag E) :
    tableDiagonal p (A.native R e b τ p) (((0,0),(v,σ)),ζ) = 0 := by
  by_cases hz : ((((0,0),(v,σ)),ζ) : A.Split e) = 0
  · rw [hz, tableDiagonal_zero]
  have hf : A.assembleRaw e v σ ζ ≠ 0 := by
    intro h
    apply hz
    apply (A.splitFreq e).injective
    rw [LinearEquiv.map_zero]
    exact Prod.ext rfl h
  rw [tableDiagonal_ne_zero p _ hz, tableGram]
  refine sum_eq_zero fun c _ ↦ ?_
  unfold gram native
  rw [row_reindex (F' := A.Split e) (F := Freq W D I) (A.physical R e b τ p c) (A.splitFreq e), A.splitFreq_apply]
  have he := A.physical_zero R e b τ hτ p c hf
  change row (A.physical R e b τ p c) ((0,0), v.1.val + A.tagLabel e ζ, σ, v.2) = 0 at he
  rw [he]
  simp

theorem regular_gram (hτ : τ 1 = 1) (hp : 0 < p) (ho : R.Orthogonal p T)
    {a s : W} (hs : s ≠ 0) (v : A.Rest e) (σ σ' : Label I) (ζ : Tag E) :
    tableGram p (A.native R e b τ p) (((a,s),(v,σ)),ζ) (((a,s),(v,σ')),ζ) =
      if σ = σ' then (Fintype.card I : ℝ) * T else 0 := by
  have hu : (a,s) ≠ (0 : W × W) := fun h ↦ hs (congrArg Prod.snd h)
  obtain ⟨y, hy⟩ := A.solutions_singleton b (u := (a,s)) hs v.2.1
  simp only [tableGram, gram, A.native_row R e b τ hτ p _ hu, hy, sum_singleton]
  exact A.extracted_orthogonal R e b τ hp ho _ _ _ _ _ _ y _

theorem native_cap (hτ : τ 1 = 1) (hp : 0 < p) (hq : p < 2) (hT : 0 < T)
    (ho : R.Orthogonal p T) (f : A.Split e) :
    tableDiagonal p (A.native R e b τ p) f ≤ 4 * ((Fintype.card I : ℝ) * T) := by
  rcases f with ⟨⟨u,⟨v,σ⟩⟩,ζ⟩
  by_cases hu : u = 0
  · subst u
    change tableDiagonal p (A.native R e b τ p) (((0,0),(v,σ)),ζ) ≤ _
    rw [A.native_zero R e b τ hτ]
    positivity
  have hf : (((u,(v,σ)),ζ) : A.Split e) ≠ 0 := fun h ↦ hu (congrArg (fun z ↦ z.1.1) h)
  rw [tableDiagonal_ne_zero p _ hf]
  simp only [tableGram, gram, A.native_row R e b τ hτ p _ hu]
  refine two_branches hp hq (by positivity) _ (A.solutions_card b hu _)
    (fun y ↦ A.extracted R e b τ p u v.1.val σ v.2.2.1 v.2.2.2 y ζ)
    (fun _ _ ↦ A.extracted_mass R e b τ _ _ _ _ _ _ _ _ _) ?_
  intro y
  simpa using A.extracted_orthogonal R e b τ hp ho u v.1.val σ σ v.2.2.1 v.2.2.2 y ζ

omit [Fintype C] in
theorem native_support (hτ : τ 1 = 1) (p : ℝ) {a s : W} (hs : s ≠ 0) (v : A.Rest e) :
    ∃ β : Tag E, ∀ c σ ζ, row (A.native R e b τ p c) (((a,s),(v,σ)),ζ) ≠ 0 →
      R.Supported c (ζ + β) := by
  have hu : (a,s) ≠ (0 : W × W) := fun h ↦ hs (congrArg Prod.snd h)
  obtain ⟨y,hy⟩ := A.solutions_singleton b (u := (a,s)) hs v.2.1
  refine ⟨(A.wordDual e b τ (a,s) v.1.val v.2.2.1 v.2.2.2 y).2.2.1, ?_⟩
  intro c σ ζ hz
  rw [A.native_row R e b τ hτ p c hu, hy, sum_singleton] at hz
  rw [add_comm]
  exact A.extracted_support R e b τ _ _ _ _ _ _ _ _ _ hz

/-- Exact local chart obtained from a fixed basis and a coordinate packing. -/
def realize (hτ : τ 1 = 1) (hp : 0 < p) (hq : p < 2) (hT : 0 < T) (ho : R.Orthogonal p T) :
    LocalChart W (A.Rest e) (Label I) (Tag E) C p ((Fintype.card I : ℝ)*T) R.Supported where
  P := A.native R e b τ p
  at_zero := A.native_zero R e b τ hτ p
  regular := by
    intro a s v σ ζ hs
    have hf : ((((a,s),(v,σ)),ζ) : A.Split e) ≠ 0 := fun h ↦
      hs (congrArg (fun z ↦ z.1.1.2) h)
    rw [tableDiagonal_ne_zero p _ hf, A.regular_gram R e b τ hτ hp ho hs, ite_eq_left rfl]
  cap := A.native_cap R e b τ hτ hp hq hT ho
  orthogonal := by
    intro a s v σ σ' ζ hs hne
    rw [A.regular_gram R e b τ hτ hp ho hs, ite_eq_right hne]
  support := fun _ _ v hs ↦ A.native_support R e b τ hτ p hs v

end Frame

include A in
/-- No loss in the number of binary coordinates is needed to pack the words. -/
theorem profile_chart [Fintype C] {p T : ℝ} (hp : 1 ≤ p) (hq : p < 2)
    (hT : 0 < T) (ho : R.Orthogonal p T)
    (hc : Fintype.card W = Fintype.card I ^ 2 * Fintype.card (Tag E)^2 * 4^Fintype.card K) :
    ∃ (R₀ : Type) (_ : AddCommGroup R₀) (_ : Module Bit R₀) (_ : Fintype R₀),
      Fintype.card R₀ * Fintype.card (Tag E) = Fintype.card D ^ 14 ∧
      ∃ T₀ : ℝ, 0 < T₀ ∧ Nonempty (LocalChart W R₀ (Label I) (Tag E) C p T₀ R.Supported) := by
  have he : Module.finrank Bit W = Module.finrank Bit (Pack K I E) := by
    apply Nat.pow_right_injective (by decide : 1 < 2)
    have hcard : Fintype.card W = Fintype.card (Pack K I E) := hc.trans Pack.card.symm
    conv_lhs at hcard => rw [Module.card_eq_pow_finrank (K := Bit), ZMod.card]
    conv_rhs at hcard => rw [Module.card_eq_pow_finrank (K := Bit), ZMod.card]
    exact hcard
  let e := LinearEquiv.ofFinrankEq W (Pack K I E) he
  obtain ⟨m, ⟨b⟩⟩ := exists_bits (D := D)
  obtain ⟨τ,hτ⟩ := exists_tau (W := W)
  exact ⟨A.Rest e, inferInstance, inferInstance, inferInstance, A.card_rest e,
    (Fintype.card I : ℝ)*T, by positivity,
    ⟨A.realize R e b τ hτ (zero_lt_one.trans_le hp) hq hT ho⟩⟩

end Equilateral.Lower
