import Equilateral.LowerBranch
import Equilateral.LowerNormalize

/-!
# From a profile to a channel packet

The scalar sum on a branch agrees with the abstract profile up to an explicit
gain and signs. Normalizing the gain once per channel implements the prescribed
Gram matrix in physical coordinates.
-/

noncomputable section
open scoped Classical symmDiff
open Finset

namespace Equilateral.Lower

variable {K I E W D C : Type} [AddCommGroup I] [Module Bit I] [AddCommGroup E] [Module Bit E]
  [Fintype K] [DecidableEq K] [Fintype I] [Fintype E] [Field W] [Field D]
  [Module Bit W] [Module Bit D] {m : ℕ} (R : Profile K I E C)

namespace Profile

/-- Aperture gains have already been included in the profile. The other
factors are common to all stages of a single channel. -/
def factor (c : C) : ℝ :=
  (Fintype.card I : ℝ) * tagGain E (R.lookup c) / R.gain c

omit [Fintype K] [DecidableEq K] in
theorem factor_pos (c : C) : 0 < R.factor c := by
  unfold factor tagGain
  have h := R.gain_pos c
  split <;> positivity

end Profile

namespace Frame

variable (A : Frame W D) (e : W ≃ₗ[Bit] Pack K I E) (b : D ≃ₗ[Bit] Bits m) (τ : Label W)

/-- The sign shared by every channel at a fixed stage. -/
def stageSign (u : W × W) (η : Label (Space D)) (t : Label D)
    (r : D) (y : Space D) (i : I) : ℝ :=
  Aperture.sign (A.wordDual e b τ u η t r y).1 (R.S i) * chi i (A.errorMarker e (A.e u) r)

/-- The sign that is constant in the stage and the marker. -/
def channelSign (u : W × W) (η : Label (Space D)) (t : Label D)
    (r : D) (y : Space D) (ζ : Tag E) (c : C) : ℝ :=
  let l := A.wordDual e b τ u η t r y
  walshSign (A.phaseConstant e b τ u η t r y ζ (R.lookup c) (R.b c)) *
    Aperture.sign l.1 (R.Z c) * walshSign (chirp l.2.1) *
    tagSign (R.lookup c) (l.2.2.1 + ζ) l.2.2.2

/-- The remaining marker phase is constant across both stages and channels. -/
def markerSign (y : Space D) (σ : Label I) : ℝ := chi (A.decode e y).2.1.1 σ

omit [DecidableEq K] in
theorem stageSign_sq (u : W × W) (η : Label (Space D)) (t : Label D)
    (r : D) (y : Space D) (i : I) :
    A.stageSign R e b τ u η t r y i * A.stageSign R e b τ u η t r y i = 1 := by
  rw [stageSign, mul_mul_mul_comm, Aperture.sign_mul_self, chi_mul_self, one_mul]

omit [DecidableEq K] in
theorem channelSign_sq (u : W × W) (η : Label (Space D)) (t : Label D)
    (r : D) (y : Space D) (ζ : Tag E) (c : C) :
    A.channelSign R e b τ u η t r y ζ c * A.channelSign R e b τ u η t r y ζ c = 1 := by
  simp only [channelSign, tagSign]
  rw [mul_mul_mul_comm, sign_sq, mul_one, mul_mul_mul_comm, sign_sq, mul_one,
    mul_mul_mul_comm, sign_sq, Aperture.sign_mul_self, one_mul]

omit [DecidableEq K] [Fintype K] [Fintype I] [Fintype E] in
theorem markerSign_sq (y : Space D) (σ : Label I) :
    A.markerSign e y σ * A.markerSign e y σ = 1 := chi_mul_self _ _

/-- Stage masks are modified by a fixed set in each channel. -/
def mask (c : C) (i : I) : Finset K := R.S i ∆ R.Z c

variable [Fintype W]

def rawBranch (u : W × W) (η : Label (Space D)) (σ : Label I)
    (t : Label D) (r : D) (y : Space D) (ζ : Tag E) (c : C) : Atom :=
  A.branch b τ u (η + A.tagLabel e ζ) σ t r (A.selector (R.lookup c)) (A.inputs e (R.b c))
    (A.amplitude e (R.lookup c) (mask R c) (R.P c)) y

theorem rawBranch_eq (u : W × W) (η : Label (Space D)) (σ : Label I)
    (t : Label D) (r : D) (y : Space D) (ζ : Tag E) (c : C) :
    A.rawBranch R e b τ u η σ t r y ζ c = R.factor c •
    ((A.markerSign e y σ * A.channelSign R e b τ u η t r y ζ c) •
      ∑ i, (A.stageSign R e b τ u η t r y i * chi i σ) •
        R.v ((A.wordDual e b τ u η t r y).2.2.1 + ζ) i c) := by
  rw [rawBranch, A.branch_reindex, smul_sum, smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mask, Pack.core_sum, Profile.v]
  simp only [smul_smul, markerSign, channelSign, stageSign, Profile.factor]
  congr 1
  have h := (R.gain_pos c).ne'
  field_simp

variable [Fintype D]

/-- Gain relative to the normalized Walsh transform. -/
def frequencyGain (W D : Type) [Field W] [Field D] [Module Bit D]
    [Fintype W] [Fintype D] (c : C) : ℝ :=
  normalizer W D I * R.factor c

omit [DecidableEq K] [Fintype K] [Module Bit W] in
theorem frequencyGain_pos (c : C) : 0 < frequencyGain R W D c := by
  unfold frequencyGain normalizer
  have h := R.factor_pos c
  positivity

/-- The canonical extracted packet, before summing over solutions. -/
def extracted (p : ℝ) (u : W × W) (η : Label (Space D)) (σ : Label I)
    (t : Label D) (r : D) (y : Space D) (ζ : Tag E) : C → Atom :=
  R.packet p (frequencyGain R W D) (A.stageSign R e b τ u η t r y)
    (A.channelSign R e b τ u η t r y ζ) (A.markerSign e y)
    ((A.wordDual e b τ u η t r y).2.2.1 + ζ) σ

theorem extracted_mass (p : ℝ) (u : W × W) (η : Label (Space D)) (σ : Label I)
    (t : Label D) (r : D) (y : Space D) (ζ : Tag E) (c : C) :
    mass (A.extracted R e b τ p u η σ t r y ζ c) = 0 := R.packet_mass _ _ _ _ _ _ _ _

theorem extracted_orthogonal [Fintype C] {p T : ℝ} (hp : 0 < p) (ho : R.Orthogonal p T)
    (u : W × W) (η : Label (Space D)) (σ σ' : Label I)
    (t : Label D) (r : D) (y : Space D) (ζ : Tag E) :
    (∑ c, Q p (A.extracted R e b τ p u η σ t r y ζ c)
      (A.extracted R e b τ p u η σ' t r y ζ c)) =
      if σ = σ' then (Fintype.card I : ℝ) * T else 0 :=
  R.packet_orthogonal hp ho _ _ _ _ (frequencyGain_pos R (W := W) (D := D))
    (A.stageSign_sq R e b τ _ _ _ _ _) (A.channelSign_sq R e b τ _ _ _ _ _ _)
    (A.markerSign_sq e y) _ _ _

theorem extracted_support (p : ℝ) (u : W × W) (η : Label (Space D)) (σ : Label I)
    (t : Label D) (r : D) (y : Space D) (ζ : Tag E) (c : C)
    (h : A.extracted R e b τ p u η σ t r y ζ c ≠ 0) :
    R.Supported c ((A.wordDual e b τ u η t r y).2.2.1 + ζ) :=
  R.packet_support _ _ _ _ _ _ _ _ h

variable [CharP W 2] [CharP D 2]

/-- The assignment in one channel, scaled once at the scalar level. -/
def physical (p : ℝ) (c : C) (v : Label (Freq W D I)) : ℝ :=
  rescale p (frequencyGain R W D c) *
    A.table b τ (A.selector (R.lookup c)) (A.inputs e (R.b c))
      (A.amplitude e (R.lookup c) (mask R c) (R.P c)) v

theorem physical_zero (hτ : τ 1 = 1) (p : ℝ) (c : C) {f : Raw D I} (hf : f ≠ 0) :
    row (A.physical R e b τ p c) (0,f) = 0 := by
  obtain ⟨v,hv⟩ := A.amplitude_histogram e (R.lookup c) (mask R c) (R.P c)
  unfold physical
  rw [row_mul, A.table_zero_macro b τ hτ _ _ _ v hv hf, map_zero]

theorem physical_row (hτ : τ 1 = 1) (p : ℝ) (c : C) {u : W × W} (hu : u ≠ 0)
    (η : Label (Space D)) (σ : Label I) (ξ : Space D) (t : Label D) (r : D) (ζ : Tag E) :
    row (A.physical R e b τ p c) (u,η + A.tagLabel e ζ,σ,ξ,t,r) =
      ∑ y ∈ A.solutions b u ξ, A.extracted R e b τ p u η σ t r y ζ c := by
  unfold physical
  rw [row_mul, A.table_row b τ hτ hu _ _ _ _ _ (A.selector_ne_zero _), smul_sum, map_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  change dilate _ (normalizer W D I • A.rawBranch R e b τ u η σ t r y ζ c) = _
  rw [A.rawBranch_eq, smul_smul, map_smul, extracted, Profile.packet, normalize_apply]
  rfl

end Frame

end Equilateral.Lower
