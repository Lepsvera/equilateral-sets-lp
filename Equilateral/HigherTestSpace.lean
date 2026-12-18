import Equilateral.HigherIsolation
import Equilateral.BasisCode

/-!
# Words and common failed tests for the stage isolator

The inner binary field holds a marker and a native micro word. The
outer one holds an inner field element and a marker frequency. We only
multiply in the inner field when encoding a stage. This keeps the slot
for the marker frequency disjoint from the stage code.
-/

noncomputable section
open scoped Classical
namespace Equilateral.Higher.Isolation
local notation "𝔽" => ZMod 2

abbrev Marker (s : ℕ) := Fin s → 𝔽
abbrev MarkerFreq (s : ℕ) := Label (Marker s)
abbrev Test (s : ℕ) (Y : Type) := Y ⊕ Slot s

@[simp] theorem marker_card (s : ℕ) : Fintype.card (Marker s) = 2^s := by
  simp [Marker, ZMod.card]

@[simp] theorem markerFreq_card (s : ℕ) : Fintype.card (MarkerFreq s) = 2^s :=
  (card_label _).trans (marker_card s)

theorem marker_bits (s : ℕ) : bits (Marker s) = s := bits_from_card (marker_card s)
theorem markerFreq_bits (s : ℕ) : bits (MarkerFreq s) = s := bits_from_card (markerFreq_card s)

def stage (s : ℕ) : Stage s ≃ Marker s := Fintype.equivOfCardEq (by simp [Stage])

/-- Two choices of linear coordinates for the inner and outer fields. -/
structure Room (s : ℕ) (Y Z B L : Type) [Field Y] [Algebra 𝔽 Y]
    [AddCommGroup Z] [Module 𝔽 Z] [Field B] [Algebra 𝔽 B] [Field L] [Algebra 𝔽 L] where
  lo : (Marker s × (Y × Z)) ≃ₗ[𝔽] B
  hi : (B × MarkerFreq s) ≃ₗ[𝔽] L

variable {s : ℕ} {Y Z B L : Type} [Field Y] [Algebra 𝔽 Y] [AddCommGroup Z] [Module 𝔽 Z]
  [Field B] [Algebra 𝔽 B] [Field L] [Algebra 𝔽 L]

namespace Room

variable (A : Room s Y Z B L)

def raw (μ : Y × Z) : B := A.lo (0, μ)

def ins (μ : Y × Z) : L := A.hi (A.raw μ, 0)

def key (i : Stage s) (μ : Y × Z) : L := A.hi (A.lo (stage s i, 0) * A.raw μ, 0)

def stamp (g : MarkerFreq s) : L := A.hi (0, g)

@[simp] theorem raw_zero : A.raw 0 = 0 := map_zero _

@[simp] theorem ins_zero : A.ins 0 = 0 := by
  rw [ins, raw_zero]
  exact map_zero _

@[simp] theorem key_zero (i : Stage s) : A.key i 0 = 0 := by
  rw [key, raw_zero, mul_zero]
  exact map_zero _

theorem raw_add (μ ν : Y × Z) : A.raw (μ+ν) = A.raw μ + A.raw ν := by
  rw [raw, raw, raw, ← map_add]; simp

theorem ins_add (μ ν : Y × Z) : A.ins (μ+ν) = A.ins μ + A.ins ν := by
  rw [ins, ins, ins, ← map_add, raw_add]; simp

theorem key_add (i : Stage s) (μ ν : Y × Z) : A.key i (μ+ν) = A.key i μ + A.key i ν := by
  rw [key, key, key, ← map_add, raw_add, mul_add]; simp

theorem raw_injective : Function.Injective A.raw := by
  intro μ ν h
  exact congrArg Prod.snd (A.lo.injective h)

theorem ins_injective : Function.Injective A.ins := by
  intro μ ν h
  exact A.raw_injective (congrArg Prod.fst (A.hi.injective h))

@[simp] theorem ins_eq_zero (μ : Y × Z) : A.ins μ = 0 ↔ μ = 0 := by
  rw [← A.ins_zero, A.ins_injective.eq_iff]

theorem key_injective {μ : Y × Z} (hμ : μ ≠ 0) :
    Function.Injective (fun i ↦ A.key i μ) := by
  have hr : A.raw μ ≠ 0 := fun h ↦ hμ (A.raw_injective (h.trans A.raw_zero.symm))
  intro i k h
  have he := mul_right_cancel₀ hr (congrArg Prod.fst (A.hi.injective h))
  exact (stage s).injective (congrArg Prod.fst (A.lo.injective he))

theorem recover_marker {g g' : MarkerFreq s} {i i' : Stage s} {μ μ' : Y × Z}
    (h : A.key i μ + A.stamp g = A.key i' μ' + A.stamp g') : g = g' := by
  unfold key stamp at h
  rw [← map_add, ← map_add] at h
  simpa using congrArg Prod.snd (A.hi.injective h)

end Room

variable [Fintype Y] (D : Schedule s Z) (good : Finset Y) (j : ChartIdx s)

/-- The values of a test before embedding into the outer field. -/
def testWord (c : Yˣ) (μ : Y × Z) : Test s Y → Y × Z
  | .inl b => (if (c:Y)*b ∈ good then μ.1 else basisMap b μ.1, 0)
  | .inr k => if upper j k then (0,D.test k μ.2) else (μ.1,0)

theorem testWord_add (c : Yˣ) (μ ν : Y × Z) (k : Test s Y) :
    testWord D good j c (μ+ν) k = testWord D good j c μ k + testWord D good j c ν k := by
  cases k with
  | inl b => by_cases h : (c:Y)*b ∈ good <;> simp [testWord, h, -basisMap_apply]
  | inr k => by_cases h : upper j k <;> simp [testWord, h]

/-- The subset of failed tests depends on the multiplier only through
membership of its local core frequency in the regular class. -/
def fails (μ : Y × Z) (regular : Prop) : Test s Y → Prop
  | .inl b => μ.1 = 0 ∨ (μ.1 = b ∧ ¬ regular)
  | .inr k => if upper j k then D.test k μ.2 = 0 else μ.1 = 0

theorem basisMap_zero_iff (b x : Y) : basisMap b x = 0 ↔ x = 0 ∨ x = b := by
  let : CharP Y 2 := charP_of_injective_algebraMap' 𝔽 2
  rw [basisMap_apply, sq, ← add_mul, mul_eq_zero, CharTwo.add_eq_zero, or_comm]

theorem testWord_zero_iff {μ : Y × Z} {c : Yˣ} {regular : Prop}
    (h : (localWord c μ).1 ∈ good ↔ regular) (k : Test s Y) :
    testWord D good j c μ k = 0 ↔ fails D j μ regular k := by
  change (c:Y)*μ.1 ∈ good ↔ regular at h
  cases k with
  | inl b =>
    by_cases he : μ.1 = b
    · subst b
      by_cases hr : regular <;> simp [testWord, fails, h, hr, basisMap_zero_iff, -basisMap_apply]
    · by_cases hb : (c:Y)*b ∈ good <;> simp [testWord, fails, hb, basisMap_zero_iff, he, -basisMap_apply]
  | inr k => by_cases hk : upper j k <;> simp [testWord, fails, hk]

omit [Fintype Y] [Algebra 𝔽 Y] in
theorem fails_exists {μ : Y × Z} {regular : Prop} (hs : μ.2 ∈ D.support j)
    (hf : ¬ regular ∨ ¬ D.ordinary j μ.2) : ∃ k, fails D j μ regular k := by
  rcases hf with hr | ho
  · exact ⟨.inl μ.1, Or.inr ⟨rfl,hr⟩⟩
  have h : ¬ ∀ k, upper j k → D.test k μ.2 ≠ 0 := fun h ↦ ho ⟨hs,h⟩
  push Not at h
  obtain ⟨k,hk,h⟩ := h
  exact ⟨.inr k, by simp [fails, hk, h]⟩

omit [Algebra 𝔽 Y] [AddCommGroup Z] [Module 𝔽 Z] [Fintype Y] in
theorem core_ne_zero {μ : Y × Z} {c : Yˣ} (hg : 0 ∉ good)
    (h : (localWord c μ).1 ∈ good) : μ.1 ≠ 0 := by
  intro he
  simp [localWord, he, hg] at h

theorem passing {μ : Y × Z} {c : Yˣ} (hg : 0 ∉ good)
    (h : (localWord c μ).1 ∈ good) (ho : D.ordinary j μ.2) (k : Test s Y) :
    testWord D good j c μ k ≠ 0 := by
  rw [Ne, testWord_zero_iff D good j (iff_true_intro h)]
  have hβ := core_ne_zero good hg h
  cases k with
  | inl b => simp [fails, hβ]
  | inr k =>
    by_cases hk : upper j k
    · simp [fails, hk, ho.2 k hk]
    · simp [fails, hk, hβ]

theorem common_failure {μ μ' : Y × Z} {c : Yˣ} (hβ : μ.1 = μ'.1)
    (h : (localWord c μ).1 ∉ good ∨
      ∃ k, upper j k ∧ D.test k μ.2 = 0 ∧ D.test k μ'.2 = 0) :
    ∃ k, testWord D good j c μ k = 0 ∧ testWord D good j c μ' k = 0 := by
  rcases h with h | ⟨k,hk,h,h'⟩
  · change (c:Y)*μ.1 ∉ good at h
    exact ⟨.inl μ.1, by simp [testWord, h, basisMap_zero_iff, -basisMap_apply],
      by simp [testWord, h, basisMap_zero_iff, hβ.symm, -basisMap_apply]⟩
  · exact ⟨.inr k, by simp [testWord, hk, h], by simp [testWord, hk, h']⟩

end Equilateral.Higher.Isolation
