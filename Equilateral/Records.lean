import Equilateral.Lift

/-!
# The two record families

The padding and the multiplier are counted separately. The basic family
carries an arbitrary affine reindexing. The conditional family also recovers
a prescribed word if the designated part of the aligned frequency is zero.
-/

noncomputable section
open scoped Classical
open Fintype

namespace Equilateral.FieldLift
local notation "𝔽" => ZMod 2

variable {X Z M : Type} [AddCommGroup X] [Module 𝔽 X] [Fintype X]
  [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z]
  [AddCommGroup M] [Module 𝔽 M] [Fintype M]
  {K : Type} [Field K] [Algebra 𝔽 K] [Fintype K]
  {U G A : Type} [Fintype G] [Fintype U]

/-- The sole counting loss, other than the fraction of ordered bases, comes
from the forbidden zero field multiplier. -/
private lemma capacity {g m u x k w : ℕ} (hm : k = m * w) (hk : 1 < k)
    (hl : g * m ≤ 4 * (u * x)) (hu : u * x ≤ g * m) :
    g * k ^ 2 ≤ 8 * (u * (w * (k-1)) * x) ∧ u * (w * (k-1)) * x ≤ g * k ^ 2 := by
  constructor
  · have hkk : k ≤ 2 * (k-1) := by omega
    calc
      g * k ^ 2 = g * (m * w) * k := by rw [← hm]; ring
      _ = (g * m) * (w * k) := by ring
      _ ≤ (4 * (u * x)) * (w * (2 * (k-1))) := by gcongr
      _ = 8 * (u * (w * (k-1)) * x) := by ring
  · calc
      u * (w * (k-1)) * x = (u*x) * (w * (k-1)) := by ring
      _ ≤ (g * m) * (w * k) := Nat.mul_le_mul hu (Nat.mul_le_mul_left w (Nat.sub_le _ _))
      _ = g * k ^ 2 := by rw [hm]; ring

/-- General coded family. Here `u` includes the marker and the optional ordered basis. -/
theorem pack (K : Type) [Field K] [Algebra 𝔽 K] [Fintype K]
    (align : G → X → A) (extra : A → G → G → Z → Z → Prop)
    (marker : U → G) (m : U → (X × Z) →ᵃ[𝔽] M)
    (decode : ∀ u v x y, m u x = m v y →
      align (marker u) x.1 = align (marker v) y.1 ∧
      extra (align (marker u) x.1) (marker u) (marker v) x.2 y.2 ∧
      (marker u = marker v → x.2 = y.2 → u = v ∧ x = y))
    (hd : Module.finrank 𝔽 M + Module.finrank 𝔽 Z ≤ Module.finrank 𝔽 K)
    (hl : card G * card M ≤ 4 * (card U * card X))
    (hu : card U * card X ≤ card G * card M) :
    Nonempty (FieldLift X Z K G A align extra) := by
  obtain ⟨R, hR, hR', hR'', ⟨e⟩⟩ := Lift.paddingEquiv M Z K hd
  let I := U × (Z × R) × Kˣ
  let f : Fin (card I) ≃ I := (Fintype.equivFin I).symm
  let J (i : Fin (card I)) := Lift.J e (m (f i).1) (f i).2.1 (f i).2.2
  have hinj (i) : Function.Injective (fun x ↦ (J i x).1.1) :=
    Lift.first_injective e _ _ _ (fun x y he hz ↦ ((decode _ _ _ _ he).2.2 rfl hz).2)
  have he : card K = card M * card (Z × R) := by
    simpa only [Fintype.card_prod] using (card_congr e.toEquiv).symm
  have hc : card I = card U * (card (Z × R) * (card K-1)) := by
    simp only [I, Fintype.card_prod, Fintype.card_units]
  have hb := capacity he Fintype.one_lt_card hl hu
  refine ⟨⟨card I, fun i ↦ marker (f i).1, J, fun _ _ ↦ rfl, hinj, ?_,
    by rw [hc]; exact hb.1, by rw [hc]; exact hb.2⟩⟩
  intro i j x y hx hxy
  have hn : (J i x).1.1 ≠ 0 := by
    intro h
    apply hx
    apply hinj i
    change (J i x).1.1 = (J i 0).1.1
    rw [map_zero]
    exact h
  have hm := (Lift.decode hn hxy).1
  obtain ⟨h₁, h₂, h₃⟩ := decode _ _ _ _ hm
  refine ⟨h₁, h₂, fun hg hz ↦ ?_⟩
  obtain ⟨huv, rfl⟩ := h₃ hg hz
  change (Lift.J e (m (f i).1) (f i).2.1 (f i).2.2 x).1 =
    (Lift.J e (m (f j).1) (f j).2.1 (f j).2.2 x).1 at hxy
  rw [← huv] at hxy
  obtain ⟨hp, hs⟩ := Lift.recover_index hn hxy
  exact ⟨f.injective (Prod.ext huv (Prod.ext hp hs)), rfl⟩

/-- The family without a test, used for the upper exponent intervals. -/
theorem ordinary (K Z : Type) [Field K] [Algebra 𝔽 K] [Fintype K]
    [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z]
    (y : G → X ≃ᵃ[𝔽] X) (hd : Module.finrank 𝔽 X + Module.finrank 𝔽 Z ≤ Module.finrank 𝔽 K) :
    Nonempty (FieldLift X Z K G X (fun g x ↦ y g x) (fun _ _ _ _ _ ↦ True)) := by
  let m (g : G) : (X × Z) →ᵃ[𝔽] X :=
    (y g).toAffineMap.comp AffineMap.fst
  refine pack K _ _ (id : G → G) m ?_ hd (by omega) le_rfl
  intro g g' x x' he
  refine ⟨he, trivial, fun hg hz ↦ ⟨hg, ?_⟩⟩
  change g = g' at hg
  subst g'
  exact Prod.ext ((y g).injective he) hz

section Conditional

variable {F Y : Type} [Field F] [Algebra 𝔽 F] [Fintype F]
  [AddCommGroup Y] [Module 𝔽 Y] [Fintype Y]

/-- Linear size of the extra message when `d²` is within the bit budget. -/
abbrev Message (Y F : Type) [Field F] [Algebra 𝔽 F] :=
  Y × (Fin (Module.finrank 𝔽 F) → F) × F

def message (y : X ≃ᵃ[𝔽] (Y × F)) (t : Z →ᵃ[𝔽] F) (u : BasisWord F) :
    (X × Z) →ᵃ[𝔽] Message Y F where
  toFun x := ((y x.1).1, middle (y x.1).2 u, t x.2 + checksum u)
  linear :=
    let a := y.linear.toLinearMap.comp (LinearMap.fst 𝔽 X Z)
    let b := (LinearMap.snd 𝔽 Y F).comp a
    ((LinearMap.fst 𝔽 Y F).comp a).prod
      ((LinearMap.pi (fun j ↦ (LinearMap.mul 𝔽 F (u.val j)).comp b)).prod
        (t.linear.comp (LinearMap.snd 𝔽 X Z)))
  map_vadd' x v := by
    have hy : y (v.1 + x.1) = y.linear v.1 + y x.1 := y.map_vadd x.1 v.1
    have ht : t (v.2 + x.2) = t.linear v.2 + t x.2 := t.map_vadd x.2 v.2
    simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, hy, ht,
      LinearMap.prod_apply]
    refine Prod.ext rfl (Prod.ext ?_ (add_assoc _ _ _))
    funext j
    simp [middle]
    ring

/-- Conditional recovery and its uniform constants. -/
theorem conditional (K : Type) [Field K] [Algebra 𝔽 K] [Fintype K]
    (y : G → X ≃ᵃ[𝔽] (Y × F)) (t : G → Z →ᵃ[𝔽] F)
    (hd : Module.finrank 𝔽 X + Module.finrank 𝔽 Z + (Module.finrank 𝔽 F)^2 ≤
      Module.finrank 𝔽 K)
    [Nonempty G] :
    Nonempty (FieldLift X Z K G (Y × F) (fun g x ↦ y g x)
      (fun a g g' z z' ↦ a.2 = 0 → t g z = t g' z')) := by
  let g₀ : G := Classical.arbitrary _
  have hx : card X = card Y * card F := by
    simpa only [Fintype.card_prod] using card_congr (y g₀).toEquiv
  have hx' : Module.finrank 𝔽 X = Module.finrank 𝔽 Y + Module.finrank 𝔽 F := by
    simpa only [Module.finrank_prod] using (y g₀).linear.finrank_eq
  have hM : card (Message Y F) = card Y * (card F ^ Module.finrank 𝔽 F * card F) := by
    simp [Message]
  have hbc : card F ^ Module.finrank 𝔽 F ≤ 4 * card (BasisWord F) := by
    simpa only [Nat.card_eq_fintype_card] using basisWord_card F
  have hbu : card (BasisWord F) ≤ card F ^ Module.finrank 𝔽 F := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective
      (fun u : BasisWord F ↦ u.val) Subtype.val_injective
  let m (i : G × BasisWord F) := message (y i.1) (t i.1) i.2
  refine pack K _ _ Prod.fst m ?_ ?_ ?_ ?_
  · rintro ⟨g,u⟩ ⟨g',u'⟩ x x' he
    change ((y g x.1).1, middle (y g x.1).2 u, t g x.2 + checksum u) =
      ((y g' x'.1).1, middle (y g' x'.1).2 u', t g' x'.2 + checksum u') at he
    obtain ⟨h₁, h₂, h₃⟩ := (Prod.mk.inj he).imp_right Prod.mk.inj
    have hy : y g x.1 = y g' x'.1 := Prod.ext h₁ (middle_decode h₂)
    refine ⟨hy, ?_, ?_⟩
    · intro hz
      change (y g x.1).2 = 0 at hz
      rw [← hy, hz] at h₂
      rw [middle_zero_injective h₂] at h₃
      exact add_right_cancel h₃
    · intro hg hz
      change g = g' at hg
      subst g'
      have hxx : x = x' := Prod.ext ((y g).injective hy) hz
      subst x'
      exact ⟨Prod.ext rfl (middle_checksum_injective h₂ (add_left_cancel h₃)), rfl⟩
  · simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← sq]
    omega
  · rw [hM, hx, Fintype.card_prod]
    calc
      _ ≤ card G * (card Y * ((4 * card (BasisWord F)) * card F)) := by gcongr
      _ = _ := by ring
  · rw [hM, hx, Fintype.card_prod]
    calc
      _ ≤ (card G * (card F ^ Module.finrank 𝔽 F)) * (card Y * card F) := by gcongr
      _ = _ := by ring

end Conditional
end Equilateral.FieldLift
