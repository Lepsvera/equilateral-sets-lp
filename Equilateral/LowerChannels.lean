import Equilateral.LowerDense

/-!
# Physical lookup channels

The empty channel index is the dense row. All other indices specify a
band, a name of a failed test, an ordered edge, and one of the two signs.
The projection in a sparse channel can discard the field determined by
its failure relation.
-/
noncomputable section
open scoped Classical symmDiff
open Finset
namespace Equilateral.Lower.Plan
open Stage

variable {p : ℝ} {b M J : ℕ} (P : Plan p b M J)

abbrev Channel := Option (Σ v : Fin J, (P.S.A v).Name × Res b v × Res b v × Bool)

def Output : P.Channel → Type
  | none => Tag P.S.E
  | some ⟨v,a,_,_,_⟩ => P.S.Z v a

instance channelAdd : ∀ c : P.Channel, AddCommGroup (P.Output c)
  | none => inferInstanceAs (AddCommGroup (Tag P.S.E))
  | some ⟨v,a,_,_,_⟩ => inferInstanceAs (AddCommGroup (P.S.Z v a))

instance channelModule : ∀ c : P.Channel, Module (ZMod 2) (P.Output c)
  | none => inferInstanceAs (Module (ZMod 2) (Tag P.S.E))
  | some ⟨v,a,_,_,_⟩ => inferInstanceAs (Module (ZMod 2) (P.S.Z v a))

instance channelFintype : ∀ c : P.Channel, Fintype (P.Output c)
  | none => inferInstanceAs (Fintype (Tag P.S.E))
  | some ⟨v,a,_,_,_⟩ => inferInstanceAs (Fintype (P.S.Z v a))

def channelMap : ∀ c, Tag P.S.E →ₗ[ZMod 2] P.Output c
  | none => LinearMap.id
  | some ⟨v,a,_,_,_⟩ => P.S.π v a

private theorem cost_rate (v : Fin J) :
    (width b v:ℝ)^2 * P.tol v ≤ frac b v := by
  have hv : (0:ℝ) < width b v := by exact_mod_cast width_pos b v
  have he := P.εpos
  have hf := frac_pos b v
  calc
    _ ≤ (width b v:ℝ)^2 * (P.ε^2 * frac b v^10) :=
      mul_le_mul_of_nonneg_left (P.lookup_tol v) (sq_nonneg _)
    _ ≤ (width b v:ℝ)^2 * (1 * frac b v^3) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_one₀ he.le P.εle_one)
        (pow_le_pow_of_le_one hf.le (frac_le _ _) (by decide)) (by positivity) zero_le_one)
        (sq_nonneg _)
    _ = _ := by unfold frac; field_simp

private theorem cost_band (v : Fin J) :
    ((∑ a, Fintype.card (P.S.Z v a) : ℕ):ℝ) * (width b v:ℝ)^2 * 2 ≤
      4 * (Fintype.card (Tag P.S.E):ℝ) * frac b v := by
  let N := Fintype.card (Tag P.S.E)
  let A := ∑ a, Fintype.card (P.S.Z v a)
  have hr : (0:ℝ) < P.r v := by exact_mod_cast P.rpos v
  have h : (P.r v:ℝ) * A ≤ 2 * (N:ℝ) := by exact_mod_cast P.S.cost v
  have h' : (A:ℝ) ≤ 2 * N * P.tol v := by
    rw [tol, ← div_eq_mul_inv, le_div_iff₀ hr, mul_comm]
    exact h
  change (A:ℝ) * (width b v:ℝ)^2 * 2 ≤ 4 * (N:ℝ) * frac b v
  calc
    _ ≤ 2 * (N:ℝ) * P.tol v * (width b v:ℝ)^2 * 2 := by gcongr
    _ = 4 * (N:ℝ) * ((width b v:ℝ)^2 * P.tol v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (P.cost_rate v) (by positivity)

theorem channel_cost :
    ∑ c : P.Channel, Fintype.card (P.Output c) ≤ 10 * Fintype.card (Tag P.S.E) := by
  let N := Fintype.card (Tag P.S.E)
  have hc : (∑ c : P.Channel, Fintype.card (P.Output c)) =
      N + ∑ v : Fin J, (∑ a, Fintype.card (P.S.Z v a)) * (width b v)^2 * 2 := by
    rw [Fintype.sum_option, Fintype.sum_sigma]
    apply congrArg (N + ·)
    refine sum_congr rfl fun v _ ↦ ?_
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    change (∑ a, ∑ _r : Res b v, ∑ _s : Res b v,
      (Fintype.card (P.S.Z v a) + Fintype.card (P.S.Z v a))) = _
    simp only [sum_const, card_univ, card_res, smul_eq_mul, ← mul_sum, sum_add_distrib, width]
    ring
  rw [hc]
  have ht : (∑ v : Fin J, (∑ a, Fintype.card (P.S.Z v a)) * (width b v)^2 * 2) ≤ 4 * N := by
    have h := sum_le_sum (s := univ) fun v _ ↦ P.cost_band v
    rw [← mul_sum] at h
    have hw := h.trans (mul_le_of_le_one_right (by positivity) (sum_frac P.B.hb))
    exact_mod_cast hw
  change _ ≤ 10 * N
  omega

variable [NeZero J] (A : P.Energy) (mask : Masks P.U P.u P.L)

def lookupInput (x : P.Cube) : P.Channel → Stage J b → P.Word → ℝ
  | none, i, β => pulse p 1 (P.H i^P.L) (P.denseRadius A x β i)
  | some ⟨v,a,r,s,o⟩, i, β =>
    if P.fail v β = some a then
      pulse p (P.edgeWeight v r s) (P.Hhigh i v ^ P.L) (P.edgeRadius x β v r s o i)
    else 0

def profile (x : P.Cube) : Profile (Slot P.U P.L) (Stage J b) P.S.E P.Channel where
  S := mask.S
  Z
    | none => mask.fast
    | some ⟨v,_⟩ => mask.sparse v
  lookup _ := true
  b
    | none => 0
    | some ⟨_,_,r,s,o⟩ => edgeLabel r s o
  gain
    | none => ((2:ℝ)^mask.cFast)⁻¹
    | some ⟨v,_⟩ => ((2:ℝ)^mask.cSparse v)⁻¹
  gain_pos c := by rcases c with _|⟨v,t⟩ <;> dsimp <;> positivity
  P c i z := P.lookupInput A x c i (P.S.e.symm z)

theorem profile_support (x : P.Cube) (c : P.Channel) :
    Set.InjOn (P.channelMap c) {z | (P.profile A mask x).Supported c z} := by
  rcases c with _|⟨v,a,r,s,o⟩
  · exact Function.Injective.injOn (fun _ _ h ↦ h)
  · apply (P.S.support v a).mono
    rintro z ⟨i,hi⟩
    change P.fail v (P.S.e.symm z) = some a
    by_contra hh
    apply hi
    simp [Profile.v, profile, readTag, lookupInput, hh]

end Equilateral.Lower.Plan
