import Equilateral.HigherRows
import Equilateral.Miranda

/-!
# Existence of all orthogonal stage rows

Only the lower triangular entries within each residue class impose
equations. Other components of the continuous system are identically zero.
The same lower bound on the scale ratio works for every number of stages
and every residue modulus.
-/

noncomputable section
open Set Filter
namespace Equilateral.Higher.StageRows

variable {p R C a d : ℝ} {τ : Atom} {n c : ℕ}

/-- Each chart uses one such solution, with its own residue modulus. -/
structure Solution (p R : ℝ) (τ : Atom) (n c : ℕ) where
  x : Params n
  small : ∀ w, Small p (x w)
  ortho : ∀ i k : Fin n, k.val % c = i.val % c →
    Q p (assembled τ R c x i) (assembled τ R c x k) = target p R τ i k

def Solvable (p R : ℝ) (τ : Atom) : Prop :=
  ∀ n c, Nonempty (Solution p R τ n c)

def system (p R : ℝ) (τ : Atom) (c : ℕ) (x : Params n) (w : Fin n × Fin n) : ℝ :=
  if w.2 ≤ w.1 ∧ w.2.val % c = w.1.val % c then
    Q p (assembled τ R c x w.1) (assembled τ R c x w.2) - target p R τ w.1 w.2
  else 0

lemma continuous_system (hp : 0 < p) (R : ℝ) (τ : Atom) (n c : ℕ) :
    Continuous (system (n := n) p R τ c) := by
  apply continuous_pi
  intro w
  unfold system
  split_ifs
  · exact (continuous_assembled hp R τ _ _ c).sub continuous_const
  · exact continuous_const

lemma solution_of_zero {x : Params n} (hx : ∀ w, Small p (x w))
    (hs : system p R τ c x = 0) :
    ∃ sol : Solution p R τ n c, sol.x = x := by
  have hu (i k : Fin n) (hle : k ≤ i) (hc : k.val % c = i.val % c) :
      Q p (assembled τ R c x i) (assembled τ R c x k) = target p R τ i k := by
    have h := congrFun hs (i,k)
    simpa [system,hle,hc,sub_eq_zero] using h
  refine ⟨⟨x,hx,fun i k hc ↦ ?_⟩,rfl⟩
  rcases le_or_gt k i with h|h
  · exact hu i k h hc
  · rw [Q_comm,hu k i h.le hc.symm]
    simp [target,h.ne,h.ne']

private lemma solve (hp : 1 ≤ p) (hC : 0 < C)
    (h : ∀ t : ℝ, 0 < t → t ≤ 4 → |profile p τ t| ≤ C * t ^ (⌊p⌋₊+1))
    (hm : Margin p τ a d) (hR : 1 ≤ R)
    (hz : ratio p R ≤ 1/2) (hs : 16 * errorConstant p C * ratio p R ≤ d) :
    ∀ n c, ∃ sol : Solution p R τ n c, ∀ w, |sol.x w| ≤ a := by
  intro n c
  let S := Icc (fun _ : Fin n × Fin n ↦ -a) (fun _ ↦ a)
  have hR' : 0 < R := by linarith
  have hb (x : Params n) (hx : x ∈ S) (w) : |x w| ≤ a := abs_le.mpr ⟨hx.1 w,hx.2 w⟩
  have hsmall (x : Params n) (hx : x ∈ S) (w) : Small p (x w) := hm.small _ (hb x hx w)
  have faces (x : Params n) (hx : x ∈ S) (w : Fin n × Fin n) :
      (x w = -a → system p R τ c x w ≤ 0) ∧
      (x w = a → 0 ≤ system p R τ c x w) := by
    obtain ⟨i,k⟩ := w
    by_cases hw : k ≤ i ∧ k.val % c = i.val % c
    case neg => simp [system,hw]
    have hr := abs_le.mp (remainder hp hC h hR hz x (hsmall x hx) i k c)
    have hv := principal hR' p τ x i k c hw.1 hw.2 (hsmall x hx (k,k)).pos
    have ht : (0:ℝ) ≤ (R^p)^k.val := by positivity
    have hs' := mul_le_mul_of_nonneg_left hs ht
    simp only [system,hw,true_and,ite_true]
    constructor
    · intro hx'
      have hlow : (if i = k then selfChange p τ (x (i,k))
          else contact p τ (x (i,k)) (x (k,k))) ≤ -d := by
        rw [hx']
        split
        · exact hm.selfL
        · exact hm.lower _ (hb x hx _)
      linarith only [hv,hr.2,hs',mul_le_mul_of_nonneg_left hlow ht]
    · intro hx'
      have hhigh : d ≤ (if i = k then selfChange p τ (x (i,k))
          else contact p τ (x (i,k)) (x (k,k))) := by
        rw [hx']
        split
        · exact hm.selfR
        · exact hm.upper _ (hb x hx _)
      linarith only [hv,hr.1,hs',mul_le_mul_of_nonneg_left hhigh ht]
  obtain ⟨x,hx,he⟩ := miranda hm.radius (system p R τ c)
    (continuous_system (by linarith : 0 < p) R τ n c).continuousOn
    (fun x hx w ↦ (faces x hx w).1) (fun x hx w ↦ (faces x hx w).2)
  obtain ⟨sol,heq⟩ := solution_of_zero (hsmall x hx) he
  exact ⟨sol, fun w ↦ by rw [heq]; exact hb x hx w⟩

/-- Lemma 11.1. One radius and one threshold work for all numbers of
stages and all residue moduli. Throughout the whole interval of
perturbations, (1+x)^p lies between 3/4 and 5/4. -/
theorem uniform_solution (hp : 1 ≤ p) (he : 0 < Q p τ τ)
    (hc : ContDiff ℝ 1 (profile p τ))
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 4 →
      |profile p τ t| ≤ C * t ^ (⌊p⌋₊+1)) :
    ∃ a R₀ : ℝ, 0 < a ∧ a ≤ 1/2 ∧ 1 < R₀ ∧
      (∀ x : ℝ, |x| ≤ a → Small p x) ∧
      ∀ R ≥ R₀, ∀ n c, ∃ sol : Solution p R τ n c, ∀ w, |sol.x w| ≤ a := by
  obtain ⟨C,hC,h⟩ := hb
  obtain ⟨a,d,hm⟩ := margin_exists (by linarith : 0 < p) he hc
  have hr := ratio_tendsto p
  have hs := hr.const_mul (16 * errorConstant p C)
  rw [mul_zero] at hs
  have hsol : ∀ᶠ R : ℝ in atTop,
      ∀ n c, ∃ sol : Solution p R τ n c, ∀ w, |sol.x w| ≤ a := by
    filter_upwards [eventually_ge_atTop (1:ℝ),hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
      hs.eventually (gt_mem_nhds hm.size)] with R hR hz hsmall
    exact solve hp hC h hm hR hz.le hsmall.le
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.1 hsol
  have ha := (hm.small a (abs_of_pos hm.radius).le).1
  rw [abs_of_pos hm.radius] at ha
  exact ⟨a,max 2 R₀,hm.radius,ha,lt_max_of_lt_left (by norm_num),hm.small,
    fun R hR ↦ hR₀ R (le_trans (le_max_right _ _) hR)⟩

theorem eventually_solvable (hp : 1 ≤ p) (he : 0 < Q p τ τ)
    (hc : ContDiff ℝ 1 (profile p τ))
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 4 →
      |profile p τ t| ≤ C * t ^ (⌊p⌋₊+1)) :
    ∀ᶠ R : ℝ in atTop, Solvable p R τ := by
  obtain ⟨_,R₀,_,_,_,_,h⟩ := uniform_solution hp he hc hb
  filter_upwards [eventually_ge_atTop R₀] with R hR
  intro n c
  obtain ⟨sol,_⟩ := h R hR n c
  exact ⟨sol⟩

end Equilateral.Higher.StageRows
