module

public import Kahler.CompactSchauder
public import Kahler.Parabolic.SchauderPatch
public import Kahler.RealPrincipal
import Kahler.MetricExtension
import Kahler.TraceHessianField
import Kahler.CutoffHessian
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic.Positivity

/-! # Local estimate for a fixed complex Laplacian

Only the principal coefficients on a compact chart piece enter. The
right hand side is measured after multiplication by the cutoff. Values
and first derivatives appear with no time Hölder seminorm.
-/
@[expose] public section
noncomputable section
namespace Kahler.Schauder
open Function Filter Set ComplexHessian Little
open scoped Topology Matrix.Norms.Operator ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I] {β : ℝ}
  {K D : Set (I → ℂ)} [CompactSpace ↥D]
local notation "W" => (I → ℂ)
local notation "Mat" => Matrix I I ℂ
local notation "J" => Icc (0 : ℝ) 1

theorem WholeSpace.complex_interior (h : WholeSpace W β) (hp : 0 < β) (lt : β < 1)
    (g : Space β ↥D Mat) (pos : ∀ x, (ev x g).PosDef)
    {χ : W → ℝ} (sm : ContDiff ℝ 3 χ) (sub : tsupport χ ⊆ interior D)
    (one : ∀ x ∈ K, χ =ᶠ[𝓝 x] (1 : W → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : ℝ → W → ℝ) (p : ℝ → Space β ↥D ℝ)
      (l : ℝ → Space β ↥D ℝ × Space β ↥D (W →L[ℝ] ℝ)),
      ContinuousOn p J → ContinuousOn l J → v 0 = 0 →
      (∀ t ∈ J, ∀ x : D, ev x (l t).1 = v t x) →
      (∀ t ∈ J, ∀ x : D, ev x (l t).2 = fderiv ℝ (v t) x.val) →
      (∀ t ∈ J, ∀ x : D, ContDiffAt ℝ 2 (v t) x.val) →
      ContinuousOn (fun z : ℝ × W => fderiv ℝ (fderiv ℝ (v z.1)) z.2) (J ×ˢ D) →
      (∀ t ∈ J, ∀ x : D, HasDerivWithinAt (fun s => χ x * v s x)
        (χ x * principalSymbol (ev x g) (fderiv ℝ (fderiv ℝ (v t)) x.val) + ev x (p t)) J t) →
      ∀ B : ℝ, 0 ≤ B → (∀ t ∈ J, ‖p t‖ + ‖l t‖ ≤ B) →
      ∀ t ∈ J, ∀ x y : K, ‖fderiv ℝ (fderiv ℝ (v t)) x.val -
        fderiv ℝ (fderiv ℝ (v t)) y.val‖ ≤ dist x y ^ β * (C * B) := by
  have hd : IsCompact D := isCompact_iff_compactSpace.mpr inferInstance
  have hk := hd.of_isClosed_subset (isClosed_tsupport χ) (sub.trans interior_subset)
  obtain ⟨A,eq,pa,supp,b⟩ := extend_positive_field hp lt g pos hk sub
  have ha := uniform_principal pa supp hp b
  obtain ⟨C,hc,est⟩ := h.on_compact hp ha hk sub
  obtain ⟨L,comm⟩ := hessian_commutator (K := D) hp lt sm
  obtain ⟨T,tr⟩ := trace_hessian g pos
  let Y := T.comp L
  refine ⟨C * (1 + ‖Y‖),by positivity,fun v p l cp cl init vl dl sp hs dt B hB cap => ?_⟩
  let w := fun t => χ * v t
  let f := fun t => p t - Y (l t)
  have cf : ContinuousOn f J := cp.sub (Y.continuous.comp_continuousOn cl)
  have cv : ContinuousOn (uncurry v) (J ×ˢ D) :=
    continuousOn_evaluate cl.fst (fun t ht x => (vl t ht x).symm)
  have cw : ContinuousOn (uncurry w) (J ×ˢ D) :=
    (sm.continuous.comp continuous_snd).continuousOn.mul cv
  have start : w 0 = 0 := by simp only [w,init,mul_zero]
  have reg (t) (ht : t ∈ J) (x : D) : ContDiffAt ℝ 2 (w t) x.val :=
    (sm.contDiffAt.of_le (by norm_num)).mul (sp t ht x)
  have calcH (t) (ht : t ∈ J) (x : D) :
      fderiv ℝ (fderiv ℝ (w t)) x.val = χ x • fderiv ℝ (fderiv ℝ (v t)) x.val +
        ev x (L (l t)) := comm _ _ _ (vl t ht) (dl t ht) x (sp t ht x)
  have hess : ContinuousOn (fun z : ℝ × W => fderiv ℝ (fderiv ℝ (w z.1)) z.2) (J ×ˢ D) := by
    let d := fun t x => fderiv ℝ (fderiv ℝ (w t)) x - χ x • fderiv ℝ (fderiv ℝ (v t)) x
    have cd : ContinuousOn (uncurry d) (J ×ˢ D) :=
      continuousOn_evaluate (L.continuous.comp_continuousOn cl) fun t ht x => by
        dsimp only [d]
        rw [calcH t ht x, add_sub_cancel_left]
        rfl
    exact (cd.add ((sm.continuous.comp continuous_snd).continuousOn.smul hs)).congr
      fun z _ => (sub_add_cancel _ _).symm
  have off (t) (x) (hx : x ∉ tsupport χ) : w t =ᶠ[𝓝 x] (0 : W → ℝ) := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.eventually_mem hx] with y hy
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _
  have eqn (t) (ht : t ∈ J) (x : D) : HasDerivWithinAt (fun s => w s x)
      (principalSymbol (A x) (fderiv ℝ (fderiv ℝ (w t)) x.val) + ev x (f t)) J t := by
    have replace : principalSymbol (A x) (fderiv ℝ (fderiv ℝ (w t)) x.val) =
        principalSymbol (ev x g) (fderiv ℝ (fderiv ℝ (w t)) x.val) := by
      by_cases hx : x.val ∈ tsupport χ
      · rw [eq x hx]
      rw [(off t x hx).fderiv.fderiv_eq, fderiv_zero, fderiv_zero, Pi.zero_apply, map_zero, map_zero]
    have trace : ev x (Y (l t)) = principalSymbol (ev x g) (ev x (L (l t))) := tr _ _
    dsimp only [f]
    rw [replace, calcH t ht x, map_add, map_smul, smul_eq_mul, map_sub, trace,
      add_assoc, add_sub_cancel]
    exact dt t ht x
  have bd (t) (ht : t ∈ J) : ‖f t‖ ≤ (1 + ‖Y‖) * B := by
    have a := cap t ht
    rw [add_mul,one_mul]
    exact (_root_.norm_sub_le _ _).trans (add_le_add
      ((le_add_of_nonneg_right (norm_nonneg _)).trans a)
      ((Y.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left (norm_nonneg _)).trans a) (norm_nonneg _))))
  intro t ht x y
  have same (z : K) : w t =ᶠ[𝓝 z.val] v t := by
    filter_upwards [one _ z.property] with z hz
    exact show χ z * v t z = v t z by rw [hz,Pi.one_apply,one_mul]
  rw [← (same x).fderiv.fderiv_eq, ← (same y).fderiv.fderiv_eq, mul_assoc C]
  exact est w f cw cf start reg hess (fun t _ x hx => (off t x hx).eq_of_nhds)
    eqn _ (by positivity) bd t ht _ _

end Kahler.Schauder
