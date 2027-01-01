module

public import Kahler.ChartTranslation

/-! # Parameter velocities of chart translations

The derivative in the parameter is transported back by the inverse
chart action. Thus it pairs with the differential of the translated
scalar at the original point, with the same compact support in space.
-/
@[expose] public section
noncomputable section
namespace Kahler.ChartTranslation
open scoped ContDiff

variable {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace X]
  {e : OpenPartialHomeomorph W X} {y : W} (t : ChartTranslation e y)

def velocity (b z : W) : W →L[ℝ] W :=
  (fderiv ℝ (t.α b).symm (t.α b z)).comp (fderiv ℝ (fun d => t.α d z) b)

theorem smooth_velocity : ContDiff ℝ ∞ (fun p : W × W => t.velocity p.1 p.2) := by
  have left : ContDiff ℝ ∞ (fun p : W × W =>
      fderiv ℝ (t.α p.1).symm (t.α p.1 p.2)) :=
    ContDiff.fderiv (f := fun p : W × W => ⇑(t.α p.1).symm)
      (t.smooth_inv.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
      t.smooth (by simp)
  have right : ContDiff ℝ ∞ (fun p : W × W =>
      fderiv ℝ (fun d => t.α d p.2) p.1) :=
    ContDiff.fderiv (f := fun (p : W × W) d => t.α d p.2)
      (t.smooth.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))
      contDiff_fst (by simp)
  exact left.clm_comp right

theorem velocity_zero (b : W) {z : W} (hz : z ∉ t.K) : t.velocity b z = 0 := by
  rw [velocity, show (fun d => t.α d z) = fun _ => z from funext fun d => t.fix d _ hz,
    fderiv_const_apply, ContinuousLinearMap.comp_zero]

theorem hasFDerivAt_velocity {b z : W} {u v : X → ℝ} (eq : ∀ x, v x = u (t.σ b x))
    (reg : ContDiffOn ℝ 2 (v ∘ e) e.source) (hz : z ∈ e.source) :
    HasFDerivAt (fun d => u (t.σ d (e z))) ((fderiv ℝ (v ∘ e) z).comp (t.velocity b z)) b := by
  let path (d : W) := (t.α b).symm (t.α d z)
  have forward : ContDiff ℝ ∞ (fun d => t.α d z) :=
    t.smooth.comp (contDiff_id.prodMk contDiff_const)
  have back : ContDiff ℝ ∞ (t.α b).symm :=
    t.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  have d : HasFDerivAt path (t.velocity b z) b :=
    ((back.differentiable (by simp) (t.α b z)).hasFDerivAt).comp b
      ((forward.differentiable (by simp) b).hasFDerivAt)
  have diff := ((reg.contDiffAt (e.open_source.mem_nhds hz)).differentiableAt
    (by norm_num)).hasFDerivAt
  have center : path b = z := (t.α b).symm_apply_apply _
  have outer : HasFDerivAt (v ∘ e) (fderiv ℝ (v ∘ e) z) (path b) := center.symm ▸ diff
  refine (outer.comp b d).congr_of_eventuallyEq (Filter.Eventually.of_forall fun a => ?_)
  change u (t.σ a (e z)) = v (e ((t.α b).symm (t.α a z)))
  rw [eq, t.chart a z hz, t.chart b _ (t.maps_inv b (t.maps a hz)), Homeomorph.apply_symm_apply]

theorem hasFDerivAt_outside (b : W) (u : X → ℝ) {x : X} (hx : x ∉ e '' t.K) :
    HasFDerivAt (fun d => u (t.σ d x)) (0 : W →L[ℝ] ℝ) b := by
  simp_rw [t.outside _ _ hx]
  exact hasFDerivAt_const _ _

end Kahler.ChartTranslation
