module

public import Kahler.CoverTrace
import Mathlib.Tactic.NormNum

/-! # Expressing a pointwise normal frame in any chart through its centre

The chart with a compact interior piece can differ from the chart
originally used for normalization. Compose the transition with the
normalization throughout a neighbourhood of the centre.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Filter ComplexCoordinates ComplexHessian MatrixCalculus
open scoped Matrix Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u : a.Potential) {i : κ} {y : ι → ℂ} {x : M}

def fromNormal (x : M) (i : κ) := a.tr (a.index x) i ∘ (b.coordinates u x).map

theorem fromNormal_center (x : M) (i : κ) :
    b.fromNormal u x i 0 = (a.e i).symm x := by
  rw [fromNormal, Function.comp_apply, (b.coordinates u x).center, ComplexCover.tr,
    Function.comp_apply, a.point_eq]

theorem fromNormal_at (hy : y ∈ (a.e i).source) :
    b.fromNormal u (a.e i y) i 0 = y :=
  (b.fromNormal_center u _ _).trans ((a.e i).left_inv hy)

theorem fromNormal_smooth (hx : x ∈ (a.e i).target) :
    ContDiffAt ℂ 4 (b.fromNormal u x i) 0 := by
  have ht : ContDiffAt ℂ 4 (a.tr (a.index x) i) ((b.coordinates u x).map 0) := by
    rw [(b.coordinates u x).center]
    exact a.transition _ _ _ (a.point_mem x) (by rwa [a.point_eq])
  exact ht.comp 0 (b.coordinates u x).coord.smooth_at

theorem fromNormal_local (hx : x ∈ (a.e i).target) :
    a.e i ∘ b.fromNormal u x i =ᶠ[𝓝 0] b.param u x :=
  (a.tr_local (a.point_mem x) (j := i) (by rwa [a.point_eq])).comp_tendsto
    (by simpa only [(b.coordinates u x).center] using
      (b.coordinates u x).coord.smooth_at.continuousAt.tendsto :
      Tendsto (b.coordinates u x).map (𝓝 0) (𝓝 (a.point x)))

/-- Transfer both metrics by the same Jacobian. The equality of germs
is needed to differentiate the identity twice at the centre. -/
theorem fromNormal_metrics (hx : x ∈ (a.e i).target) :
    ∀ᶠ z in 𝓝 0, let f := b.fromNormal u x i
      let A := jac f z
      IsUnit A.det ∧
      (b.frame u x).g z = A * u.metric i (f z) * Aᴴ ∧
      (b.frame u x).g₀ z = A * b.metric i (f z) * Aᴴ := by
  let c := b.coordinates u x
  have near : ∀ᶠ z in 𝓝 0, b.param u x z ∈ (a.e i).target := by
    apply (b.param_cont u x).eventually
    rw [b.param_center]
    exact (a.e i).open_target.mem_nhds hx
  filter_upwards [b.frame_metric_germ u x, b.param_mem u x, near,
    c.coord.smooth_at.eventually (by simp)] with z hm hs ht hd
  have hj : jac (b.fromNormal u x i) z =
      jac c.map z * jac (a.tr (a.index x) i) (c.map z) :=
    jac_comp (f := c.map) ((a.transition _ _ _ hs ht).differentiableAt (by norm_num))
      (hd.differentiableAt (by norm_num))
  dsimp only
  rw [hj]
  refine ⟨by rw [Matrix.det_mul]; exact hm.1.mul (a.tr_unit hs ht), ?_, ?_⟩
  · rw [hm.2.1, u.congruence hs ht, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc, fromNormal, c, Function.comp_apply]
  · rw [hm.2.2, b.congruence hs ht, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc, fromNormal, c, Function.comp_apply]

end Kahler.ComplexCover.Potential
