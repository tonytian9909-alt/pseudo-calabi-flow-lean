module

public import Kahler.CoverBiholomorphicEquiv
public import Kahler.FrameRange
public import Kahler.RiemannianDistance
import Kahler.Dbar.DbarVectorChange
import Kahler.LocalBiholomorphism

/-! # Speed and distance under holomorphic metric pullback

Push each chart segment forward as a C¹ curve. Its speed is measured
exactly by the pullback metric. The resulting one-sided comparison of
distances needs no inverse and gives a Lipschitz constant uniform over
all maps with a common upper form bound.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Matrix ComplexCoordinates Filter Set Manifold
open scoped Topology ContDiff Manifold ENNReal Bundle ComplexOrder

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => (ι → ℂ)
local notation "J" => 𝓘(ℝ, W)

section
variable [TopologicalSpace X] {a : ComplexCover ι κ X} {σ : X → X}

theorem MapsHolomorphically.contMDiff (hol : a.MapsHolomorphically σ) :
    letI := a.realAtlas
    ContMDiff J J ∞ σ := by
  let := a.realAtlas
  intro x
  have target : σ (a.e (a.index x) (a.point x)) ∈ (a.e (a.index (σ x))).target := by
    rw [a.point_eq]
    exact a.mem _
  rw [contMDiffAt_iff]
  exact ⟨hol.continuous.continuousAt,
    ((hol.smooth (a.point_mem x) target).restrict_scalars ℝ).contDiffWithinAt⟩

/-- The inverse of a holomorphic homeomorphism is holomorphic. The local
differentials are already nonsingular in `MapsHolomorphically`. -/
theorem MapsHolomorphically.symm {e : X ≃ X} (hol : a.MapsHolomorphically e)
    (ct : Continuous e.symm) : a.MapsHolomorphically e.symm := by
  suffices inv : a.ComplexDifferentiable e.symm from
    inv.mapsHolomorphically (e := e.symm) hol.complexDifferentiable
  refine ⟨ct,?_⟩
  intro i j z hi hj
  let y := a.inCharts e.symm i j z
  have hy : y ∈ (a.e j).source := (a.e j).map_target hj
  have he : e (a.e j y) = a.e i z := by
    change e (a.e j ((a.e j).symm (e.symm (a.e i z)))) = _
    rw [(a.e j).right_inv hj,e.apply_symm_apply]
  have target : e (a.e j y) ∈ (a.e i).target := he.symm ▸ (a.e i).map_source hi
  have pt : a.inCharts e j i y = z :=
    (congrArg (a.e i).symm he).trans ((a.e i).left_inv hi)
  let c := localBiholomorphism ((hol.smooth hy target).of_le (by simp)) (hol.unit hy target)
  have diff := c.inverse_at.differentiableAt (by norm_num)
  have near := c.right_germ
  have lim := c.inverse_at.continuousAt.tendsto
  rw [c.left_at] at lim
  rw [pt] at diff near lim
  refine diff.congr_of_eventuallyEq ?_
  filter_upwards [near,lim.eventually (hol.complexDifferentiable.inverse_germ (e := e) hy target)]
    with w hw h
  change a.inCharts e j i (c.chart.symm w) = w at hw
  change a.inCharts e.symm i j (a.inCharts e j i (c.chart.symm w)) = c.chart.symm w at h
  rwa [hw] at h

namespace Potential.MetricPull
variable {b u : a.Potential} (pull : b.MetricPull u σ) (hol : a.MapsHolomorphically σ)
include pull hol

/-- The differential is the real derivative of the holomorphic chart map. -/
theorem speed {i j : κ} {y : W} (hi : y ∈ (a.e i).source)
    (hj : σ (a.e i y) ∈ (a.e j).target) (v : W) :
    u.speed i y v =
      b.speed j (a.inCharts σ i j y) (fderiv ℝ (a.inCharts σ i j) y v) := by
  have d := (hol.smooth hi hj).differentiableAt (by simp)
  have e : fderiv ℝ (a.inCharts σ i j) y v = v ᵥ* jac (a.inCharts σ i j) y := by
    rw [d.fderiv_restrictScalars ℝ]
    exact fderiv_vecMul d v
  unfold Potential.speed
  rw [e,pull hi hj,star_vecMul,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec v]

/-- Speed equality includes both one-sided endpoints of a regular arc. -/
theorem curveSpeed {γ : ℝ → X} {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    (uniq : UniqueDiffWithinAt ℝ s t) :
    letI := a.realAtlas
    ContMDiffWithinAt 𝓘(ℝ) J 1 γ s t →
      b.curveSpeed (σ ∘ γ) s t = u.curveSpeed γ s t := by
  let := a.realAtlas
  intro reg
  let i := a.index (γ t)
  let j := a.index (σ (γ t))
  let z := (a.e i).symm ∘ γ
  have hi : γ t ∈ (a.e i).target := a.mem _
  have hj : σ (a.e i (z t)) ∈ (a.e j).target := by
    rw [show a.e i (z t) = γ t from (a.e i).right_inv hi]
    exact a.mem _
  have src : z t ∈ (a.e i).source := (a.e i).map_target hi
  have coord := (a.contMDiffOn_coord i).contMDiffAt ((a.e i).open_target.mem_nhds hi)
  have d : DifferentiableWithinAt ℝ z s t :=
    (contMDiffWithinAt_iff_contDiffWithinAt.mp
      (coord.comp_contMDiffWithinAt t reg)).differentiableWithinAt one_ne_zero
  have df := ((hol.smooth src hj).restrict_scalars ℝ).differentiableAt (by simp)
  have der : HasDerivWithinAt ((a.e j).symm ∘ σ ∘ γ)
      (fderiv ℝ (a.inCharts σ i j) (z t) (derivWithin z s t)) s t := by
    refine (df.hasFDerivAt.comp_hasDerivWithinAt t d.hasDerivWithinAt).congr_of_eventuallyEq_of_mem
      ?_ ht
    filter_upwards [reg.continuousWithinAt.tendsto ((a.e i).open_target.mem_nhds hi)] with r hr
    exact congrArg ((a.e j).symm ∘ σ) ((a.e i).right_inv hr).symm
  change b.speed j ((a.e j).symm (σ (γ t))) (derivWithin ((a.e j).symm ∘ σ ∘ γ) s t) =
    u.speed i (z t) (derivWithin z s t)
  rw [der.derivWithin uniq,pull.speed hol src hj]
  exact congrArg (fun y => b.speed j y _) (congrArg ((a.e j).symm ∘ σ) ((a.e i).right_inv hi).symm)

end Potential.MetricPull
end

namespace Potential.MetricPull
variable [MetricSpace X] {a : ComplexCover ι κ X} {σ : X → X} {b u : a.Potential}
  (pull : b.MetricPull u σ) (hol : a.MapsHolomorphically σ)

include pull hol

theorem chartDistance_le (link : Chain.Linked b.step) (x y : X) :
    b.chartDistance (σ x) (σ y) ≤ u.chartDistance x y := by
  let := a.realAtlas
  let := b.tangentMetric
  refine ((u.linked_of_linked link).isGLB x y).2 ?_
  intro r p
  change Chain u.step x y r at p
  induction p with
  | refl x => exact (Chain.diag _ _).le
  | reverse _ ih => exact (Chain.symm _ _ _).trans_le ih
  | append _ _ ih jh => exact (Chain.triangle link _ _ _).trans (add_le_add ih jh)
  | @edge x y r hr edge =>
    obtain ⟨γ,reg,hx,hy,bound⟩ := u.step_curve hr edge
    have path : ContMDiffOn 𝓘(ℝ) J 1 (σ ∘ γ) (Icc 0 1) :=
      (hol.contMDiff.of_le (by simp)).comp_contMDiffOn reg
    rw [← ENNReal.ofReal_le_ofReal_iff hr,← b.riemannianEDist_eq link]
    refine edist_le_of_velocity_bound path (congrArg σ hx) (congrArg σ hy) fun t ht => ?_
    rw [b.eNorm_velocity (path.mdifferentiableOn one_ne_zero t ht),
      pull.curveSpeed hol ht (uniqueDiffOn_Icc zero_lt_one t ht) (reg t ht)]
    exact ENNReal.ofReal_le_ofReal (bound t ht)

/-- A bijection between compact bases preserves distance when the source
is equipped with the pullback metric. -/
theorem chartDistance_eq [CompactSpace X] (bij : Function.Bijective σ)
    (link : Chain.Linked b.step) (x y : X) :
    b.chartDistance (σ x) (σ y) = u.chartDistance x y := by
  let e := Equiv.ofBijective σ bij
  have ct : Continuous e.symm :=
    (Continuous.homeoOfEquivCompactToT2 (f := e) hol.continuous).symm.continuous
  have inv := hol.symm (e := e) ct
  have back := pull.symm (e := e) hol.complexDifferentiable inv.complexDifferentiable
  refine le_antisymm (pull.chartDistance_le hol link x y) ?_
  have cmp := back.chartDistance_le inv (u.linked_of_linked link) (e x) (e y)
  rw [e.symm_apply_apply,e.symm_apply_apply] at cmp
  exact cmp

theorem dist_eq_chartDistance [CompactSpace X] (bij : Function.Bijective σ)
    (hd : b.BackgroundDistance) (x y : X) :
    dist (σ x) (σ y) = u.chartDistance x y :=
  (Chain.distance_eq (hd _ _)).symm.trans
    (pull.chartDistance_eq hol bij (Chain.Linked.of_isGLB hd) x y)

/-- A one-sided form bound gives a uniform constant for all such maps. -/
theorem lipschitz_of_form (hd : b.BackgroundDistance) {D : ℝ} (hD : 0 ≤ D)
    (up : ∀ i y, y ∈ (a.e i).source → ((D : ℂ) • b.metric i y - u.metric i y).PosSemidef) :
    LipschitzWith (Real.sqrt D).toNNReal σ := by
  have link := Chain.Linked.of_isGLB hd
  obtain ⟨_,cmp⟩ := distance_le_of_form link hD up
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    ← show b.chartDistance x y = dist x y from Chain.distance_eq (hd x y),
    ← show b.chartDistance (σ x) (σ y) = dist (σ x) (σ y) from Chain.distance_eq (hd _ _)]
  exact (pull.chartDistance_le hol link x y).trans (cmp x y)

theorem lipschitz_of_ellipticity [CompactSpace X] [Nonempty X]
    (hd : b.BackgroundDistance) (hn : 0 < Fintype.card ι) {D : ℝ} (bound : b.ellipticity u ≤ D) :
    LipschitzWith (Real.sqrt D).toNNReal σ :=
  pull.lipschitz_of_form hol hd (zero_le_one.trans ((b.one_le_ellipticity u hn).trans bound))
    (fun i y hy => ((b.ellipticity_le_iff_forms u hn).mp bound i y hy).1)

end Potential.MetricPull
end Kahler.ComplexCover
