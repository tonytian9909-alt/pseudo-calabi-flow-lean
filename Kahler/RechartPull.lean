module

public import Kahler.RechartDescent
public import Kahler.ClassAction
public import Kahler.RepresentedOperators
import Kahler.CoverMapComposition

/-! # Independence of holomorphic metric pullback from the chosen charts

The pullback equation can be tested in one pair of charts per point.
After changing variables the target Jacobian cancels by the chain rule
and the source Jacobian acts by an invertible congruence.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Matrix ComplexCoordinates
open scoped ContDiff

variable {ι κ M J : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {σ : M → M} {u v b : a.Potential}

omit [DecidableEq ι] in
private theorem sandwich (A B G : Matrix ι ι ℂ) :
    A * (B * G * Bᴴ) * Aᴴ = (A * B) * G * (A * B)ᴴ := by
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

namespace Potential

theorem MetricPull.congr_zero {u' v' : a.Potential} (p : u.MetricPull v σ)
    (hs : u.Represents u' 0) (ht : v.Represents v' 0) : u'.MetricPull v' σ := by
  intro i j y hi hj
  have hz : a.inCharts σ i j y ∈ (a.e j).source := (a.e j).map_target hj
  rw [hs.metric_eq_of_zero hz, ht.metric_eq_of_zero hi, p hi hj]

/-- A pair of test charts at each point suffices, with no requirement
that the assignment of charts be locally constant. -/
theorem metricPull_of_local (hol : a.MapsHolomorphically σ)
    (h : ∀ x, ∃ i j, x ∈ (a.e i).target ∧ σ x ∈ (a.e j).target ∧
      v.metric i ((a.e i).symm x) = jac (a.inCharts σ i j) ((a.e i).symm x) *
        u.metric j ((a.e j).symm (σ x)) * (jac (a.inCharts σ i j) ((a.e i).symm x))ᴴ) :
    u.MetricPull v σ := by
  intro i j y hy hz
  obtain ⟨k,l,hk,hl,p⟩ := h (a.e i y)
  have z : a.inCharts σ i j y ∈ (a.e j).source := (a.e j).map_target hz
  have t : a.e j (a.inCharts σ i j y) ∈ (a.e l).target := by
    rw [inCharts, Function.comp_apply, Function.comp_apply, (a.e j).right_inv hz]
    exact hl
  have e : a.tr j l (a.inCharts σ i j y) = (a.e l).symm (σ (a.e i y)) :=
    congrArg (a.e l).symm ((a.e j).right_inv hz)
  have left : jac (a.inCharts σ i l) y =
      jac (a.tr i k) y * jac (a.inCharts σ k l) (a.tr i k y) :=
    hol.jac_comp_charts a.mapsHolomorphically_id hy hk hl
  have right : jac (a.inCharts σ i l) y =
      jac (a.inCharts σ i j) y * jac (a.tr j l) (a.inCharts σ i j y) :=
    a.mapsHolomorphically_id.jac_comp_charts hol hy hz hl
  rw [v.congruence hy hk, u.congruence z t, e]
  change v.metric k (a.tr i k y) = jac (a.inCharts σ k l) (a.tr i k y) *
    u.metric l ((a.e l).symm (σ (a.e i y))) * (jac (a.inCharts σ k l) (a.tr i k y))ᴴ at p
  rw [p, sandwich, sandwich, ← left, ← right]

end Potential

namespace Rechart
variable (r : a.Rechart J) (hol : a.MapsHolomorphically σ)
    {i j : J} {y : ι → ℂ}

omit [DecidableEq ι] in
theorem inCharts_apply (σ : M → M) (i j : J) (y : ι → ℂ) :
    r.change j (r.atlas.inCharts σ i j y) =
      a.inCharts σ (r.old i) (r.old j) (r.change i y) :=
  (r.change j).apply_symm_apply _

include hol

theorem jac_inCharts (hi : y ∈ (r.atlas.e i).source)
    (hj : σ (r.atlas.e i y) ∈ (r.atlas.e j).target) :
    jac (r.atlas.inCharts σ i j) y * jac (r.change j) (r.atlas.inCharts σ i j y) =
      jac (r.change i) y * jac (a.inCharts σ (r.old i) (r.old j)) (r.change i y) := by
  have old : σ (a.e (r.old i) (r.change i y)) ∈ (a.e (r.old j)).target := hj
  have di := (r.hol i).differentiable (by simp) y
  have df := (hol.smooth (r.mem hi) old).differentiableAt (by simp)
  have ds : DifferentiableAt ℂ (r.atlas.inCharts σ i j) y :=
    ((r.inv j).differentiable (by simp) _).comp y (df.comp y di)
  have eq : r.change j ∘ r.atlas.inCharts σ i j =
      a.inCharts σ (r.old i) (r.old j) ∘ r.change i := funext (r.inCharts_apply σ i j)
  rw [← jac_comp ((r.hol j).differentiable (by simp) _) ds, eq, jac_comp df di]

theorem metricPull_chart_iff (hi : y ∈ (r.atlas.e i).source)
    (hj : σ (r.atlas.e i y) ∈ (r.atlas.e j).target) :
    ((r.pull v).metric i y = jac (r.atlas.inCharts σ i j) y *
      (r.pull u).metric j (r.atlas.inCharts σ i j y) * (jac (r.atlas.inCharts σ i j) y)ᴴ) ↔
    (v.metric (r.old i) (r.change i y) = jac (a.inCharts σ (r.old i) (r.old j)) (r.change i y) *
      u.metric (r.old j) (a.inCharts σ (r.old i) (r.old j) (r.change i y)) *
      (jac (a.inCharts σ (r.old i) (r.old j)) (r.change i y))ᴴ) := by
  have z : r.atlas.inCharts σ i j y ∈ (r.atlas.e j).source := (r.atlas.e j).map_target hj
  rw [r.metric v hi, r.metric u z, sandwich, r.jac_inCharts hol hi hj, r.inCharts_apply,
    ← sandwich]
  have unit := (jac (r.change i) y).isUnit_iff_isUnit_det.mpr (r.unit i y)
  exact ⟨fun h => unit.mul_left_cancel (((isUnit_conjTranspose _).mpr unit).mul_right_cancel h),
    fun h => by rw [h]⟩

theorem metricPull_iff :
    (r.pull u).MetricPull (r.pull v) σ ↔ u.MetricPull v σ := by
  constructor
  · intro p
    apply Potential.metricPull_of_local hol
    intro x
    obtain ⟨k,hk⟩ := r.atlas.covers x
    obtain ⟨l,hl⟩ := r.atlas.covers (σ x)
    refine ⟨r.old k, r.old l, hk, hl, ?_⟩
    have src := (r.atlas.e k).map_target hk
    have tgt : σ (r.atlas.e k ((r.atlas.e k).symm x)) ∈ (r.atlas.e l).target := by
      rw [(r.atlas.e k).right_inv hk]
      exact hl
    have eq := (r.metricPull_chart_iff (u := u) (v := v) hol src tgt).mp (p src tgt)
    have e : r.change k ((r.atlas.e k).symm x) = (a.e (r.old k)).symm x :=
      (r.change k).apply_symm_apply _
    rw [e] at eq
    have f : a.inCharts σ (r.old k) (r.old l) ((a.e (r.old k)).symm x) =
        (a.e (r.old l)).symm (σ x) := by
      rw [inCharts, Function.comp_apply, Function.comp_apply, (a.e (r.old k)).right_inv hk]
    rw [f] at eq
    exact eq
  · intro p i j y hi hj
    exact (r.metricPull_chart_iff hol hi hj).mpr (p (r.mem hi) hj)

theorem preservesClass_iff : (r.pull b).PreservesClass σ ↔ b.PreservesClass σ := by
  constructor
  · rintro ⟨w,φ,s,q,p⟩
    obtain ⟨u,h⟩ := (r.admissible_iff b).mp ⟨w,q⟩
    exact ⟨u,φ,r.smooth_iff.mp s,h,
      (r.metricPull_iff hol).mp (p.congr_zero (r.pull b).represents_self
        ((r.represents h).zero_of_same q))⟩
  · rintro ⟨u,φ,s,q,p⟩
    exact ⟨_,φ,r.smooth s,r.represents q,(r.metricPull_iff hol).mpr p⟩

end Rechart
end Kahler.ComplexCover
