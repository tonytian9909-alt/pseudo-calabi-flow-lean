module

public import Kahler.AutClassGluing
public import Kahler.AutDifference
public import Kahler.CoverShrink
public import Kahler.LocalExtension
import Kahler.GramLinear
import Mathlib.Tactic.Abel

/-! # Local primitives on a shrunk cover

A chart value is only used in the target of that chart. Its Hessian
in *any* chart through the point gives the metric in those coordinates.
On a smaller chart carried into the corresponding original target,
the change of the chart value is a primitive for the pullback difference.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Set ComplexCoordinates ComplexHessian
open PotentialChart (complexify)
open scoped ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {σ : M → M}

theorem hessian_sub_at {v w : M → ℝ} {l : κ} {y : ι → ℂ}
    (dv : ContDiffAt ℝ 2 (v ∘ a.e l) y) (dw : ContDiffAt ℝ 2 (w ∘ a.e l) y) :
    a.hessian (v - w) l y = a.hessian v l y - a.hessian w l y := by
  have sub : complexify ((v - w) ∘ a.e l) =
      complexify (v ∘ a.e l) - complexify (w ∘ a.e l) := by
    funext z
    exact Complex.ofReal_sub _ _
  rw [hessian, sub]
  exact gram_sub X Y (Complex.ofRealCLM.contDiff.contDiffAt.comp y dv)
    (Complex.ofRealCLM.contDiff.contDiffAt.comp y dw)

namespace Potential
variable (b : a.Potential) {i l : κ} {y : ι → ℂ}

theorem chartValue_regular (hy : y ∈ (a.e l).source) (hi : a.e l y ∈ (a.e i).target) :
    ContDiffAt ℝ 4 (b.chartValue i ∘ a.e l) y :=
  ((b.smooth i).contDiffAt ((a.e i).open_source.mem_nhds (a.tr_mem hi))).comp y
    ((a.transition l i y hy hi).restrict_scalars ℝ)

theorem chartValue_hessian (hy : y ∈ (a.e l).source) (hi : a.e l y ∈ (a.e i).target) :
    a.hessian (b.chartValue i) l y = b.metric l y := by
  change gram X Y (b.localPotential i ∘ a.tr l i) y = _
  exact (gram_pullback (f := a.tr l i) ((a.transition l i y hy hi).of_le (by decide))
    ((b.smooth_at (a.tr_mem hi)).of_le (by decide))).trans (b.congruence hy hi).symm

theorem chartValue_sub_twice (i j : κ) :
    a.TwiceOn ((a.e i).target ∩ (a.e j).target) (b.chartValue i - b.chartValue j) := by
  intro l y hy
  exact (((b.chartValue_regular hy.1 hy.2.1).sub
    (b.chartValue_regular hy.1 hy.2.2)).of_le (by decide)).contDiffWithinAt

theorem chartValue_sub_hessian (i j l : κ) (y : ι → ℂ) (hy : y ∈ (a.e l).source)
    (hu : a.e l y ∈ (a.e i).target ∩ (a.e j).target) :
    a.hessian (b.chartValue i - b.chartValue j) l y = 0 := by
  rw [hessian_sub_at ((b.chartValue_regular hy hu.1).of_le (by decide))
      ((b.chartValue_regular hy hu.2).of_le (by decide)),
    b.chartValue_hessian hy hu.1, b.chartValue_hessian hy hu.2, sub_self]

/-- A preferred local primitive wherever both points lie in chart i. -/
def chartDifference (σ : M → M) (i : κ) :=
  b.chartValue i ∘ σ - b.chartValue i

theorem chartDifference_jump (σ : M → M) (i j : κ) (x : M) :
    b.chartDifference σ i x - b.chartDifference σ j x =
      (b.chartValue i - b.chartValue j) (σ x) - (b.chartValue i - b.chartValue j) x := by
  simp only [chartDifference, Pi.sub_apply, Function.comp_apply]
  abel

theorem chartDifference_hessian (d : a.MapsHolomorphically σ)
    (hy : y ∈ (a.e l).source) (hi : a.e l y ∈ (a.e i).target)
    (hj : σ (a.e l y) ∈ (a.e i).target) :
    a.hessian (b.chartDifference σ i) l y = (b.pullDifference d).coeff l y := by
  have hz : a.inCharts σ l i y ∈ (a.e i).source := (a.e i).map_target hj
  have f : ContDiffAt ℂ 2 (a.inCharts σ l i) y := (d.smooth hy hj).of_le (by simp)
  have ds : ContDiffAt ℝ 2 (b.v i ∘ a.inCharts σ l i) y :=
    (((b.smooth i).contDiffAt ((a.e i).open_source.mem_nhds hz)).of_le (by decide)).comp y
      (f.restrict_scalars ℝ)
  rw [chartDifference, hessian_sub_at (a := a) (v := b.chartValue i ∘ σ) (l := l)
      ds ((b.chartValue_regular hy hi).of_le (by decide)),
    b.chartValue_hessian hy hi, b.pullDifference_coeff d hy hj]
  change gram X Y (b.localPotential i ∘ a.inCharts σ l i) y - b.metric l y = _
  rw [gram_pullback f ((b.smooth_at hz).of_le (by decide))]
  rfl

variable (r : a.Shrink) (d : a.MapsHolomorphically σ)
  (m : ∀ i, MapsTo σ (r.atlas.e i).target (a.e i).target)
include d m

theorem chartDifference_regular {k : ℕ∞ω} (hk : k ≤ ∞)
    (hb : ∀ i, ContDiffOn ℝ k (b.v i) (a.e i).source) (i : κ) :
    ContDiffOn ℝ k (b.chartDifference σ i ∘ r.atlas.e i) (r.atlas.e i).source := by
  intro y hy
  have hi := r.mem hy
  have hx := (r.atlas.e i).map_source hy
  have ht : σ (a.e i y) ∈ (a.e i).target := m i hx
  have hz : a.inCharts σ i i y ∈ (a.e i).source := (a.e i).map_target ht
  have df := ((hb i).contDiffAt ((a.e i).open_source.mem_nhds hz)).comp y
    (((d.smooth hi ht).restrict_scalars ℝ).of_le hk)
  have dg := ((hb i).contDiffAt ((a.e i).open_source.mem_nhds (a.tr_mem (r.target hx)))).comp y
    ((tr_smooth hi (r.target hx)).of_le hk)
  exact (df.sub dg).contDiffWithinAt

theorem chartDifference_smooth (hb : b.Smooth) (i : κ) :
    ContDiffOn ℝ ∞ (b.chartDifference σ i ∘ r.atlas.e i) (r.atlas.e i).source :=
  b.chartDifference_regular r d m le_rfl hb i

theorem chartDifference_gram (i : κ) (y : ι → ℂ) (hy : y ∈ (r.atlas.e i).source) :
    (r.pullForm (b.pullDifference d)).coeff i y =
      gram X Y (complexify (b.chartDifference σ i ∘ r.atlas.e i)) y :=
  let hx := (r.atlas.e i).map_source hy
  (b.chartDifference_hessian d (r.mem hy) (r.target hx) (m i hx)).symm

/-- Four derivatives already suffice for a primitive on each entire
shrunk chart, before checking any holomorphic overlap condition. -/
theorem pullDifference_locallyHessian :
    (r.pullForm (b.pullDifference d)).LocallyHessian :=
  ⟨fun i => b.chartDifference σ i ∘ r.atlas.e i,
    b.chartDifference_regular r d m (by simp) b.smooth, b.chartDifference_gram r d m⟩

end Potential
end Kahler.ComplexCover
