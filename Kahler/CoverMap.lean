module

public import Kahler.ComplexCover

/-! # A holomorphic map of covers with nonsingular local differential

The chart expression is used only where the source and target charts
are valid. The differential is written with the source index first.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Filter Matrix ComplexCoordinates
open scoped Topology ContDiff

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] (a : ComplexCover ι κ M)

def inCharts (σ : M → M) (i j : κ) := (a.e j).symm ∘ σ ∘ a.e i

variable [DecidableEq ι]

structure MapsHolomorphically (σ : M → M) : Prop where
  continuous : Continuous σ
  smooth : ∀ {i j : κ} {y : ι → ℂ}, y ∈ (a.e i).source → σ (a.e i y) ∈ (a.e j).target →
    ContDiffAt ℂ ∞ (a.inCharts σ i j) y
  unit : ∀ {i j : κ} {y : ι → ℂ}, y ∈ (a.e i).source → σ (a.e i y) ∈ (a.e j).target →
    IsUnit (jac (a.inCharts σ i j) y).det

variable {a}

def Potential.MetricPull (b b' : a.Potential) (σ : M → M) : Prop :=
  ∀ ⦃i j : κ⦄ ⦃y : ι → ℂ⦄, y ∈ (a.e i).source → σ (a.e i y) ∈ (a.e j).target →
    b'.metric i y = jac (a.inCharts σ i j) y * b.metric j (a.inCharts σ i j y) *
      (jac (a.inCharts σ i j) y)ᴴ

namespace MapsHolomorphically
variable {σ : M → M} (h : a.MapsHolomorphically σ) {i j : κ} {y : ι → ℂ}

include h in
theorem chart_local (hy : y ∈ (a.e i).source) (hz : σ (a.e i y) ∈ (a.e j).target) :
    a.e j ∘ a.inCharts σ i j =ᶠ[𝓝 y] σ ∘ a.e i := by
  have c := h.continuous.continuousAt.comp (a.e i |>.continuousAt hy)
  filter_upwards [c.eventually ((a.e j).open_target.mem_nhds hz)] with z hd
  exact (a.e j).right_inv hd

end MapsHolomorphically
end Kahler.ComplexCover
