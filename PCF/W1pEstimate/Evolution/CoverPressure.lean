module

public import Kahler.CoverComparison
public import PCF.W1pEstimate.Evolution.CoverPath
public import PCF.W1pEstimate.Evolution.PressureGeometry

/-! # The moving atlas for the pressure estimate

The moving frame keeps the pressure in its original normalization.
Each chartwise C² probe is pulled back to that frame, and the static
tests use the difference between the pressure and the probe. Only
the quantitative derivative comparison depends on the seminorm.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.CoverPath
open Kahler MeasureTheory Filter Set
open scoped Topology

variable {n : ℕ} {κ M T : Type*} [MetricSpace M] {a : ComplexCover (Fin n) κ M}
  {b : a.Potential} {c : CoverPath b} {val : T → M → ℝ} {seminorm : T → ℝ}
  {t m C C₁ C₂ r : ℝ} {I : Set ℝ}

namespace At
variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

/-- The density weight δ and pressure weight K can be chosen separately. -/
def probes (v : c.At t m) (op : IsOpen I) (d : c.Joint I) (ht : t ∈ I)
    (w : a.Partition) (δ K : ℝ) (hc : 0 ≤ C) (hr : c.Ricci t C)
    (hv : ∀ z i, ContDiffOn ℝ 2 (val z ∘ a.e i) (a.e i).source)
    (cmp : b.MovingComparison (c.u t) val seminorm C₁ C₂ r) :
    (v.onSlice ν op d ht w δ hc hr).Probes K (c.P t) val seminorm C₁ C₂ r where
  background := Static.Pressure.Atlas.of_cover_background (c.represents t) w ν
  agrees := (Static.Pressure.globalP_pull (c.u t) b (c.P t)).symm
  lift z := (c.u t).pull b (val z)
  value z x := by
    change ((c.u t).pull b (val z) x 0).re = _
    rw [ComplexCover.Potential.pull_center, Complex.ofReal_re]
  realLift _ _ := Eventually.of_forall fun _ => Complex.conj_ofReal _
  compare z h₁ h₂ := ⟨(c.u t).smooth_pull b (by norm_num) (hv z), cmp z h₁ h₂⟩
  tests z := Static.Pressure.Atlas.Tests.of_cover_sub (c.represents t) w ν v.pressure (hv z) K

/-- The moving field of the pressure window at any interior time. -/
theorem moving {g : Pressure.Geometry n} {ω : ℝ → ℝ}
    (v : c.At t g.R₀) (op : IsOpen I) (d : c.Joint I) (ht : t ∈ I)
    (w : a.Partition) (o : g.Order) (σ : SmoothingScale ω o.parameters.allowance)
    (hr : c.Ricci t g.b.ric)
    (hv : ∀ z i, ContDiffOn ℝ 2 (val z ∘ a.e i) (a.e i).source)
    (cmp : b.MovingComparison (c.u t) val seminorm g.C₁ g.C₂ σ.r) :
    ∃ q : M → Pressure.DensityChart (Fin n) (Fin n → ℂ) t g.R₀,
      ∃ h : Pressure.DensityChart.OnSlice κ (Fin n → ℂ) (c.pressureSlice ν) o.δ g.b.ric q ν,
        Nonempty (h.Probes o.parameters.K (c.P t) val seminorm g.C₁ g.C₂ σ.r) :=
  ⟨v.chart op d ht, v.onSlice ν op d ht w o.δ g.b.ricci hr,
    ⟨v.probes ν op d ht w o.δ o.parameters.K g.b.ricci hr hv cmp⟩⟩

end At
end PCF.ContinuationEstimates.CoverPath
