module

public import Kahler.PotentialRegular
public import Kahler.NormalBochner

/-! # The two volume densities in one potential chart

The chart carries the measure of the diagonal member G of a normal
pair (G₀,G). Passing to G₀ multiplies by exp(−F). Both determinants
acquire the same Jacobian, even if the normal frame varies discontinuously.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory MatrixCalculus RealFlux ComplexHessian
open scoped Matrix.Norms.Operator

variable {M E V ι κ : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [Fintype ι] [DecidableEq ι]
  {μ : Measure M} {ν : Measure V} {s r : M → NormalPair ι E} {χ : M → ℝ}

/-- Log of the density of the normal member relative to the diagonal one. -/
def NormalPair.reverseLogAt (s : NormalPair ι E) : ℝ := (s.reverseLogDensity s.x).re

namespace PotentialChart
variable (c : PotentialChart μ ν s χ)

def baseDensity (y : V) := (c.g₀ y).det.re

theorem baseDensity_eq (y : V) (hy : y ∈ c.U) :
    c.baseDensity y = ‖(c.change y hy).A.det‖^2 * 1 := by
  let m := c.change y hy
  have h := (MetricChange.of_metric m.unit m.background).density
  simp only [NormalPair.g₀, (s (c.param y)).base, Matrix.det_one, Complex.one_re] at h
  exact h

theorem baseDensity_pos (y : V) (hy : y ∈ c.U) : 0 < c.baseDensity y := by
  rw [c.baseDensity_eq y hy, mul_one]
  exact sq_pos_of_pos (norm_pos_iff.mpr (c.change y hy).unit.ne_zero)

theorem density_ratio (y : V) (hy : y ∈ c.U) :
    c.baseDensity y = Real.exp (s (c.param y)).reverseLogAt * c.density y := by
  have h : c.density y = ‖(c.change y hy).A.det‖^2 * (s (c.param y)).density :=
    (c.change y hy).density
  rw [c.baseDensity_eq y hy, h, NormalPair.density_exp, NormalPair.reverseLogAt,
    NormalPair.reverseLogDensity_eq, Complex.neg_re, mul_left_comm, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero]

theorem continuousAt_baseDensity (y : V) (hy : y ∈ c.U) : ContinuousAt c.baseDensity y :=
  (contDiffAt_det (contDiff_gram c.X c.Y ((smooth_complexify c.baseSmooth).contDiffAt
    (c.isOpen.mem_nhds hy)) (m := 2) (by norm_num))).continuousAt.re

theorem continuousOn_reverseLog :
    ContinuousOn ((fun x => (s x).reverseLogAt) ∘ c.param) c.U := by
  intro y hy
  have h := ((c.continuousAt_baseDensity y hy).div (c.continuousAt_density y hy)
    (c.positive y hy).ne').log (div_pos (c.baseDensity_pos y hy) (c.positive y hy)).ne'
  refine (h.congr ?_).continuousWithinAt
  filter_upwards [c.isOpen.mem_nhds hy] with z hz
  simp only [Pi.div_apply, Function.comp_apply, c.density_ratio z hz,
    mul_div_cancel_right₀ _ (c.positive z hz).ne', Real.log_exp]

/-- The other choice of normal frame, expressed in the same fixed chart. -/
abbrev Swap (r : M → NormalPair ι E) :=
  ∀ y ∈ c.U, let a := r (c.param y)
    MetricChange (a.g a.x) (a.g₀ a.x) (c.g₀ y) (c.g y)

theorem reverseLog_eq (m : c.Swap r) (y : V) (hy : y ∈ c.U) :
    (s (c.param y)).reverseLogAt = ((r (c.param y)).F (r (c.param y)).x).re := by
  let k := m y hy
  have h : c.density y = ‖k.A.det‖^2 * 1 := by
    have e := (MetricChange.of_metric k.unit k.background).density
    simp only [NormalPair.g₀, (r (c.param y)).base, Matrix.det_one, Complex.one_re] at e
    exact e
  have e : c.baseDensity y = ‖k.A.det‖^2 * (r (c.param y)).density := k.density
  rw [c.density_ratio y hy, NormalPair.density_exp] at e
  apply Real.exp_injective
  apply mul_right_cancel₀ (c.positive y hy).ne'
  rw [e, h, mul_one, mul_comm]

end PotentialChart

namespace PotentialAtlas
variable [Fintype κ] (a : PotentialAtlas κ μ ν s)

def HasSections : Prop := ∀ i, Cutoff.Sections (a.χ i) (a.chart i).param (a.chart i).U

theorem continuous_reverseLog (h : a.HasSections) : Continuous (fun x => (s x).reverseLogAt) :=
  a.continuous_of_sections h fun i => (a.chart i).continuousOn_reverseLog

theorem reverseLog_eq (h : a.HasSections) (m : ∀ i, (a.chart i).Swap r) (x : M) :
    (s x).reverseLogAt = ((r x).F (r x).x).re := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((a.one x).trans_ne one_ne_zero)
  obtain ⟨b, hb, _, eq⟩ := h i x (subset_tsupport _ (Function.mem_support.mpr hi))
  have e : (a.chart i).param (b x) = x := eq.self_of_nhds
  simpa only [e] using (a.chart i).reverseLog_eq (m i) _ hb

end PotentialAtlas
end Kahler
