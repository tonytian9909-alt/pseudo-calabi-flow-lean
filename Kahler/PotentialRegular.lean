module

public import Kahler.FrameContinuity
public import Kahler.RealTest
public import Kahler.PotentialCharts

/-! # Regularity of scalar contractions on a potential atlas

Continuity can be tested in the charts over the supports of the partition.
For both cofactor densities the Hessian trace and the pairing use the same
change of frame as in the corresponding Green identity.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Matrix ComplexHessian MatrixCalculus RealFlux PotentialChart
open scoped Matrix.Norms.Operator ComplexConjugate Topology

variable {M E V ι κ : Type*} [TopologicalSpace M] [NormedAddCommGroup V] [Fintype κ]

theorem Cutoff.continuous_of_sections {χ : κ → M → ℝ} {param : κ → V → M} {U : κ → Set V}
    {f : M → ℝ} (one : ∀ x, ∑ i, χ i x = 1)
    (h : ∀ i, Cutoff.Sections (χ i) (param i) (U i)) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ i, ContinuousOn (f ∘ param i) (U i)) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((one x).trans_ne one_ne_zero)
  exact (h i).continuousAt (fun y hy => (hc i).continuousAt ((ho i).mem_nhds hy))
    (subset_tsupport _ (Function.mem_support.mpr hi))

variable [MeasurableSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℝ V] [MeasurableSpace V] [Fintype ι] [DecidableEq ι]
  {μ : Measure M} {ν : Measure V} {s : M → NormalPair ι E} {χ : M → ℝ}
  {f u lap pairing : M → ℝ} {F U : M → E → ℂ}

namespace PotentialAtlas

theorem continuous_of_sections (a : PotentialAtlas κ μ ν s)
    (h : ∀ i, Cutoff.Sections (a.χ i) (a.chart i).param (a.chart i).U)
    (hc : ∀ i, ContinuousOn (f ∘ (a.chart i).param) (a.chart i).U) : Continuous f :=
  Cutoff.continuous_of_sections (param := fun i => (a.chart i).param)
    (U := fun i => (a.chart i).U) a.one h (fun i => (a.chart i).isOpen) hc

variable {a : PotentialAtlas κ μ ν s} {k : CofactorKind}

theorem Test.self (t : a.Test k f u F U)
    (df : ∀ x, DifferentiableAt ℝ (F x) (s x).x)
    (rf : ∀ x, ∀ᶠ z in 𝓝 (s x).x, conj (F x z) = F x z) :
    a.Test k f f F F := by
  refine ⟨t.smooth, ?_, t.cutoff⟩
  intro i y hy x
  have hd := ((smooth_complexify (t.smooth i)).contDiffAt
    ((a.chart i).isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  exact (t.change i y hy).self (df x) (rf x) hd
    (Filter.Eventually.of_forall fun _ => Complex.conj_ofReal _)


/-- No volume finiteness or time evolution is involved here. -/
theorem Test.continuous_contractions (t : a.Test k f u F U)
    (sections : ∀ i, Cutoff.Sections (a.χ i) (a.chart i).param (a.chart i).U)
    (obs : ∀ i, ContDiffOn ℝ 1 (u ∘ (a.chart i).param) (a.chart i).U)
    (h : ∀ x, Contractions (s x).X (s x).Y (k.field (s x).g (s x).g₀) (F x) (U x)
      (s x).x (s x).density (lap x) (pairing x)) :
    Continuous lap ∧ Continuous pairing := by
  have hc (i : κ) : ContinuousOn (lap ∘ (a.chart i).param) (a.chart i).U ∧
      ContinuousOn (pairing ∘ (a.chart i).param) (a.chart i).U := by
    let c := a.chart i
    refine continuousOn_contractions c.X c.Y c.isOpen (ρ := c.density)
      c.continuousAt_density c.positive (c.densityOn k).smooth
      (smooth_complexify (t.smooth i)) (obs i) ?_
    · intro y hy
      let m := c.change y hy
      have tr := t.change i y hy
      have hx := h (c.param y)
      cases k with
      | ordinary => exact Contractions.cofactor_change hx m tr m.density
      | mixed => exact Contractions.mixedCofactor_change hx m tr m.density
  exact ⟨a.continuous_of_sections sections fun i => (hc i).1,
    a.continuous_of_sections sections fun i => (hc i).2⟩

end PotentialAtlas

namespace PotentialChart

/-- The first and second power sums of the inverse eigenvalues, in a
fixed chart. Neither eigenvectors nor eigenvalues are differentiated. -/
theorem continuousOn_traces (c : PotentialChart μ ν s χ) :
    ContinuousOn ((fun x => ((s x).T (s x).x).re) ∘ c.param) c.U ∧
    ContinuousOn ((fun x => ∑ i, (s x).w i ^ 2) ∘ c.param) c.U := by
  have hc (y : V) (hy : y ∈ c.U) :
      ContinuousAt (fun z => (c.g z)⁻¹) y ∧ ContinuousAt c.g₀ y := by
    have hn := c.isOpen.mem_nhds hy
    have hg := contDiff_gram c.X c.Y ((smooth_complexify c.smooth).contDiffAt hn)
      (m := 2) (by norm_num)
    exact ⟨(contDiff_inv hg (c.unit y hy)).continuousAt,
      (contDiff_gram c.X c.Y ((smooth_complexify c.baseSmooth).contDiffAt hn)
        (m := 2) (by norm_num)).continuousAt⟩
  constructor
  · intro y hy
    obtain ⟨hi, hb⟩ := hc y hy
    refine ((continuousAt_trace_re (hi.mul hb)).congr ?_).continuousWithinAt
    filter_upwards [c.isOpen.mem_nhds hy] with z hz
    let m := c.change z hz
    exact congrArg Complex.re (relative_trace_change m.unit m.metric m.background)
  · intro y hy
    obtain ⟨hi, hb⟩ := hc y hy
    have h₀ : ContDiffAt ℝ 2 c.g₀ y := contDiff_gram c.X c.Y
      ((smooth_complexify c.baseSmooth).contDiffAt (c.isOpen.mem_nhds hy)) (by norm_num)
    refine ((continuousAt_trace_re (((hi.mul hb).mul hi).mul
      (contDiffAt_adjoint h₀).continuousAt)).congr ?_).continuousWithinAt
    filter_upwards [c.isOpen.mem_nhds hy] with z hz
    let m := c.change z hz
    let r := s (c.param z)
    change ((c.g z)⁻¹ * c.g₀ z * (c.g z)⁻¹ * (c.g₀ z)ᴴ).trace.re = ∑ i, r.w i ^ 2
    have h : c.g z = m.A * r.g r.x * m.Aᴴ := m.metric
    have h' : c.g₀ z = m.A * r.g₀ r.x * m.Aᴴ := m.background
    rw [relative_square_change m.unit h h', r.inv_g, show r.g₀ r.x = 1 from r.base,
      conjTranspose_one, mul_one, mul_one]
    simp [weights, Matrix.trace, Matrix.diagonal_mul_diagonal, sq]

end PotentialChart
end Kahler
