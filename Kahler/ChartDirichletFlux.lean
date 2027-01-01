module

public import Kahler.RealFluxBound
public import Kahler.DirichletWeak
import Mathlib.Tactic.NormNum

/-! # Local flux of a Dirichlet test

The cofactor absorbs the chart density. The L² bound on compact
subdomains is fixed before the test. Only the divergence identity
uses second derivatives of the test.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set Matrix ComplexCoordinates ComplexHessian MatrixCalculus RealFlux
open PotentialChart (complexify smooth_complexify)
open scoped ComplexOrder Matrix.Norms.Operator ENNReal

section Flux
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) (i : κ)

/-- Divergence is taken in the real directions `dirs X Y`. -/
def laplaceFlux (ξ : a.Test) : Index ι → (ι → ℂ) → ℝ :=
  components (coeff X Y (cofactor (b.metric i)) (complexify (ξ.val ∘ a.e i)))

theorem cofactorDensityOn :
    DensityOn X Y (cofactor (b.metric i)) (a.e i).source :=
  DensityOn.of_cofactor X Y (a.e i).open_source
    ((smooth_complexify (b.smooth i)).of_le (by norm_num))
    (fun _ hy => (b.metric_det_pos hy).ne'.isUnit)

theorem laplaceFlux_smooth (ξ : a.Test) (k : Index ι) :
    ContDiffOn ℝ 1 (b.laplaceFlux i ξ k) (a.e i).source := by
  refine (a.e i).open_source.contDiffOn_iff.mpr fun y hy => ?_
  have nh := (a.e i).open_source.mem_nhds hy
  exact components_smooth_at (coeff_smooth_at X Y
    ((b.cofactorDensityOn i).smooth.contDiffAt nh)
    ((smooth_complexify (a.smooth ξ i)).contDiffAt nh)) k

theorem laplaceFlux_div (ξ : a.Test) {y : ι → ℂ} (hy : y ∈ (a.e i).source) :
    (∑ k, fderiv ℝ (b.laplaceFlux i ξ k) y (dirs X Y k)) =
      b.density i y * b.laplacian ξ.val (a.e i y) := by
  have nh := (a.e i).open_source.mem_nhds hy
  have e : (b.metric i y).det = ((b.metric i y).det.re : ℂ) :=
    Complex.ext rfl (Complex.pos_iff.mp (b.metric_det_pos hy)).2.symm
  rw [laplaceFlux,divergence_hessian_at X Y ((b.cofactorDensityOn i).smooth.contDiffAt nh)
    ((smooth_complexify (a.smooth ξ i)).contDiffAt nh) ((b.cofactorDensityOn i).zero y hy),
    b.laplacian_chart ξ.property hy, cofactor, e, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]
  rfl

end Flux

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M] [Fintype κ]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  {a : ComplexCover ι κ M} (b : a.Potential) (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (g : b.SameClass)
local notation "core" => b.dirichletCore w ν g
variable (i : κ) {U : Set (ι → ℂ)} (op : IsOpen U) (hd : IsCompact (closure U))
    (sub : closure U ⊆ (a.e i).source)

include op hd sub in
/-- For each coordinate, the coefficient bound and the first derivative
bound are chosen independently of the test. -/
theorem laplaceFlux_bound (k : Index ι) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ξ : a.Test,
      ∃ h : MemLp (g.val.laplaceFlux i ξ k) 2 (ν.restrict U),
        ‖h.toLp _‖ ≤ A * ‖(core).ofTest ξ‖ := by
  have cs (j l : ι) : ContinuousOn (fun y => cofactor (g.val.metric i) y j l) (closure U) := by
    intro y hy
    have e := (g.val.cofactorDensityOn i).smooth.contDiffAt
      ((a.e i).open_source.mem_nhds (sub hy))
    exact (contDiffAt_entries.mp e j l).continuousAt.continuousWithinAt
  obtain ⟨B,hB,component⟩ := exists_components_bound X Y (C := cofactor (g.val.metric i)) hd cs k
  let T := b.chartDifferential w ν g i op hd sub
  refine ⟨B * ‖T‖,mul_nonneg hB (norm_nonneg T),fun ξ => ?_⟩
  have m := test_fderiv_memLp (a := a) ν i hd sub ξ
  have meas := (((g.val.laplaceFlux_smooth i ξ k).continuousOn.mono
    (subset_closure.trans sub)).aestronglyMeasurable (μ := ν) op.measurableSet)
  have pt : ∀ᵐ y ∂ν.restrict U, ‖g.val.laplaceFlux i ξ k y‖ ≤
      B * ‖fderiv ℝ (ξ.val ∘ a.e i) y‖ := by
    filter_upwards [ae_restrict_mem op.measurableSet] with y hy
    rw [Real.norm_eq_abs]
    exact component _ y (subset_closure hy)
      (((a.smooth ξ i).contDiffAt ((a.e i).open_source.mem_nhds
        (sub (subset_closure hy)))).differentiableAt (by decide))
  refine ⟨m.of_le_mul meas pt,?_⟩
  have cap := T.le_opNorm ((core).ofTest ξ)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cap hB)
  rw [show T ((core).ofTest ξ) = m.toLp _ from b.chartDifferential_ofTest w ν g i op hd sub ξ,
    Lp.norm_toLp,Lp.norm_toLp]
  have e := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top m.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul meas pt 2)
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hB] at e

end Kahler.ComplexCover.Potential
