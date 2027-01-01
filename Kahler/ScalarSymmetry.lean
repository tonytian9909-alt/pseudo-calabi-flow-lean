module

public import Kahler.LichnerowiczEnergy
public import Kahler.ScalarVariation
import Mathlib.Tactic.Ring

/-! # Symmetry of the scalar curvature density variation

The scalar curvature linearization alone need not be self-adjoint.
Including the variation of the volume pairs the Ricci contraction with
the trace term in the differentiated Green identity. A constant multiple
of the volume can be subtracted before varying.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential)

def scalarCurvature (x : M) := (b.frame b x).traceRicci

def scalarVariation (u : a.Test4) (x : M) :=
  -b.laplacian (b.laplacian u.val) x - (Form.ricci b).contractTest b u x

def scalarMeasureVariation (c : ℝ) (u : a.Test4) (x : M) :=
  b.scalarVariation u x + (b.scalarCurvature x - c) * b.laplacian u.val x

theorem continuous_scalarVariation (u : a.Test4) : Continuous (b.scalarVariation u) :=
  (b.continuous_laplacian (b.twice_laplacian u)).neg.sub
    ((Form.ricci b).contractTest b u).continuous

theorem continuous_scalarMeasureVariation (c : ℝ) (u : a.Test4) :
    Continuous (b.scalarMeasureVariation c u) :=
  (b.continuous_scalarVariation u).add (((b.continuous_traceRicci b).sub continuous_const).mul
    (b.continuous_laplacian (Test4.twice u)))

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

private theorem scalarMeasureVariation_split (c : ℝ) (v u : a.Test4) :
    (∫ x, v.val x * b.scalarMeasureVariation c u x ∂b.volume ν) =
      (∫ x, v.val x * (b.formTrace (Form.ricci b) x * b.laplacian u.val x -
        (Form.ricci b).contractTest b u x) ∂b.volume ν) -
      (∫ x, v.val x * b.laplacian (b.laplacian u.val) x ∂b.volume ν) -
      c * ∫ x, v.val x * b.laplacian u.val x ∂b.volume ν := by
  let := b.volume_finite ν
  have int {f : M → ℝ} (h : Continuous f) : Integrable f (b.volume ν) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cv := a.continuous_test (Test4.twice v)
  have cq := b.continuous_laplacian (Test4.twice u)
  have i₁ := int (cv.mul (((b.continuous_formTrace (Form.ricci b)).mul cq).sub
    ((Form.ricci b).contractTest b u).continuous))
  have i₂ := int (cv.mul (b.continuous_laplacian (b.twice_laplacian u)))
  have i₃ := (int (cv.mul cq)).const_mul c
  erw [← integral_const_mul, ← integral_sub i₁ i₂, ← integral_sub (i₁.sub i₂) i₃]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.mul_apply, Pi.sub_apply, scalarMeasureVariation, scalarVariation, scalarCurvature,
    b.formTrace_ricci]
  ring

include w in
theorem integral_scalarMeasureVariation_symm (regular : b.RegularLogVolume) (c : ℝ)
    (v u : a.Test4) :
    (∫ x, v.val x * b.scalarMeasureVariation c u x ∂b.probability ν) =
      ∫ x, u.val x * b.scalarMeasureVariation c v x ∂b.probability ν := by
  simp only [probability, integral_smul_measure, b.scalarMeasureVariation_split ν,
    b.integral_lapPair_symm w ν (b.ricci_local regular) v u,
    b.integral_laplacian_symm (Test4.twice u) (Test4.twice v) w ν,
    b.integral_laplacian_symm (b.twice_laplacian u) (Test4.twice v) w ν,
    b.integral_laplacian_symm (b.twice_laplacian v) (Test4.twice u) w ν,
    mul_comm (b.laplacian u.val _) (b.laplacian v.val _)]

end Kahler.ComplexCover.Potential
