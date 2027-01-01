module

public import Kahler.CoverTensor
public import Kahler.Rechart
import Kahler.Dbar.DbarVectorChange
import Mathlib.Tactic.NormNum

/-! # Transport of the real metric and connection under reparametrization

The new chart need not be related to the old one by an affine map.
The second derivative of the parameter change contributes to the
transformation law of the Levi-Civita connection.
-/

@[expose] public section
namespace Kahler.ComplexCover.Rechart
open Matrix MatrixCalculus ComplexCoordinates

variable {ι κ M J : Type*} [Fintype ι] [TopologicalSpace M] {a : ComplexCover ι κ M}
  (r : a.Rechart J)
local notation "W" => (ι → ℂ)

theorem change_fderiv_surjective (i : J) (y : W) :
    Function.Surjective (fderiv ℝ (r.change i) y) := by
  have d := ((r.hol i).restrict_scalars ℝ).differentiable (by simp)
  have inv := ((r.inv i).restrict_scalars ℝ).differentiable (by simp)
  have eq := fderiv_comp (r.change i y) (d _) (inv _)
  rw [Homeomorph.symm_apply_apply, Homeomorph.self_comp_symm, fderiv_id] at eq
  intro v
  exact ⟨_, (DFunLike.congr_fun eq v).symm⟩

variable [DecidableEq ι] (b : a.Potential) {i : J} {y : ι → ℂ}

theorem realChart (hy : y ∈ (r.atlas.e i).source) (u v : W) :
    (r.pull b).realChart i y u v = b.realChart (r.old i) (r.change i y)
      (fderiv ℝ (r.change i) y u) (fderiv ℝ (r.change i) y v) := by
  have d := (r.hol i).differentiable (by simp) y
  have e (w : W) : fderiv ℝ (r.change i) y w = w ᵥ* jac (r.change i) y := by
    rw [d.fderiv_restrictScalars ℝ]
    exact fderiv_vecMul d w
  simp only [Potential.realChart, Function.comp_apply, realMetricFormCLM_apply, realMetricForm_apply]
  rw [e, e, r.metric b hy, star_vecMul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u]

theorem christoffel (hy : y ∈ (r.atlas.e i).source) (u v : W) :
    fderiv ℝ (r.change i) y (Kahler.christoffel ((r.pull b).realChart i) y u v) =
      fderiv ℝ (fderiv ℝ (r.change i)) y u v +
        Kahler.christoffel (b.realChart (r.old i)) (r.change i y)
          (fderiv ℝ (r.change i) y u) (fderiv ℝ (r.change i) y v) := by
  refine christoffel_pullback (f := r.change i)
    (((r.hol i).restrict_scalars ℝ).contDiffAt.of_le (by simp))
    (((r.pull b).contDiffAt_realMetric hy).differentiableAt (by norm_num))
    ((b.contDiffAt_realMetric (r.mem hy)).differentiableAt (by norm_num))
    ?_ ((r.pull b).realChart_metric hy) (b.realChart_metric (r.mem hy))
    (r.change_fderiv_surjective i y) u v
  exact ((r.atlas.e i).open_source.eventually_mem hy).mono fun _ hz => r.realChart b hz

end Kahler.ComplexCover.Rechart
