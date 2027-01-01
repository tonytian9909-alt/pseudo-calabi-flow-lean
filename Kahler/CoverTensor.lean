module

public import Kahler.FixedMetricBounds
public import Kahler.FrameTransition
public import Kahler.MetricSmoothField
public import Kahler.ChristoffelPullback
import Kahler.FrameNormInvariant
import Kahler.TensorPullback
import Mathlib.Tactic.NormNum

/-! # Intrinsic pointwise norms on a complex cover

The background connection is the Levi-Civita connection of the fixed
real metric. Change of coordinates transports every slot, including
all derivative slots. Either chart may use any orthonormal frame.
-/

@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Module MatrixCalculus Kahler.Covariant Filter
open scoped ContDiff Matrix.Norms.Operator Topology ComplexOrder

variable {ι κ X : Type*} [Fintype ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {i j : κ} {y : ι → ℂ} {m : ℕ}
local notation "W" => (ι → ℂ)

def IsTensorField (a : ComplexCover ι κ X) (T : κ → W → Tensor W m) : Prop :=
  ∀ ⦃i j y⦄, y ∈ (a.e i).source → a.e i y ∈ (a.e j).target →
    ∀ w, T i y w = T j (a.tr i j y) (fderiv ℝ (a.tr i j) y ∘ w)

theorem overlap_eventually (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target) :
    ∀ᶠ z in 𝓝 y, z ∈ (a.e i).source ∧ a.e i z ∈ (a.e j).target :=
  (show ∀ᶠ z in 𝓝 y, z ∈ (a.e i).source from (a.e i).open_source.mem_nhds hi).and
    (((a.e i).continuousAt hi).eventually ((a.e j).open_target.mem_nhds hj))

namespace Potential
variable [DecidableEq ι] {b : a.Potential}

def realChart (b : a.Potential) (i : κ) : W → W →L[ℝ] W →L[ℝ] ℝ :=
  realMetricFormCLM ∘ b.metric i

theorem realChart_metric (b : a.Potential) (hi : y ∈ (a.e i).source) :
    IsMetricAt (b.realChart i) y :=
  ⟨realMetricForm_symm (b.positive i y hi).isHermitian, realMetricForm_pos (b.positive i y hi)⟩

theorem Smooth.realChart_at (hb : b.Smooth) (hi : y ∈ (a.e i).source) :
    ContDiffAt ℝ ∞ (b.realChart i) y :=
  realMetricForm_contDiffAt (contDiffAt_entries.mp (hb.chart_metric hi))

theorem christoffel_transition (b : a.Potential) (hi : y ∈ (a.e i).source)
    (hj : a.e i y ∈ (a.e j).target) (u v : W) :
    fderiv ℝ (a.tr i j) y (christoffel (b.realChart i) y u v) =
      fderiv ℝ (fderiv ℝ (a.tr i j)) y u v + christoffel (b.realChart j) (a.tr i j y)
        (fderiv ℝ (a.tr i j) y u) (fderiv ℝ (a.tr i j) y v) := by
  refine christoffel_pullback (f := a.tr i j)
    (((a.transition i j y hi hj).restrict_scalars ℝ).of_le (by norm_num))
    ((b.contDiffAt_realMetric hi).differentiableAt (by norm_num))
    ((b.contDiffAt_realMetric (a.tr_mem hj)).differentiableAt (by norm_num))
    ?_ (b.realChart_metric hi) (b.realChart_metric (a.tr_mem hj))
    (a.tr_fderiv_surjective hi hj) u v
  exact (overlap_eventually hi hj).mono fun _ hz => b.realMetric_transition hz.1 hz.2

theorem normInFrame_transition (hb : b.Smooth) {T : κ → W → Tensor W m}
    (sm : ∀ i, ContDiffOn ℝ ∞ (T i) (a.e i).source) (field : a.IsTensorField T)
    (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target)
    {e f : Fin (finrank ℝ W) → W} (he : IsFrame (b.realChart i y) e)
    (hf : IsFrame (b.realChart j (a.tr i j y)) f) (k : ℕ) :
    normInFrame (b.realChart i) (T i) k y e =
      normInFrame (b.realChart j) (T j) k (a.tr i j y) f := by
  refine Eq.trans ?_ ((b.frame_transition hi hj he).frameNorm_eq hf _)
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro p _
  refine congrArg (· ^ 2) ?_
  have hy := a.tr_mem hj
  have H := overlap_eventually hi hj
  exact iterated_pullback (f := a.tr i j) (S := T i) (Γ := christoffel (b.realChart i))
    (((a.transition i j y hi hj).restrict_scalars ℝ).of_le (by norm_num))
    (contDiffAt_christoffel (b.realChart_metric hy).2 ((hb.realChart_at hy).of_le (by simp)))
    ((sm j).contDiffAt ((a.e j).open_source.mem_nhds hy))
    (H.mono fun _ hz => field hz.1 hz.2)
    (H.mono fun _ hz => b.christoffel_transition hz.1 hz.2) k (e ∘ p)

end Potential
end Kahler.ComplexCover
