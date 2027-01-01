module

public import Kahler.SpeedApproximation
public import Kahler.ChartLinked
public import Kahler.MixedVolume
import Kahler.SmoothRamp
import Kahler.SpeedDual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Uniform gradient cutoffs on rescaled chart balls

Only the fixed scalar profile contributes to the final constant.
The radius of the mollifier, unlike this constant, can depend on the
metric, integration scale and width of the annulus.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set Filter
open scoped Topology

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [Fintype κ] [CompactSpace X] {a : ComplexCover ι κ X}

private theorem rescale_sq {r D d e : ℝ} (hr : 0 < r) (de : d < e) :
    r * (D / (e * Real.sqrt r - d * Real.sqrt r) * 3)^2 =
      (3 * D)^2 / (e - d)^2 := by
  rw [← sub_mul,mul_pow,div_pow,mul_pow,Real.sq_sqrt hr.le]
  have h := sub_pos.mpr de
  field_simp

/-- The same K works for every metric, scale, center and pair of radii. -/
theorem distance_cutoffs (a : ComplexCover ι κ X) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : a.Potential, Chain.Linked k.step →
      ∀ r : ℝ, 0 < r → ∀ (z : X) (d e : ℝ), d < e →
        ∃ ξ, k.ScaledCutoff {x | k.chartDistance z x / Real.sqrt r < d}
          {x | k.chartDistance z x / Real.sqrt r < e} r (K / (e-d)^2) ξ := by
  obtain ⟨D,hD,ramp⟩ := smooth_ramp
  refine ⟨(3*D)^2,by positivity,fun k link r hr z d e de => ?_⟩
  have lip (x y : X) (t : ℝ) (ht : 0 ≤ t) (st : k.step x y t) :
      |k.chartDistance z y - k.chartDistance z x| ≤ t :=
    (Chain.abs_sub_le link z y x).trans (Chain.edge ht (step_symm st)).distance_le
  let A := d * Real.sqrt r
  let B := e * Real.sqrt r
  have sr := Real.sqrt_pos.mpr hr
  have lt : A < B := mul_lt_mul_of_pos_right de sr
  obtain ⟨H,hH,one,zero,unit,der⟩ := ramp A B lt
  obtain ⟨g,hg,near⟩ := k.approximate_speed (k.continuous_chartDistance link z) lip
    (show 0 < (B-A)/8 by linarith)
  have smooth : a.Twice (H ∘ g) := fun i => hH.comp_contDiffOn (hg i)
  refine ⟨H ∘ g,smooth,fun x => unit _,?_,?_,?_⟩
  · intro x hx
    have close : k.chartDistance z x < A := (div_lt_iff₀ sr).mp hx
    exact one _ (by linarith only [lt,close,(abs_le.mp (near x).1).2])
  · intro x hx
    by_contra out
    have far : B ≤ k.chartDistance z x := (le_div_iff₀ sr).mp (le_of_not_gt out)
    have gt : B - (B-A)/4 < g x := by linarith only [lt,far,(abs_le.mp (near x).1).1]
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [(a.continuous_test hg).continuousAt.eventually (lt_mem_nhds gt)] with y hy
    exact zero _ hy.le
  · intro x _
    let L := D / (B-A) * 3
    have hn : 0 ≤ D / (B-A) := div_nonneg hD.le (sub_nonneg.mpr lt.le)
    have length : k.length (H ∘ g) x ≤ L := by
      refine k.length_le_of_speed smooth (mul_nonneg hn (by norm_num)) (fun v => ?_)
      have diff := ((hg _).contDiffAt ((a.e _).open_source.mem_nhds
        (a.point_mem x))).differentiableAt (by norm_num)
      rw [Function.comp_assoc,fderiv_comp _ (hH.differentiable (by norm_num) _) diff,
        ContinuousLinearMap.comp_apply]
      exact (der _ _).trans ((mul_le_mul_of_nonneg_left ((near x).2 v) hn).trans_eq
        (mul_assoc _ _ _).symm)
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (k.length_nonneg _ _) length 2) hr.le).trans_eq (rescale_sq hr de)

end Kahler.ComplexCover.Potential
