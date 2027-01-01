module

public import Kahler.ChartCorrection
public import Kahler.QuotientPoincare
public import Kahler.PointExtension
import Kahler.QuotientTransfer

/-! # Normalized holomorphic approximation in a chart

The numerator and the majorant are transferred along the same chart.
This is the real-slope form of Tian–Zheng (3.24), before using the
variations of a minimizer.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Metric Set Filter

variable {ι κ X : Type*} [Fintype ι] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {i : κ} {q : X} {z : ι → ℂ} {R c l b : ℝ}
  {ν : Measure (ι → ℂ)} {h : X → ℂ}

/-- The value of a chart lift away from the chart is irrelevant to
measurability for the pushed-forward coordinate measure. -/
theorem holomorphicClass_measurable (ν : Measure (ι → ℂ))
    (sub : ball z R ⊆ (a.e i).source) (hh : h ∈ a.holomorphicClass i (ball z R)) :
    AEStronglyMeasurable h ((ν.restrict (ball z R)).map (a.e i)) := by
  obtain ⟨H,reg,rfl⟩ := hh
  let S := a.e i '' ball z R
  have ms : MeasurableSet S := ((a.e i).isOpen_image_of_subset_source isOpen_ball sub).measurableSet
  have meas := ((a.e i).continuousOn.mono sub).aemeasurable (μ := ν) measurableSet_ball
  have support : ∀ᵐ x ∂(ν.restrict (ball z R)).map (a.e i), x ∈ S := by
    apply (ae_map_iff (p := fun x => x ∈ S) meas ms).mpr
    exact (ae_restrict_mem measurableSet_ball).mono fun _ hy => mem_image_of_mem _ hy
  have cont : ContinuousOn (H ∘ (a.e i).symm) S := by
    rintro _ ⟨y,hy,rfl⟩
    have at_y : ContinuousAt H ((a.e i).symm (a.e i y)) := by
      rw [(a.e i).left_inv (sub hy)]
      exact (reg _ hy).continuousAt
    exact (at_y.comp ((a.e i).symm.continuousAt ((a.e i).map_source (sub hy)))).continuousWithinAt
  rw [← Measure.restrict_eq_self_of_ae_mem support]
  exact cont.aestronglyMeasurable ms

variable [DecidableEq ι] [ν.IsAddHaarMeasure] [CompactSpace X] {k : a.Potential}

/-- The only analytic estimate supplied here is the external nonsingular
∂̄ solve. The input h has positive mass and need not be a minimizer. -/
theorem chart_approximation (solve : DbarL2 ν) (hn : 0 < Fintype.card ι) (sm : k.Smooth)
    (hr : 0 < R) (sub : ball z R ⊆ (a.e i).source) (hq : q ∈ a.e i '' ball z R)
    (hc : 0 < c) (hl : 0 < l) (hb : b ≤ 2)
    (hh : h ∈ a.holomorphicClass i (ball z R)) (val : h q = 1) :
    let μ := (ν.restrict (ball z R)).map (a.e i)
    let φ x := c*l^2 * k.v i ((a.e i).symm x)
    (∀ᵐ x ∂μ, h x ≠ 0) → 0 < extremalMass μ φ q 0 b h →
    QuotientApproximation (weightMeasure μ (extremalDensity μ φ q 0 b h))
      (fun x y => l * k.chartDistance x y) (a.holomorphicClass i (ball z R)) h (1/c/2) := by
  obtain ⟨p,hp,rfl⟩ := hq
  have mh := holomorphicClass_measurable ν sub hh
  obtain ⟨H,reg,rfl⟩ := hh
  have center := (a.e i).left_inv (sub hp)
  rw [Function.comp_apply,center] at val
  intro μ φ nz pos v g hv hg nn slope
  let W := scaledWeight φ (a.e i p) 0 b (H ∘ (a.e i).symm)
  let w := scaledWeight (fun y => c*l^2 * k.v i y) p 0 b H
  have iw : Integrable W μ := Integrable.of_integral_ne_zero pos.ne'
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hg.pow 2).continuousOn
  have ig := iw.bdd_mul (hg.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => hB x (mem_univ x))
  have pull (y) (hy : y ∈ ball z R) :
      g (a.e i y)^2 * W (a.e i y) = g (a.e i y)^2 * w y := by
    simp only [W,w,scaledWeight_apply,φ,Function.comp_apply,(a.e i).left_inv (sub hy),center]
  obtain ⟨int,energy⟩ := integral_chart_transfer (a := a) (ν := ν) (i := i)
    (g := fun x => g x ^ 2 * W x) measurableSet_ball sub pull
  obtain ⟨f,df,ie,le⟩ := Potential.correct_slope solve hn sm hr sub hp hc hl hb reg
    (val.trans_ne one_ne_zero) hv hg nn slope (int.mp ig)
  let F := f ∘ (a.e i).symm
  let ρ (x : X) := Real.exp (-dbarWeight (k.v i ∘ (a.e i).symm) (a.e i p)
    (H ∘ (a.e i).symm) (c*l^2) b 0 x)
  let E (x : X) := ‖H ((a.e i).symm x) * (v x : ℂ) - F x‖^2 * ρ x
  have err (y) (hy : y ∈ ball z R) :
      E (a.e i y) = ‖H y * (v (a.e i y) : ℂ) - f y‖ ^ 2 *
        Real.exp (-dbarWeight (k.v i) p H (c*l^2) b 0 y) := by
    simp only [E,F,ρ,dbarWeight,Function.comp_apply,(a.e i).left_inv (sub hy),center]
  obtain ⟨ifin,cost⟩ := integral_chart_transfer (a := a) (i := i) (ν := ν)
    measurableSet_ball sub err
  have hf : F ∈ a.holomorphicClass i (ball z R) := ⟨f,df,rfl⟩
  have eq : ∀ᵐ x ∂μ, ‖H ((a.e i).symm x)‖ ^ 2 * ρ x = W x := by
    filter_upwards [nz] with x hx
    exact dbarWeight_cancel (k.v i ∘ (a.e i).symm) (a.e i p) (c*l^2) b hx
  refine ⟨F,hf,quotient_transfer hv hg (holomorphicClass_measurable ν sub hf) mh
    (scaledWeight_nonneg _ _ _ _ _) iw pos nz eq (ifin.mpr ie) ?_⟩
  exact cost.trans_le (le.trans_eq (congrArg (fun t => 1/c/2 * t) energy.symm))

end Kahler.ComplexCover
