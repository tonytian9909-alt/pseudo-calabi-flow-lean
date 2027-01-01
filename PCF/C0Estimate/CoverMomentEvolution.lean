module

public import PCF.C0Estimate.CoverMomentStatic
public import PCF.Dissipation.Energy
public import PCF.W1pEstimate.Evolution.CoverForward
import Mathlib.Tactic.Ring

/-! # Evolution of the density and first variations on a fixed background

The time derivative of F uses the existing forward chart and its velocity
identity. All spatially constant offsets disappear from the Laplacian.
Only the values of the potential and log density have to be continuous through
an endpoint. Time derivatives are taken on the interior.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.Model.InCharts
open Kahler ContinuationEstimates Set MeasureTheory TimeIntegral
open scoped Matrix.Norms.Operator

variable {H M κ : Type*} [MetricSpace M] {m : Model H M}
  {a : ComplexCover (Fin m.n) κ M} (d : m.InCharts a) {φ : ℝ → H} {I : Set ℝ} {t : ℝ}

/-- Endpoint regularity in fixed coordinates. The interior joint
regularity is already part of `InCharts`. -/
structure MetricBoundary (d : m.InCharts a) : Prop where
  potential : ∀ φ I, m.smooth φ I → ∀ i, ContinuousOn
    (fun z : ℝ × (Fin m.n → ℂ) => (d.u (φ z.1)).v i z.2) (I ×ˢ (a.e i).source)
  metric : ∀ φ I, m.smooth φ I → ∀ i, ContinuousOn
    (fun z : ℝ × (Fin m.n → ℂ) => (d.u (φ z.1)).metric i z.2) (I ×ˢ (a.e i).source)

theorem joint_potential_of_metric (endpoints : d.MetricBoundary) (hs : m.smooth φ I) :
    ContinuousOn (Function.uncurry fun t => m.potential (φ t)) (I ×ˢ univ) := by
  apply a.time_continuousOn
  intro i
  refine ((endpoints.potential φ I hs i).sub
    ((d.b.smooth i).continuousOn.comp continuousOn_snd (fun _ hz => hz.2))).congr ?_
  intro z hz
  exact (d.represents _ i _ hz.2).symm

/-- This also supplies continuity on the compact windows used in the
initial density bound. -/
theorem joint_density_of_metric (endpoints : d.MetricBoundary) (hs : m.smooth φ I) :
    ContinuousOn (Function.uncurry fun t => m.F (φ t)) (I ×ˢ univ) := by
  apply a.time_continuousOn
  intro i
  have det : Continuous (fun A : Matrix (Fin m.n) (Fin m.n) ℂ => A.det.re) :=
    Complex.continuous_re.comp continuous_id.matrix_det
  have moving := det.comp_continuousOn (endpoints.metric φ I hs i)
  have fixed : ContinuousOn (fun z : ℝ × (Fin m.n → ℂ) => d.b.density i z.2)
      (I ×ˢ (a.e i).source) :=
    (d.b.continuous_density i).comp continuousOn_snd (fun _ hz => hz.2)
  refine ((moving.log (fun _ hz => ((d.u _).density_pos i _ hz.2).ne')).sub
    (fixed.log (fun _ hz => (d.b.density_pos i _ hz.2).ne'))).congr ?_
  intro z hz
  change m.F (φ z.1) (a.e i z.2) = _
  rw [← d.density]
  exact d.b.ratio_log _ hz.2

/-- Exactly the two observables needed on closed windows. Continuity
can come either from chart data or from a strong solution. -/
structure ThroughBoundary (_d : m.InCharts a) : Prop where
  potential : ∀ φ I, m.smooth φ I →
    ContinuousOn (Function.uncurry fun t => m.potential (φ t)) (I ×ˢ univ)
  density : ∀ φ I, m.smooth φ I →
    ContinuousOn (Function.uncurry fun t => m.F (φ t)) (I ×ˢ univ)

theorem throughBoundary (h : d.MetricBoundary) : d.ThroughBoundary :=
  ⟨fun _ _ => d.joint_potential_of_metric h, fun _ _ => d.joint_density_of_metric h⟩

include d

theorem jointF_one (hs : m.smooth φ I) (i : κ) :
    ContDiffOn ℝ 1 (Function.uncurry fun t y => m.F (φ t) (a.e i y))
      (interior I ×ˢ (a.e i).source) := by
  simp_rw [← d.density]
  exact (d.b.joint_ratio _ isOpen_interior (d.joint φ I hs) i).of_le one_le_two

theorem jointPotential_one (hs : m.smooth φ I) (i : κ) :
    ContDiffOn ℝ 1 (Function.uncurry fun t y => m.potential (φ t) (a.e i y))
      (interior I ×ˢ (a.e i).source) :=
  ((d.family.path d.pressure_one φ).joint_phi isOpen_interior (d.joint φ I hs) i).of_le
    (by norm_num)

theorem density_deriv (sol : m.Solution φ I) (ht : t ∈ interior I) (x : M) :
    HasDerivAt (fun r => m.F (φ r) x) (m.lapV d.lapF (φ t) x) t := by
  let path := d.family.path d.pressure_one φ
  obtain ⟨joint, atTime⟩ := d.solves sol
  obtain ⟨v⟩ := atTime t ht
  let q := v.forwardChart isOpen_interior joint ht x
  have dh := q.d_log.congr_of_eventuallyEq (v.forward_log isOpen_interior joint ht x)
  have dens : path.F = fun r => m.F (φ r) := funext fun r => d.density (φ r)
  change HasDerivAt (fun r => path.F r x) _ t at dh
  rw [dens] at dh
  have lap : q.s.lap q.s.F = d.lapF (φ t) x := by
    unfold lapF
    rw [← d.b.frame_lap _ (d.smoothF (φ t)) x, ← d.density]
    have e := ComplexHessian.gram_congr q.s.X q.s.Y (d.b.frame_F (d.u (φ t)) x)
    unfold NormalPair.lap ScalarHessian.lap
    exact Finset.sum_congr rfl fun i _ => congrArg (fun A => q.s.w i * (A i i).re) e
  rw [lap, ← add_sub_assoc] at dh
  rw [lapV, d.ricci]
  exact dh

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (ν : Measure (Fin m.n → ℂ)) [haar : ν.IsAddHaarMeasure] (mean : d.Mean ν)
include mean

/-- Differentiate any scalar observable on a compact fixed background.
Matching the integrand and velocity with the flow is the only
observable-specific part. -/
theorem integral_variation (f g : H → M → ℝ)
    (continuous : ∀ φ I, m.smooth φ I →
      ContinuousOn (Function.uncurry fun r => f (φ r)) (I ×ˢ univ))
    (regular : ∀ φ I, m.smooth φ I → ∀ i,
      ContDiffOn ℝ 1 (Function.uncurry fun r y => f (φ r) (a.e i y))
        (interior I ×ˢ (a.e i).source))
    (pointwise : ∀ φ I, m.Solution φ I → ∀ t ∈ interior I, ∀ x,
      HasDerivAt (fun r => f (φ r) x) (g (φ t) x) t) :
    Variation m (fun h => m.mean (f h)) (fun h => m.mean (g h)) := by
  intro φ I sol s t sub
  have cont := continuous φ I sol.1
  have diff := a.time_regular (φ := fun r => f (φ r)) (I := I) (regular φ I sol.1)
  unfold Mean at mean
  simp only [Function.comp_def, mean]
  constructor
  · exact (continuousOn_integral_of_compact_support (μ := d.b.probability ν)
      isCompact_univ cont (fun _ _ _ hx => absurd (mem_univ _) hx)).mono sub
  intro r hr
  have inside : Ioo s t ⊆ interior I :=
    interior_maximal (Ioo_subset_Icc_self.trans sub) isOpen_Ioo
  have e : (fun x => g (φ r) x) = speed (fun z => f (φ z)) r :=
    funext fun x => (pointwise φ I sol r (inside hr) x).deriv.symm
  rw [e]
  exact integral_deriv cont diff.2.1
    (fun z hz x => (diff.2.2 z hz x).hasDerivAt) (inside hr)

end PCF.Flow.Model.InCharts
