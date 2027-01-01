module

public import PCF.Dissipation.CoverEnergyVariation
public import PCF.W1pEstimate.Static.CoverBounds
public import PCF.W1pEstimate.Static.MomentOscillation
import Mathlib.Tactic.Linarith

/-! # Static bounds before the waiting time

The second density moment supplies two oscillation estimates. The
Aubin–Mabuchi normalization places zero between the two averages of
the potential. The pressure has both signs by its own normalization.
Neither estimate requires a pointwise bound for the log density.
-/
@[expose] public section
namespace PCF.Flow.Model.InCharts
open Kahler MeasureTheory ContinuationEstimates.Static

variable {H M κ : Type*} [MetricSpace M] {m : Model H M}
  {a : ComplexCover (Fin m.n) κ M} (d : m.InCharts a)
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (ν : Measure (Fin m.n → ℂ)) [haar : ν.IsAddHaarMeasure] (mean : d.Mean ν)
include mean

theorem zeroth_of_moment (normal : d.Normalized ν)
    (hp : UniformMovingPoincare (d.b.energyFamily a.cutoffs ν))
    (hs : UniformMovingSobolev m.n (d.b.energyFamily a.cutoffs ν))
    {B : ℝ} (hb : 0 < B) :
    ∃ U D : ℝ, 0 ≤ U ∧ 0 ≤ D ∧ ∀ h, m.moment h ≤ B →
      ∀ x, |m.potential h x| ≤ U ∧ |m.P h x| ≤ D := by
  obtain ⟨C, hc, ric⟩ := d.b.uniform_ricci
  obtain ⟨U, D, hu, hd, bound⟩ := uniform_oscillation_of_moment hp hs d.b.origin
    (d.b.origin_volume a.cutoffs ν) (d.b.origin_log a.cutoffs ν) hb hc m.Rbar
  refine ⟨U, D, hu, hd, ?_⟩
  intro h hm x
  have mom : (d.b.energyFamily a.cutoffs ν (d.represents h).member).densityMoment 2 ≤ B := by
    change (∫ z, Real.exp (2 * d.b.ratio (d.u h) z) ∂d.b.probability ν) ≤ B
    rwa [d.density, ← mean]
  have eq (z : M) : (d.u h).laplacian (m.P h) z =
      m.Rbar - (d.b.frame (d.u h) z).traceRicci := by
    rw [← d.ricci, d.poisson h _ (m.equation h)]
  have osc := bound _ mom _ _ _ _ _ (.energy a.cutoffs ν (d.represents h)
    (fun i => (d.pressure h i).of_le (by norm_num)) eq
    (fun z => d.b.frame_ricci_bound (d.u h) z (ric _ z)))
  constructor
  · have bounds := (d.represents h).energy_bounds a.cutoffs ν
    rw [normal h] at bounds
    have dev (u : a.Potential) := deviation_le_oscillation (μ := u.probability ν)
      (d.contPotential h) (fun i j => (osc i j).1) x
    apply abs_le.mpr
    constructor
    · linarith only [bounds.2, (abs_le.mp (dev d.b)).1]
    · linarith only [bounds.1, (abs_le.mp (dev (d.u h))).2]
  · obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := m.signs h
    apply abs_le.mpr
    constructor
    · linarith only [hz, (abs_le.mp (osc x z).2).1]
    · linarith only [hy, (abs_le.mp (osc x y).2).2]

/-- Jensen's inequality (3.24) with p = 2, against the moving probability. -/
theorem entropy_le_log_moment (h : H) : |m.entropy h| ≤ Real.log (m.moment h) := by
  have cmp : PCF.Estimates.MeanComparison m.mean Continuous := by
    intro f g k r s t hf hg hk e
    rw [mean, mean, mean]
    exact compact_comparison _ f g k r s t hf hg hk e
  have cf := d.contF h
  have nn : 0 ≤ m.entropy h := PCF.Estimates.entropy_nonneg cmp (F := m.F h)
    cf.rexp continuous_const (cf.rexp.mul cf) (d.sameMass ν mean h).ge
  have mass : m.mean (fun x => Real.exp (m.F h x)) = 1 := by
    rw [d.sameMass ν mean, mean]
    simp
  have hi := PCF.Estimates.weighted_jensen cmp (w := fun x => Real.exp (m.F h x))
    (v := m.F h) (θ := 1) (L := m.moment h) cf.rexp (cf.rexp.mul cf)
    (cf.rexp.mul (continuous_const.mul cf).rexp) (fun _ => (Real.exp_pos _).le)
    (by rw [mass]; exact zero_lt_one)
    (by simp only [moment, momentAt, two_mul, Real.exp_add, one_mul, le_refl])
  rw [abs_of_nonneg nn]
  simpa only [entropy, mass, div_one, one_mul, Real.log_one, sub_zero] using hi

theorem entropy_le_moment (h : H) : |m.entropy h| ≤ m.moment h := by
  have p : 0 < m.moment h := by
    rw [moment, momentAt, mean]
    exact compact_integral_pos _ (continuous_const.mul (d.contF h)).rexp (fun _ => Real.exp_pos _)
  exact (d.entropy_le_log_moment ν mean h).trans
    ((Real.log_le_sub_one_of_pos p).trans (sub_le_self _ zero_le_one))

end PCF.Flow.Model.InCharts
