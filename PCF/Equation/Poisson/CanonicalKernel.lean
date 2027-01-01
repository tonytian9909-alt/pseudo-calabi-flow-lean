module

public import PCF.Equation.Poisson.CanonicalLaplacian
public import Kahler.Energy.CoverAubinCompletion
public import Kahler.TraceKernel

/-! # Conservation of volume and the kernel at a strong potential

Approximate only the coefficients. For a fixed test direction the
integrated trace estimate uses the same background length and probability
measure throughout. A local bound on the log density suffices to pass to
the limit. The free parameter is sent to infinity *after* this passage.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory Set WeightedAverage
open scoped Topology

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

/-- The unnormalized integral. Unit mass on the admissible set is a theorem. -/
def integralAt (u : E) : C(X,ℝ) →L[ℝ] ℝ :=
  functional (c.family.b.probability ν) (c.scalar (c.canonicalLog u))

theorem continuous_integralAt : ContinuousOn (c.integralAt ν) c.domain :=
  (functional_smooth (c.family.b.probability ν)).continuous.comp_continuousOn
    (c.scalar.continuous.comp_continuousOn c.smooth_canonicalLog.continuousOn)

theorem integral_represents {u : E} (hu : u ∈ c.domain) {g : a.Potential}
    (rep : c.family.b.Represents g (c.scalar (ι u))) (f : C(X,ℝ)) :
    c.integralAt ν u f = ∫ x, f x ∂g.probability ν :=
  rep.functional_eq c.coordinates.pieces ν (funext fun x =>
    (congrFun rep.relativeDensity_eq_ratio.symm x).trans (c.canonicalLog_apply hu x).symm) f

variable [CompleteSpace E] {u : E}

theorem integral_one (hu : u ∈ c.domain) : c.integralAt ν u 1 = 1 := by
  have ct : ContinuousOn (fun w => c.integralAt ν w 1) c.domain :=
    (c.continuous_integralAt ν).clm_apply continuousOn_const
  apply ((ct _ hu).mono (show c.realized ⊆ c.domain from fun _ h => h.1)).eq_const_of_mem_closure
    (c.dense_realized hu)
  rintro w ⟨hw,g,rep⟩
  rw [c.integral_represents ν hw rep]
  simp

omit [MeasurableSpace X] [BorelSpace X] [Nonempty X] [CompleteSpace E] in
theorem continuous_scalar_lap (v : E) :
    ContinuousOn (fun w => c.scalar (c.lap w v)) c.domain :=
  c.scalar.continuous.comp_continuousOn (c.smooth_lap.continuousOn.clm_apply continuousOn_const)

theorem integral_lap (hu : u ∈ c.domain) (v : E) :
    c.integralAt ν u (c.scalar (c.lap u v)) = 0 := by
  have ct : ContinuousOn (fun w => c.integralAt ν w (c.scalar (c.lap w v))) c.domain :=
    (c.continuous_integralAt ν).clm_apply (c.continuous_scalar_lap v)
  apply ((ct _ hu).mono (show c.realized ⊆ c.domain from fun _ h => h.1)).eq_const_of_mem_closure
    (c.dense_realized hu)
  rintro w ⟨hw,g,rep⟩
  rw [c.integral_represents ν hw rep]
  simp_rw [scalar_apply, c.lap_represents hw rep]
  exact g.mean_lap c.coordinates.pieces ν (c.coordinates.regular v)

include ν

theorem constant_lap_eq_zero (hu : u ∈ c.domain) (v : E) (k : ℝ)
    (e : c.lap u v = k • ι c.unit) : k = 0 := by
  have h := c.integral_lap ν hu v
  rwa [e, map_smul, c.scalar_unit, map_smul, c.integral_one ν hu, smul_eq_mul, mul_one] at h


/-- Only a neighborhood of `u` is used, so the argument requires no uniform
ellipticity or density bound over the positive cone. -/
theorem length_bound (hu : u ∈ c.domain) (v : E) (hz : c.lap u v = 0)
    {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt r * (∫ x, c.family.b.length (c.scalar (ι v)) x ∂c.family.b.probability ν) ≤
      (Fintype.card (Fin n) : ℝ) := by
  let f := c.scalar (ι v)
  let B := ‖c.scalar (c.canonicalLog u)‖ + 1
  let V := c.domain ∩ (fun y => ‖c.scalar (c.canonicalLog y)‖) ⁻¹' Iio B
  have op : IsOpen V := (c.scalar.continuous.comp_continuousOn
    c.smooth_canonicalLog.continuousOn).norm.isOpen_inter_preimage c.open_domain isOpen_Iio
  have mem : u ∈ V := ⟨hu, lt_add_one _⟩
  let R := fun w => (Fintype.card (Fin n) : ℝ) +
    r * Real.exp B * (-(c.integralAt ν w (f * c.scalar (c.lap w v))))
  have cont : ContinuousOn R c.domain := continuousOn_const.add (continuousOn_const.mul
    ((c.continuous_integralAt ν).clm_apply (continuousOn_const.mul (c.continuous_scalar_lap v))).neg)
  have val : R u = (Fintype.card (Fin n) : ℝ) := by simp [R,hz]
  rw [← val]
  apply ContinuousWithinAt.closure_le (op.inter_closure ⟨mem, c.dense_realized hu⟩)
    continuousWithinAt_const ((cont u hu).mono fun _ h => h.1.1)
  rintro w ⟨⟨hw,hwB⟩,_,g,rep⟩
  have low : ∀ x, -B ≤ c.family.b.ratio g x := by
    intro x
    rw [← rep.relativeDensity_eq_ratio]
    erw [← c.canonicalLog_apply hw]
    exact (abs_le.mp ((show |c.ev x (c.canonicalLog w)| ≤ ‖c.scalar (c.canonicalLog w)‖ from
      (c.scalar (c.canonicalLog w)).norm_coe_le_norm x).trans (le_of_lt hwB))).1
  dsimp only [R]
  rw [c.integral_represents ν hw rep]
  simp_rw [mul_apply, scalar_apply, c.lap_represents hw rep]
  exact rep.length_le_lap c.coordinates.pieces ν (c.coordinates.regular v) low hr

theorem lap_kernel (hu : u ∈ c.domain) (v : E) (k : ℝ)
    (e : c.lap u v = k • ι c.unit) : ∃ t : ℝ, v = t • c.unit := by
  rw [c.constant_lap_eq_zero ν hu v k e, zero_smul] at e
  have h := c.distance.constant_of_length_bound ν (c.coordinates.regular v)
    (fun _ hr => c.length_bound ν hu v e hr)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨c.ev x₀ (ι v), c.coordinates.injective (c.lower.sep _ _ fun x => ?_)⟩
  rw [map_smul, map_smul, c.ev_unit, smul_eq_mul, mul_one]
  exact h x x₀

end PCF.Flow.CoverChart

