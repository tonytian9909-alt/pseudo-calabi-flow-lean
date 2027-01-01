module

public import PCF.Equation.Poisson.CanonicalKernel
public import Kahler.Parabolic.FrozenCauchy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Uniqueness for the frozen heat equation

The Dirichlet inequality extends from realized metrics by continuity in
the coefficients. At fixed coefficients the weighted square integral can
be differentiated in the weak space alone. No heat estimates are needed.
-/
@[expose] public section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory Set WeightedAverage

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] {u : E}

theorem integral_mul_lap_nonpos (hu : u ∈ c.domain) (v : E) :
    c.integralAt ν u (c.scalar (ι v) * c.scalar (c.lap u v)) ≤ 0 := by
  let := c.completeStrong
  have ct : ContinuousOn (fun w => c.integralAt ν w (c.scalar (ι v) * c.scalar (c.lap w v)))
      c.domain :=
    (c.continuous_integralAt ν).clm_apply (continuousOn_const.mul (c.continuous_scalar_lap v))
  apply ContinuousWithinAt.closure_le (c.dense_realized hu)
    ((ct u hu).mono (show c.realized ⊆ c.domain from fun _ h => h.1)) continuousWithinAt_const
  rintro w ⟨hw,g,rep⟩
  rw [c.integral_represents ν hw rep]
  simp_rw [mul_apply, scalar_apply, c.lap_represents hw rep]
  apply neg_nonneg.mp
  refine le_trans ?_ (g.energy_lap c.coordinates.pieces ν (c.coordinates.regular v)).le
  exact integral_nonneg fun _ => sq_nonneg _

/-- Strict positivity of the density and full support detect a zero field. -/
theorem eq_zero_of_integral_square_nonpos (u : E) {v : E}
    (h : c.integralAt ν u (c.scalar (ι v) * c.scalar (ι v)) ≤ 0) : v = 0 := by
  let f := c.scalar (ι v)
  let w := c.scalar (c.canonicalLog u)
  let q := fun x => Real.exp (w x) * (f x * f x)
  have ct : Continuous q := w.continuous.rexp.mul (f.continuous.mul f.continuous)
  have hi := ct.integrable_of_hasCompactSupport (μ := c.family.b.probability ν)
    (HasCompactSupport.of_compactSpace _)
  have nn (x : X) : 0 ≤ q x := mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)
  rw [integralAt, functional_apply] at h
  have hz : (∫ x, q x ∂c.family.b.probability ν) = 0 := le_antisymm h (integral_nonneg nn)
  have ae := (integral_eq_zero_iff_of_nonneg nn hi).mp hz
  have eq := (ct.ae_eq_iff_eq _ continuous_zero).mp ae
  apply c.coordinates.injective
  rw [map_zero]
  apply c.lower.sep
  intro x
  rw [map_zero]
  have hx : Real.exp (w x) * (f x * f x) = 0 := congrFun eq x
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (Real.exp_pos _).ne')

variable {T : ℝ} {v : ℝ → E}

/-- The energy is nonincreasing on the closed time interval for any initial value. -/
theorem frozen_energy_antitone (hu : u ∈ c.domain) {z : E}
    (s : Parabolic.Solves ι (c.lap u) T z 0 v) :
    AntitoneOn (fun t => c.integralAt ν u (c.scalar (ι (v t)) * c.scalar (ι (v t)))) (Icc 0 T) := by
  let f := fun t => c.scalar (ι (v t))
  have cf : ContinuousOn f (Icc 0 T) :=
    c.scalar.continuous.comp_continuousOn (ι.continuous.comp_continuousOn s.cont)
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun t => 2 * c.integralAt ν u (f t * c.scalar (c.lap u (v t))))
    (convex_Icc _ _) ((c.integralAt ν u).continuous.comp_continuousOn (cf.mul cf)) ?_
    (fun t _ => mul_nonpos_of_nonneg_of_nonpos zero_le_two (c.integral_mul_lap_nonpos ν hu (v t)))
  intro t ht
  have df : HasDerivWithinAt f (c.scalar (c.lap u (v t))) (Icc 0 T) t := by
    simpa only [Pi.zero_apply, add_zero] using!
      c.scalar.hasFDerivAt.comp_hasDerivWithinAt t (s.deriv t (interior_subset ht))
  have d := (c.integralAt ν u).hasFDerivAt.comp_hasDerivWithinAt t (df.mul df)
  simpa only [map_add, mul_comm (c.scalar (c.lap u (v t))) (f t), two_mul] using!
    d.mono interior_subset

include ν

theorem frozen_zero (hu : u ∈ c.domain) (ht : 0 < T)
    (s : Parabolic.Solves ι (c.lap u) T 0 0 v) : EqOn v 0 (Icc 0 T) := by
  intro t h
  have bound := c.frozen_energy_antitone ν hu s (left_mem_Icc.mpr ht.le) h h.1
  apply c.eq_zero_of_integral_square_nonpos ν u
  simpa only [s.initial, map_zero, mul_zero] using bound

theorem frozen_rigid (hu : u ∈ c.domain) : Parabolic.ZeroUnique ι (c.lap u) :=
  fun _ ht _ sol => c.frozen_zero ν hu ht sol

end PCF.Flow.CoverChart
