module

public import Kahler.PathDistance.MabuchiLevel
public import Kahler.PathDistance.D1Reparam
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Changes of time for the projected Mabuchi length

An increasing clock may be constant on whole subintervals. The length
formula only uses agreement on the interior of the traversed interval, so
a joined path can change its local representative at the junction.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential.DarvasPath
open MeasureTheory Set Filter
open scoped Topology ContDiff

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover I κ X} {b : a.Potential} {ν : Measure (I → ℂ)} [ν.IsAddHaarMeasure]

omit [CompactSpace X] [Nonempty X] in
/-- A local change of parameter multiplies the standard deviation of
the velocity by the absolute value of the derivative. -/
theorem mabuchiSpeed_reparam (q p : b.DarvasPath ν) {t : ℝ} (ht : t ∈ Icc 0 1)
    {ρ : ℝ → ℝ} (reg : DifferentiableAt ℝ ρ t) (image : MapsTo ρ (Icc 0 1) (Icc 0 1))
    (pot : ∀ᶠ s in 𝓝[Icc (0:ℝ) 1] t, q.φ s = p.φ (ρ s)) (met : q.u t = p.u (ρ t)) :
    q.mabuchiSpeed t = p.mabuchiSpeed (ρ t) * |_root_.deriv ρ t| := by
  have vel (x : X) : q.velocity t x = p.velocity (ρ t) x * _root_.deriv ρ t := by
    have d : HasDerivWithinAt (fun s => q.φ s x)
        (p.velocity (ρ t) x * _root_.deriv ρ t) (Icc 0 1) t :=
      ((p.deriv _ (image ht) x).comp t reg.hasDerivAt.hasDerivWithinAt image
        ).congr_of_eventuallyEq_of_mem (pot.mono fun _ he => congrFun he x) ht
    have u := uniqueDiffOn_Icc zero_lt_one t ht
    exact ((q.deriv t ht x).derivWithin u).symm.trans (d.derivWithin u)
  have cent (x : X) : q.centeredVelocity t x =
      p.centeredVelocity (ρ t) x * _root_.deriv ρ t := by
    simp only [centeredVelocity,met,vel,integral_mul_const,sub_mul]
  simp only [mabuchiSpeed,met,cent,mul_pow,integral_mul_const]
  rw [Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _),Real.sqrt_sq_eq_abs]

/-- A nondecreasing clock traversing the full path on a subinterval
preserves its length on that subinterval. -/
theorem mabuchiLength_piece (q p : b.DarvasPath ν) {l r : ℝ}
    (hl : 0 ≤ l) (hr : r ≤ 1) (lt : l < r)
    {ρ : ℝ → ℝ} (reg : ContDiff ℝ ∞ ρ) (mono : Monotone ρ)
    (image : MapsTo ρ (Icc 0 1) (Icc 0 1)) (start : ρ l = 0) (finish : ρ r = 1)
    (pot : ∀ t ∈ Ioo l r, q.φ t = p.φ (ρ t))
    (met : ∀ t ∈ Ioo l r, q.u t = p.u (ρ t)) :
    (∫ t in l..r, q.mabuchiSpeed t) = p.mabuchiLength := by
  have sub : Icc l r ⊆ Icc 0 1 := Icc_subset_Icc hl hr
  have ct : ContinuousOn p.mabuchiSpeed (ρ '' uIcc l r) := by
    rw [uIcc_of_le lt.le]
    exact p.continuous_mabuchiSpeed.mono (image.mono_left sub).image_subset
  have eq := intervalIntegral.integral_comp_mul_deriv'
    (fun t _ => (reg.differentiable (by simp) t).hasDerivAt)
    (reg.continuous_deriv (by simp)).continuousOn ct
  rw [start,finish] at eq
  refine Eq.trans (intervalIntegral.integral_congr_Ioo_of_le lt.le ?_) eq
  intro t ht
  have obs := (isOpen_Ioo.eventually_mem ht).filter_mono
    (nhdsWithin_le_nhds (s := Icc (0:ℝ) 1))
  rw [q.mabuchiSpeed_reparam p (sub (Ioo_subset_Icc_self ht))
    (reg.differentiable (by simp) t) image (obs.mono pot) (met t ht),
    abs_of_nonneg mono.deriv_nonneg]
  rfl

theorem reverse_zero (p : b.DarvasPath ν) (hp : p.LevelZero) :
    ∃ q : b.DarvasPath ν, q.φ 0 = p.φ 1 ∧ q.φ 1 = p.φ 0 ∧
      q.mabuchiLength = p.mabuchiLength ∧ q.LevelZero := by
  have map : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have reg : ContDiff ℝ ∞ (fun t : ℝ => 1 - t) := contDiff_const.sub contDiff_id
  obtain ⟨q,e,m,_⟩ := p.reparam reg map
  refine ⟨q,by simp [e],by simp [e],?_,fun t ht => ?_⟩
  · have speed (t : ℝ) (ht : t ∈ Icc 0 1) :
        q.mabuchiSpeed t = p.mabuchiSpeed (1 - t) := by
      rw [q.mabuchiSpeed_reparam p ht (reg.differentiable (by simp) t) map
        (Eventually.of_forall fun s => congrFun e s) (congrFun m t)]
      simp
    have eq : q.mabuchiLength = ∫ t in (0:ℝ)..1, p.mabuchiSpeed (1 - t) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      exact speed
    rw [eq,intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
    rfl
  · rw [energy,e,m]
    exact hp _ (map ht)

end Kahler.ComplexCover.Potential.DarvasPath
