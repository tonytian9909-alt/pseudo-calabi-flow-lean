module

public import Kahler.Sobolev.MovingPoincare

/-! # Continuity of the functionals in the moving inequalities

The test function is held fixed. Membership in the energy domain is
deliberately separate from closedness of the numerical inequalities.
Only the log density and the gradient length on the chosen test have to
be jointly continuous. No topology on the family of tests is used.
-/
@[expose] public section
namespace Kahler.MovingSlice
open Set MeasureTheory

variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} (a : H → MovingSlice ν)

theorem integrable_grad_sq {f : X → ℝ}
    (hg : Continuous (fun z : H × X => (a z.1).grad f z.2)) (h : H) :
    Integrable (fun x => ((a h).grad f x)^2) (a h).volume := by
  have c : Continuous ((a h).grad f) := hg.comp (continuous_const.prodMk continuous_id)
  exact (c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable [IsFiniteMeasure ν] (hF : Continuous (fun z : H × X => (a z.1).F z.2))
  {f : X → ℝ} (hf : Continuous f) (hg : Continuous (fun z : H × X => (a z.1).grad f z.2))
  {χ : ℝ} (hχ : 1 < χ)

private theorem continuous_integral {g : H → X → ℝ}
    (h : Continuous (fun z : H × X => g z.1 z.2)) :
    Continuous (fun t => ∫ x, g t x ∂ν) :=
  continuousOn_univ.mp (continuousOn_integral_of_compact_support (μ := ν)
    isCompact_univ h.continuousOn (fun _ x _ hx => hx (mem_univ x) |>.elim))

include hF

theorem continuous_densityMoment (p : ℝ) :
    Continuous (fun h => (a h).densityMoment p) :=
  continuous_integral (g := fun h x => Real.exp (p * (a h).F x)) (continuous_const.mul hF).rexp

/-- The integrand and the volume are both allowed to vary with the parameter. -/
theorem continuous_volume_integral {g : H → X → ℝ}
    (h : Continuous (fun z : H × X => g z.1 z.2)) :
    Continuous (fun t => ∫ x, g t x ∂(a t).volume) := by
  simp_rw [integral_volume]
  exact continuous_integral (g := fun t x => Real.exp ((a t).F x) * g t x) (hF.rexp.mul h)

include hg in
theorem continuous_energy : Continuous (fun h => (a h).energy f) :=
  continuous_volume_integral a hF (g := fun h x => ((a h).grad f x)^2) (hg.pow 2)

include hf

theorem continuous_mean : Continuous (fun h => ∫ x, f x ∂(a h).volume) :=
  continuous_volume_integral a hF (g := fun _ => f) (hf.comp continuous_snd)

theorem continuous_variance :
    Continuous (fun h => ∫ x, (f x - ∫ y, f y ∂(a h).volume)^2 ∂(a h).volume) :=
  continuous_volume_integral a hF
    (g := fun h x => (f x - ∫ y, f y ∂(a h).volume)^2)
    (((hf.comp continuous_snd).sub ((continuous_mean a hF hf).comp continuous_fst)).pow 2)

theorem continuous_moment {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun h => moment (a h).volume p (fun x => |f x|)) :=
  continuous_mean a hF ((Real.continuous_rpow_const hp).comp hf.abs)

include hχ in
theorem continuous_sobolev_lhs :
    Continuous (fun h => (moment (a h).volume (2*χ) (fun x => |f x|)) ^ χ⁻¹) := by
  have pos := (zero_lt_one.trans hχ).le
  exact (Real.continuous_rpow_const (inv_nonneg.mpr pos)).comp
    (continuous_moment a hF hf (mul_nonneg zero_le_two pos))

include hg

theorem continuous_sobolev_rhs (C : ℝ) :
    Continuous (fun h => C * ((a h).energy f + ∫ x, (f x)^2 ∂(a h).volume)) :=
  continuous_const.mul ((continuous_energy a hF hg).add (continuous_mean a hF (hf.pow 2)))

theorem isClosed_poincare (C : ℝ) :
    IsClosed {h | (∫ x, (f x - ∫ y, f y ∂(a h).volume)^2 ∂(a h).volume) ≤
      C * (a h).energy f} :=
  isClosed_le (continuous_variance a hF hf) (continuous_const.mul (continuous_energy a hF hg))

include hχ in
theorem isClosed_sobolev (C : ℝ) :
    IsClosed {h | (moment (a h).volume (2*χ) (fun x => |f x|)) ^ χ⁻¹ ≤
      C * ((a h).energy f + ∫ x, (f x)^2 ∂(a h).volume)} :=
  isClosed_le (continuous_sobolev_lhs a hF hf hχ) (continuous_sobolev_rhs a hF hf hg C)

end Kahler.MovingSlice
