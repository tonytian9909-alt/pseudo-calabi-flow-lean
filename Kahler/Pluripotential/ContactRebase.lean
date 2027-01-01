module

public import Kahler.Pluripotential.ContactForm
public import Kahler.CoverProbability
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Changing the reference metric of a contact volume

The moving probability measure contributes exactly the determinant
ratio lost when changing the reference in the density. Only this
change of measure needs a measurable density. The tested matrix field
can be arbitrary, including a form positive only on the contact set.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}

theorem detRatio_rebase (b u : a.Potential) (θ : κ → (ι → ℂ) → Matrix ι ι ℂ) (x : M) :
    b.detRatio θ x = Real.exp (b.ratio u x) * u.detRatio θ x := by
  have pos := (Complex.pos_iff.mp (u.metric_det_pos (a.point_mem x))).1
  have eq := b.exp_ratio u (a.point_mem x)
  rw [a.point_eq] at eq
  rw [detRatio, detRatio, eq, div_mul_eq_mul_div, mul_div_cancel₀ _ pos.ne']

theorem detRatio_scale (b : a.Potential) (θ : κ → (ι → ℂ) → Matrix ι ι ℂ) (c : ℝ) (x : M) :
    b.detRatio (fun i y => (c : ℂ) • θ i y) x = c ^ Fintype.card ι * b.detRatio θ x := by
  rw [detRatio, detRatio, Matrix.det_smul, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    mul_div_assoc]

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M]

/-- The positive part of the determinant density on D, relative to
the normalized volume of b. -/
def formVolume (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (θ : κ → (ι → ℂ) → Matrix ι ι ℂ) (D : Set M) : Measure M :=
  ((b.probability ν).restrict D).withDensity (fun x => ENNReal.ofReal (b.detRatio θ x))

theorem Represents.formVolume_eq [CompactSpace M] {b u : a.Potential} {φ : M → ℝ}
    (h : b.Represents u φ) (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (θ : κ → (ι → ℂ) → Matrix ι ι ℂ) {D : Set M} (hD : MeasurableSet D) :
    b.formVolume ν θ D = u.formVolume ν θ D := by
  rw [formVolume, formVolume, h.probability_ratio w ν, restrict_withDensity hD]
  refine Measure.ext fun s hs => ?_
  rw [withDensity_apply _ hs, withDensity_apply _ hs,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _
      (b.continuous_ratio u).rexp.measurable.ennreal_ofReal _ hs
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply lintegral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [Pi.mul_apply, b.detRatio_rebase u θ x, ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem formVolume_scale (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (θ : κ → (ι → ℂ) → Matrix ι ι ℂ) (D : Set M) {c : ℝ} (hc : 0 ≤ c) :
    b.formVolume ν (fun i y => (c : ℂ) • θ i y) D =
      ENNReal.ofReal (c ^ Fintype.card ι) • b.formVolume ν θ D := by
  rw [formVolume, formVolume, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_congr_ae
  exact ae_of_all _ fun x => by
    simp only [Pi.smul_apply, smul_eq_mul, b.detRatio_scale θ c x, ENNReal.ofReal_mul (pow_nonneg hc _)]

end Kahler.ComplexCover.Potential
