module

public import Kahler.PathDistance.LocalMabuchiMetric
import Kahler.LocalMAAffine
import Kahler.ProductGeometry.ProductVolume

/-! # Mabuchi distance in the volume convention of Chen–Zheng

Hold the Hermitian coefficient matrices, scalar potentials and admissible
paths fixed. Chen–Zheng §§3 and 7 use (i/2)(G + ∂∂̄φ) in place of
i(G + ∂∂̄φ). The full exterior power therefore has a factor (1/2)^n.
This factor cancels in the normalized mean and enters the unnormalized
L² distance through its square root.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory Set TimeIntegral
open scoped Pointwise

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace X]

section
variable [TopologicalSpace X] [BorelSpace X]

/-- Scale the coefficient matrix before taking the top exterior power.
The positive-part construction also works for degenerate matrices. -/
theorem wedgeMeasure_smul (a : ComplexCover ι κ X) (θ : κ → (ι → ℂ) → Matrix ι ι ℂ)
    (S : Set X) {s : ℝ} (hs : 0 ≤ s) :
    a.wedgeMeasure (fun i y => s • θ i y) S =
      ENNReal.ofReal (s ^ Fintype.card ι) • a.wedgeMeasure θ S := by
  rw [wedgeMeasure,wedgeMeasure,Measure.sum_fintype,Measure.sum_fintype,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [topWedgeDensity_smul,chartMeasure_const_mul _ _ _ (pow_nonneg hs _),
    Measure.restrict_smul]

namespace Form
variable {a : ComplexCover ι κ X} (G : a.Form) {s : ℝ}

/-- The scale multiplies the background and the Hessian together. -/
def scaledPerturbedVolume (s : ℝ) (φ : X → ℝ) :=
  a.wedgeMeasure (fun i y => s • a.testForm G.coeff φ i y) univ

def scaledLengthTopL2 (s : ℝ) (φ : ℝ → X → ℝ) :=
  ∫ t in (0:ℝ)..1, Real.sqrt (∫ x, speed φ t x ^ 2 ∂G.scaledPerturbedVolume s (φ t))

def scaledDistanceTopL2 (s : ℝ) (f g : X → ℝ) :=
  sInf {r | ∃ φ, G.SmoothPath φ ∧ φ 0 = f ∧ φ 1 = g ∧ G.scaledLengthTopL2 s φ = r}

theorem scaledPerturbedVolume_eq (hs : 0 ≤ s) (φ : X → ℝ) :
    G.scaledPerturbedVolume s φ = ENNReal.ofReal (s ^ Fintype.card ι) • G.perturbedVolume φ :=
  a.wedgeMeasure_smul (a.testForm G.coeff φ) univ hs

/-- The probability mean uses the original background mass at every slice. -/
theorem scaled_meanAt_eq (hs : 0 < s) (φ f : X → ℝ) :
    (∫ x, f x ∂G.scaledPerturbedVolume s φ) / (G.scaledPerturbedVolume s 0).real univ =
      G.meanAt φ f := by
  rw [G.scaledPerturbedVolume_eq hs.le,G.scaledPerturbedVolume_eq hs.le,
    integral_smul_measure,smul_eq_mul,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (pow_nonneg hs.le _),mul_div_mul_left _ _ (pow_pos hs _).ne']
  rfl

theorem scaledLengthTopL2_eq (hs : 0 ≤ s) (φ : ℝ → X → ℝ) :
    G.scaledLengthTopL2 s φ = Real.sqrt (s ^ Fintype.card ι) * G.lengthTopL2 φ := by
  rw [scaledLengthTopL2,lengthTopL2,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [G.scaledPerturbedVolume_eq hs,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (pow_nonneg hs _),Real.sqrt_mul (pow_nonneg hs _)]

theorem scaledDistanceTopL2_eq (hs : 0 ≤ s) (f g : X → ℝ) :
    G.scaledDistanceTopL2 s f g = Real.sqrt (s ^ Fintype.card ι) * G.distanceTopL2 f g := by
  rw [scaledDistanceTopL2,distanceTopL2,← smul_eq_mul,
    ← Real.sInf_smul_of_nonneg (Real.sqrt_nonneg _)]
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨φ,p,start,finish,rfl⟩
    exact mem_smul_set.mpr ⟨_,⟨φ,p,start,finish,rfl⟩,(G.scaledLengthTopL2_eq hs φ).symm⟩
  · rintro ⟨_,⟨φ,p,start,finish,rfl⟩,rfl⟩
    exact ⟨φ,p,start,finish,G.scaledLengthTopL2_eq hs φ⟩

/-- Chen–Zheng's ωφⁿ, without the factorial divisor. -/
def halfScaledVolume := G.scaledPerturbedVolume (1/2)

def halfScaledLength := G.scaledLengthTopL2 (1/2)

def halfScaledDistance := G.scaledDistanceTopL2 (1/2)

theorem halfScaledVolume_eq (φ : X → ℝ) :
    G.halfScaledVolume φ =
      ENNReal.ofReal ((1/2 : ℝ) ^ Fintype.card ι) • G.perturbedVolume φ :=
  G.scaledPerturbedVolume_eq (half_pos zero_lt_one).le φ

theorem halfScaledVolume_mass :
    (G.halfScaledVolume 0).real univ = (1/2 : ℝ) ^ Fintype.card ι * G.topMass := by
  rw [G.halfScaledVolume_eq,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (pow_nonneg (half_pos zero_lt_one).le _),perturbedVolume_zero]
  rfl

/-- In particular the zero-energy condition selects the same representatives. -/
theorem halfScaled_normalizedEnergy_eq (f : X → ℝ) :
    (∫ t in (0:ℝ)..1, (∫ x, f x ∂G.halfScaledVolume (t • f)) /
      (G.halfScaledVolume 0).real univ) = G.aubinEnergy f :=
  intervalIntegral.integral_congr fun t _ => G.scaled_meanAt_eq (half_pos zero_lt_one) (t • f) f

theorem halfScaledLength_eq (φ : ℝ → X → ℝ) :
    G.halfScaledLength φ = Real.sqrt ((1/2 : ℝ) ^ Fintype.card ι) * G.lengthTopL2 φ :=
  G.scaledLengthTopL2_eq (half_pos zero_lt_one).le φ

theorem halfScaledDistance_eq_distanceTopL2 (f g : X → ℝ) :
    G.halfScaledDistance f g =
      Real.sqrt ((1/2 : ℝ) ^ Fintype.card ι) * G.distanceTopL2 f g :=
  G.scaledDistanceTopL2_eq (half_pos zero_lt_one).le f g

/-- The same competitors minimize either distance. -/
theorem halfScaledDistance_le_iff (f g v w : X → ℝ) :
    G.halfScaledDistance f g ≤ G.halfScaledDistance v w ↔
      G.distanceTopL2 f g ≤ G.distanceTopL2 v w := by
  rw [G.halfScaledDistance_eq_distanceTopL2,G.halfScaledDistance_eq_distanceTopL2,
    mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (pow_pos (half_pos zero_lt_one) _))]

end Form
end

namespace Form.LocallyKahler
variable [MetricSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {G : a.Form} (h : G.LocallyKahler)
include h

theorem scaledDistanceTopL2_eq_distanceL2 {s : ℝ} (hs : 0 ≤ s) (f g : X → ℝ) :
    G.scaledDistanceTopL2 s f g =
      Real.sqrt (s ^ Fintype.card ι * G.topMass) * G.distanceL2 f g := by
  rw [G.scaledDistanceTopL2_eq hs,h.distanceTopL2_eq_sqrt_mul,
    Real.sqrt_mul (pow_nonneg hs _),mul_assoc]

theorem halfScaledDistance_eq_distanceL2 (f g : X → ℝ) :
    G.halfScaledDistance f g =
      Real.sqrt (((1/2 : ℝ) ^ Fintype.card ι) * G.topMass) * G.distanceL2 f g :=
  h.scaledDistanceTopL2_eq_distanceL2 (half_pos zero_lt_one).le f g

end Form.LocallyKahler
end Kahler.ComplexCover
