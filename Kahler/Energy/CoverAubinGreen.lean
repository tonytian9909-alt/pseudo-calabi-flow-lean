module

public import Kahler.CoverResolvent
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith

/-! # Dirichlet forms with the normalized Kähler volume -/

@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (u : a.Potential) {f g : M → ℝ}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

def dirichlet (f : M → ℝ) : ℝ :=
  ∫ x, u.gradEnergy f x ∂u.probability ν

def pairing (f g : M → ℝ) : ℝ :=
  -∫ x, f x * u.laplacian g x ∂u.probability ν

omit [CompactSpace M] in
theorem dirichlet_nonneg (f : M → ℝ) : 0 ≤ u.dirichlet ν f :=
  integral_nonneg (u.gradEnergy_nonneg f)

include w

theorem pairing_self (hf : a.Twice f) : u.pairing ν f f = u.dirichlet ν f := by
  simp only [pairing, dirichlet, probability, integral_smul_measure, u.integral_gradEnergy hf w ν,
    smul_neg, neg_neg]

theorem pairing_comm (hf : a.Twice f) (hg : a.Twice g) : u.pairing ν f g = u.pairing ν g f := by
  simp only [pairing, probability, integral_smul_measure, u.integral_laplacian_symm hg hf w ν]

variable [Nonempty M]

omit w in
theorem pairing_linear {z : M → ℝ} (hz : a.Twice z) (hf : a.Twice f) (hg : a.Twice g)
    (r s : ℝ) :
    u.pairing ν z (fun x => r * f x + s * g x) = r * u.pairing ν z f + s * u.pairing ν z g := by
  have i {v} (hv : a.Twice v) :
      Integrable (fun x => z x * u.laplacian v x) (u.probability ν) :=
    ((a.continuous_test hz).mul (u.continuous_laplacian hv)).integrable_of_hasCompactSupport
      (μ := u.probability ν) (HasCompactSupport.of_compactSpace _)
  simp only [pairing, u.laplacian_linear hf hg, mul_add, mul_left_comm (z _) r,
    mul_left_comm (z _) s]
  rw [integral_add ((i hf).const_mul r) ((i hg).const_mul s), integral_const_mul,
    integral_const_mul, neg_add, mul_neg, mul_neg]

/-- Includes the case of constant tests. No spectral gap is needed. -/
theorem pairing_sq_le (hf : a.Twice f) (hg : a.Twice g) :
    u.pairing ν f g ^ 2 ≤ u.dirichlet ν f * u.dirichlet ν g := by
  have h (t : ℝ) : 0 ≤ u.dirichlet ν f * (t*t) + (2 * u.pairing ν f g) * t +
      u.dirichlet ν g := by
    have hz := hf.linear hg t 1
    have h0 := u.dirichlet_nonneg ν (fun x => t * f x + 1 * g x)
    rw [← u.pairing_self w ν hz, u.pairing_linear ν hz hf hg, u.pairing_comm w ν hz hf,
      u.pairing_comm w ν hz hg, u.pairing_linear ν hf hf hg, u.pairing_linear ν hg hf hg,
      u.pairing_self w ν hf, u.pairing_self w ν hg, u.pairing_comm w ν hg hf] at h0
    linarith only [h0]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

end Kahler.ComplexCover.Potential
