module

public import Kahler.GreenMinimum
public import Kahler.CoverSegment
public import Kahler.LinearizedGreen
public import Kahler.CoverEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparison and Dirichlet tests on one compact complex cover -/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory ComplexHessian ComplexCoordinates
open PotentialChart (smooth_complexify)

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {u v : M → ℝ}

abbrev Twice (a : ComplexCover ι κ M) (u : M → ℝ) :=
  ∀ i, ContDiffOn ℝ 2 (u ∘ a.e i) (a.e i).source

omit [DecidableEq ι] in
theorem Twice.linear (hu : a.Twice u) (hv : a.Twice v) (r s : ℝ) :
    a.Twice (fun x => r * u x + s * v x) :=
  fun i => (contDiffOn_const.mul (hu i)).add (contDiffOn_const.mul (hv i))

namespace Potential
variable (g : a.Potential)

theorem laplacian_linear (hu : a.Twice u) (hv : a.Twice v) (r s : ℝ) (x : M) :
    g.laplacian (fun y => r * u y + s * v y) x = r * g.laplacian u x + s * g.laplacian v x := by
  have d {f : M → ℝ} (hf : a.Twice f) := (smooth_complexify (hf (a.index x))).contDiffAt
    ((a.e _).open_source.mem_nhds (a.point_mem x))
  have e := gram_real_linear X Y r s (d hu) (d hv)
  unfold laplacian chartLap
  simp only [Function.comp_def] at e ⊢
  rw [e,Matrix.mul_add, Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_add,
    Matrix.trace_smul,Matrix.trace_smul,Complex.add_re,Complex.smul_re,Complex.smul_re]
  rfl

/-- Match the Green formula to the moving Poincaré convention, including
the factor in the complex gradient. -/
theorem length_energy (f : M → ℝ) (x : M) : g.length f x ^ 2 = g.gradEnergy f x := by
  rw [g.length_moving g]
  exact Real.sq_sqrt (g.gradEnergy_nonneg _ _)

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
include w ν

theorem minimum (hu : a.Twice u) (neg : ∀ x, u x < 0 → g.laplacian u x < 0) :
    ∀ x, 0 ≤ u x := by
  let := g.volume_finite ν
  let := g.volume_open_pos ν
  exact (g.green_laplacian w ν hu hu).minimum (a.continuous_test hu)
    (g.continuous_laplacian hu) (g.gradEnergy_nonneg u) neg

/-- The sign of each coefficient is arbitrary. Positivity is required
only for the corresponding combination of sources. -/
theorem compare_shifted {z : M → ℝ} {t : ℝ} (ht : 0 < t) (ρ : M → ℝ) (hp : ∀ x, 0 < ρ x)
    (hu : a.Twice u) (hv : a.Twice v) (hz : a.Twice z)
    (approx : ∀ x, v x - t * (ρ x * g.laplacian v x) = u x)
    (R : M → ℝ) (shift : ∀ x, t⁻¹ * z x - ρ x * g.laplacian z x = R x)
    (r s : ℝ) (source : ∀ x, 0 ≤ r * -(ρ x * g.laplacian u x) + s * R x) :
    ∀ x, 0 ≤ r * (u x - v x) + s * z x := by
  have hd : a.Twice (u-v) := fun i => (hu i).sub (hv i)
  apply g.minimum w ν (hd.linear hz r s)
  intro x neg
  have e : g.laplacian (u-v) x = g.laplacian u x - g.laplacian v x := by
    simpa only [one_mul,neg_one_mul, ← sub_eq_add_neg] using! g.laplacian_linear hu hv 1 (-1) x
  rw [g.laplacian_linear hd hz, e]
  have h := source x
  rw [← shift x] at h
  have d : t⁻¹ * (u x - v x) = -(ρ x * g.laplacian v x) := by
    rw [← approx x, sub_right_comm,sub_self,zero_sub,mul_neg, inv_mul_cancel_left₀ ht.ne']
  apply neg_of_mul_neg_right _ (hp x).le
  have b := mul_neg_of_pos_of_neg (inv_pos.mpr ht) neg
  simp only [Pi.sub_apply, mul_add, mul_left_comm t⁻¹ r, mul_left_comm t⁻¹ s,d] at b
  linarith only [b,h]

theorem mean_lap (hu : a.Twice u) :
    (∫ x, g.laplacian u x ∂g.probability ν) = 0 := by
  rw [probability,integral_smul_measure,g.integral_laplacian w ν hu,smul_zero]

theorem energy_lap (hu : a.Twice u) :
    (∫ x, g.length u x ^ 2 ∂g.probability ν) =
      -(∫ x, u x * g.laplacian u x ∂g.probability ν) := by
  simp only [probability, integral_smul_measure, length_energy, g.integral_gradEnergy hu w ν,
    smul_neg, neg_neg]

end Potential
end Kahler.ComplexCover
