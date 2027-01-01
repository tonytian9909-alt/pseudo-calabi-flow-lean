module

public import Kahler.ComplexLineAverage
public import Kahler.LineLaplacian
import Mathlib.Tactic.NormNum

/-! # From one-variable exponential integrability to coordinate balls

The exponent comes entirely from the unit-disc estimate with centre
bound B. The radius, dimension and Haar normalization enter the lifted
integral bound only through the factor from averaging complex lines.
-/

@[expose] public section
namespace Kahler
open Metric MeasureTheory InnerProductSpace Laplacian ComplexCoordinates ComplexHessian
open PotentialChart (complexify)
open scoped ComplexOrder

/-- The one-dimensional input, with no manifold or atlas parameters. -/
def DiscAlpha : Prop :=
  ∀ B : ℝ, 0 < B → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ u : ℂ → ℝ,
    (∀ z ∈ closedBall (0 : ℂ) 4, ContDiffAt ℝ 2 u z) →
    (∀ z ∈ closedBall (0 : ℂ) 4, 0 ≤ Δ u z) →
    (∀ z ∈ closedBall (0 : ℂ) 4, u z ≤ 0) → -B ≤ u 0 →
    (∫ z in closedBall (0 : ℂ) 1, Real.exp (-ε * u z)) ≤ C

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonnegativity of the Levi form gives subharmonicity along a line
at any parameter, including for a constant line. -/
theorem ComplexCoordinates.line_laplacian_nonneg {u : (ι → ℂ) → ℝ} {x v : ι → ℂ} {z : ℂ}
    (reg : ContDiffAt ℝ 2 u (x + z • v))
    (psh : (gram X Y (complexify u) (x + z • v)).PosSemidef) :
    0 ≤ Δ (fun w : ℂ => u (x + w • v)) z := by
  let g (w : ℂ) := u (x + w • v)
  have shift : (fun w : ℂ => u (x + z • v + w • v)) = fun w => g (z + w) := by
    funext w
    simp only [g, add_smul, add_assoc]
  have lap := (gram_posSemidef_iff_line reg).mp psh v
  rw [shift] at lap
  simpa only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_comp_add_left,
    add_zero] using lap

/-- A single exponent and bound work for all centres and all admissible
potentials. The radius-four disc in each direction fits in the outer ball. -/
theorem DiscAlpha.ball (d : DiscAlpha) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {r B : ℝ} (hr : 0 < r) (hB : 0 < B) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (x : ι → ℂ) (u : (ι → ℂ) → ℝ),
      (∀ y ∈ closedBall x (4*r), ContDiffAt ℝ 2 u y) →
      (∀ y ∈ closedBall x (4*r), (gram X Y (complexify u) y).PosSemidef) →
      (∀ y ∈ closedBall x (4*r), u y ≤ 0) → -B ≤ u x →
      (∫ y in closedBall x (r/2), Real.exp (-ε * u y) ∂ν) ≤ C := by
  obtain ⟨ε,C,hε,hC,disc⟩ := d B hB
  refine ⟨ε, complexLineFactor ν r * C, hε, mul_pos (complexLineFactor_pos ν hr) hC, ?_⟩
  intro x u reg psh sign center
  have sub : closedBall x r ⊆ closedBall x (4*r) :=
    closedBall_subset_closedBall (le_mul_of_one_le_left hr.le (by norm_num))
  have cu : ContinuousOn u (closedBall x r) :=
    fun y hy => (reg y (sub hy)).continuousAt.continuousWithinAt
  refine integral_closedBall_le_of_complex_lines ν hr
    (continuousOn_const.mul cu).rexp (fun _ _ => (Real.exp_pos _).le) ?_
  intro v hv
  have inside (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 4) : x + z • v ∈ closedBall x (4*r) := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul]
    exact mul_le_mul (mem_closedBall_zero_iff.mp hz) hv (norm_nonneg _) (by norm_num)
  refine disc (fun z => u (x + z • v)) (fun z hz => ?_) (fun z hz => ?_)
    (fun z hz => sign _ (inside z hz)) (by simpa using center)
  · exact (reg _ (inside z hz)).comp z
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  · exact line_laplacian_nonneg (reg _ (inside z hz)) (psh _ (inside z hz))

end Kahler
