module

public import Kahler.HessianPairing
public import Kahler.LaplaceBeltrami
public import Kahler.MetricRegularity
import Mathlib.Tactic.NormNum

/-! # Levi-Civita Hessian trace on a complex cover

The scalar heat operator and the complex Laplacian are both computed
using the tangent metric of the same potential. Its C² regularity follows
from the basic C⁴ chart potentials, independently of heat solvability.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Bundle MatrixCalculus
open scoped Manifold ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (k : a.Potential) {f : M → ℝ}

local notation "E" => (ι → ℂ)
local notation "J" => 𝓘(ℝ, E)

theorem chartForm_eq (x : M) :
    letI := a.realAtlas
    letI := k.tangentMetric
    chartForm J x = k.pullbackMetric (a.index x) := rfl

/-- The trace is taken on the actual tangent space, with one index raised. -/
def leviCivitaLaplacian (f : M → ℝ) (x : M) : ℝ :=
  letI := a.realAtlas
  letI := a.realAtlas_manifold_of_le (show 2 ≤ (4 : ℕ∞ω) by norm_num)
  letI := k.tangentMetric
  letI : IsContMDiffRiemannianBundle J 2 E (fun y : M => TangentSpace J y) := k.metricRegular_two
  hessianTrace J f x

theorem leviCivitaLaplacian_eq_divergence (x : M)
    (hf : ContDiffAt ℝ 2 (f ∘ a.e (a.index x)) (a.point x)) :
    k.leviCivitaLaplacian f x = k.laplaceBeltrami f x := by
  let := a.realAtlas
  let := a.realAtlas_manifold_of_le (show 2 ≤ (4 : ℕ∞ω) by norm_num)
  let := k.tangentMetric
  let _ : IsContMDiffRiemannianBundle J 2 E (fun y : M => TangentSpace J y) := k.metricRegular_two
  have eq := hessianTrace_eq_coordinateLaplacian J realCoordinateBasis (f := f) (x := x) hf
  rw [k.chartForm_eq] at eq
  exact eq

theorem leviCivitaLaplacian_eq (hf : a.Twice f) (x : M) :
    k.leviCivitaLaplacian f x = 2 * k.laplacian f x :=
  (k.leviCivitaLaplacian_eq_divergence x
    ((hf _).contDiffAt ((a.e _).open_source.mem_nhds (a.point_mem x)))).trans
    (k.laplaceBeltrami_eq hf x)

end Kahler.ComplexCover.Potential
