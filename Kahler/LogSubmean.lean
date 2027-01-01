module

public import Kahler.ChartUpper
public import Kahler.PointExtension
import Kahler.LogHolomorphic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The logarithmic curvature condition for a regularized extremal

Write W = exp (−v). A bound from above on the complex Hessian of v
is the lower bound on the complex Hessian of log W in Claim 3.17.
The test is only needed inside the chosen coordinate domain.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [MeasurableSpace X]
  {a : ComplexCover ι κ X} {k : a.Potential} {μ : Measure X} {i : κ}
  {Ω : Set (ι → ℂ)} {s : Set X} {h : X → ℂ} {y : X} {c C M p ε : ℝ}

/-- Local exponential form of the mean-value bound. The domain U
can be larger than the integration ball s. -/
def Potential.LogSubmean (k : a.Potential) (μ : Measure X) (U s : Set X) (y : X)
    (c C M : ℝ) : Prop :=
  ∀ v : X → ℝ, a.TwiceOn U v → (∀ x ∈ U, k.HessianUpperAt v c x) →
    IntegrableOn (fun x => Real.exp (-v x)) s μ ∧
    C * Real.exp (-v y) ≤ M * ∫ x in s, Real.exp (-v x) ∂μ

theorem Potential.LogSubmean.regularized
    (mean : k.LogSubmean μ (a.e i '' Ω) s y c C M)
    (src : Ω ⊆ (a.e i).source) (hh : h ∈ a.holomorphicClass i Ω)
    (hp : 0 ≤ p) (he : 0 < ε) :
    let W := peakWeight h (fun x => c * k.v i ((a.e i).symm x)) p ε
    IntegrableOn W s μ ∧ C * W y ≤ M * ∫ x in s, W x ∂μ := by
  obtain ⟨g,reg,rfl⟩ := hh
  let f (z) := Real.log (‖g z‖^2 + ε)
  have sub : a.e i '' Ω ⊆ (a.e i).target := image_subset_iff.mpr
    fun _ hx => (a.e i).map_source (src hx)
  have smooth (x) (hx : x ∈ a.e i '' Ω) : ContDiffAt ℂ 2 g ((a.e i).symm x) := by
    obtain ⟨z,hz,rfl⟩ := hx
    rw [(a.e i).left_inv (src hz)]
    exact reg _ hz
  let v (x : X) := c * k.v i ((a.e i).symm x) + -p * f ((a.e i).symm x) - 0
  obtain ⟨tw,upper⟩ := k.upper_sub_psh (c := c) (f := f) sub le_rfl hp 0
    (fun x hx => ComplexCoordinates.smooth_log_regularized (smooth x hx) he)
    (fun x hx => ComplexCoordinates.gram_log_regularized (smooth x hx) he)
  have eq : peakWeight (g ∘ (a.e i).symm) (fun x => c * k.v i ((a.e i).symm x)) p ε =
      fun x => Real.exp (-v x) := by
    funext x
    unfold v f peakWeight
    simp only [Function.comp_apply,sub_zero,neg_add,neg_mul,neg_neg]
    rw [Real.rpow_def_of_pos (by positivity),Real.exp_add,mul_comm p,mul_comm]
  dsimp only
  rw [eq]
  exact mean v tw upper

end Kahler.ComplexCover
