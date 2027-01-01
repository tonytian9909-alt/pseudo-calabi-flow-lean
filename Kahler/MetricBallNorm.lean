module

public import Kahler.ComplexHessianMap
public import Kahler.HolderSpaces.UnitBallNorm
public import Kahler.SmoothPotential
public import Kahler.CoverSegment

/-! # The loss of two derivatives from potentials to Kähler metrics

The difference of two metric matrices on a chart is a fixed linear
image of the second derivative of their potential difference. The
comparison constant is at most the complex dimension.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Set Metric Filter Spatial ComplexHessian
open scoped ContDiff Topology Matrix.Norms.Operator

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace X]
  {a : ComplexCover I κ X} {u v : a.Potential} {φ : X → ℝ}

/-- The inner balls must cover the base in order for chart norms to
detect every potential. No chart is used beyond its source. -/
structure UnitAtlas (a : ComplexCover I κ X) : Prop where
  inside : ∀ i, closedBall 0 1 ⊆ (a.e i).source
  cover : ∀ x, ∃ i, ∃ z ∈ ball 0 1, a.e i z = x

def localScalar (a : ComplexCover I κ X) (φ : X → ℝ) (i : κ) := φ ∘ a.e i

namespace UnitAtlas
variable (w : a.UnitAtlas)
include w

omit [DecidableEq I] in
theorem scalar (hf : a.SmoothScalar φ) : OnBalls (a.localScalar φ) :=
  fun i _ hx => (hf i).contDiffAt ((a.e i).open_source.mem_nhds (w.inside i hx))

theorem potential (hu : u.Smooth) : OnBalls u.v :=
  fun i _ hx => (hu i).contDiffAt ((a.e i).open_source.mem_nhds (w.inside i hx))

theorem metric_eq (rep : u.Represents v φ) (i : κ) {x : I → ℂ} (hx : x ∈ closedBall 0 1) :
    (v.metric - u.metric) i =ᶠ[𝓝 x]
      fromRealSecond ∘ fderiv ℝ (fderiv ℝ (a.localScalar φ i)) := by
  filter_upwards [(a.e i).open_source.mem_nhds (w.inside i hx)] with z hz
  exact (rep.gram hz).symm.trans (gram_eq_fromRealSecond
    (((rep.smooth i).contDiffAt ((a.e i).open_source.mem_nhds hz)).of_le (by norm_num)))

theorem metric (rep : u.Represents v φ) (hf : a.SmoothScalar φ) :
    OnBalls (v.metric - u.metric) := by
  intro i x hx
  have h : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ (a.localScalar φ i))) x :=
    ((w.scalar hf i x hx).fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  exact (fromRealSecond.contDiff.contDiffAt.comp x h).congr_of_eventuallyEq (w.metric_eq rep i hx)

variable [Finite κ]

omit [DecidableEq I] in
theorem point (hf : a.SmoothScalar φ) (k : ℕ) (x : X) :
    |φ x| ≤ ballNorm (a.localScalar φ) k := by
  obtain ⟨i,z,hz,rfl⟩ := w.cover x
  exact (w.scalar hf).point i k hz

omit w [Finite κ] in
theorem hessian_bound :
    OnBalls.LinearBound (F := (I → ℂ) →L[ℝ] (I → ℂ) →L[ℝ] ℝ)
      (G := Matrix I I ℂ) fromRealSecond (Fintype.card I) := by
  intro D
  generalize e : fromRealSecond D = M
  have z := fromRealSecond_bound D
  rw [e] at z
  exact z

theorem metric_cost :
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ Fintype.card I ∧ ∀ {u v : a.Potential} {φ : X → ℝ},
      u.Represents v φ → a.SmoothScalar φ → ∀ k,
      ballNorm (v.metric - u.metric) k ≤ C * ballNorm (a.localScalar φ) (k+2) := by
  obtain ⟨C,hC,least,bound⟩ := OnBalls.linear_cost (E := I → ℂ) (ι := κ)
    (F := (I → ℂ) →L[ℝ] (I → ℂ) →L[ℝ] ℝ) (G := Matrix I I ℂ) (fromRealSecond (ι := I))
  refine ⟨C,hC,?_,fun {_ _ ψ} rep hf k => ?_⟩
  · apply least _ (Nat.cast_nonneg _)
    exact hessian_bound
  have h : OnBalls (fun i => fderiv ℝ (fderiv ℝ (a.localScalar ψ i))) := fun i x hx =>
    ((w.scalar hf i x hx).fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  exact (bound _ _ h (fun i _ hx => (w.metric_eq rep i (ball_subset_closedBall hx)).eq_of_nhds) k).trans
    (mul_le_mul_of_nonneg_left ((w.scalar hf).second_le k) hC)

theorem metric_control (rep : u.Represents v φ) (hf : a.SmoothScalar φ) (k : ℕ) :
    ballNorm (v.metric - u.metric) k ≤
      (Fintype.card I : ℝ) * ballNorm (a.localScalar φ) (k+2) := by
  obtain ⟨_,_,dim,bound⟩ := w.metric_cost
  exact (bound rep hf k).trans (mul_le_mul_of_nonneg_right dim ((w.scalar hf).nonneg _))

end UnitAtlas
end Kahler.ComplexCover
