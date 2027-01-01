module

public import Kahler.SmoothPotential
public import Kahler.Sobolev.MorreyInterior
public import Kahler.LocalOscillation
public import Kahler.Centering
import Mathlib.Analysis.Calculus.MeanValue

/-! # Oscillation from coordinate moments of the first two derivatives

The local bounds need not control the functions themselves. Estimate
their derivatives on smaller convex sets before passing to a global
oscillation. Centering is used only to recover absolute values.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set Metric
open scoped Topology

/-- Interior Lipschitz control for maps into a Banach space. The uniform
constant is chosen before the map. In particular no size of its constant
term enters this estimate. -/
theorem Morrey.lipschitz_of_derivative_moments
    {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (ν : Measure E) [ν.IsAddHaarMeasure] {K U : Set E}
    {r q A : ℝ} (hk : IsCompact K) (conv : Convex ℝ K) (op : IsOpen U)
    (hr : 0 < r) (sub : cthickening r K ⊆ U)
    (hq : 1 ≤ q) (gap : 0 < exponent E q) (hA : 0 ≤ A) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f : E → B, ContDiffOn ℝ 2 f U →
      FirstBound ν (cthickening r K) q A (fderiv ℝ f) →
      ∀ x ∈ K, ∀ y ∈ K, ‖f y - f x‖ ≤ L * ‖y - x‖ := by
  have fit : cthickening (2 * (r/2)) K ⊆ cthickening r K := by
    rw [mul_div_cancel₀ _ two_ne_zero]
  have src : K ⊆ U := (self_subset_cthickening K).trans sub
  have hm := mass_pos ν
  have hc : 0 ≤ cost ν q A :=
    div_nonneg (mul_nonneg zero_le_two (add_nonneg hm.le hA)) gap.le
  refine ⟨(cost ν q A * (r/2) ^ exponent E q +
    (mass ν + A) * (r/2) ^ (-(Module.finrank ℝ E : ℝ) / q)) / mass ν, by positivity, ?_⟩
  intro f reg cap x hx y hy
  have d : ContDiffOn ℝ 1 (fderiv ℝ f) U := reg.fderiv_of_isOpen op (by norm_num)
  refine conv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_ hx hy
  · exact fun z hz => (reg.contDiffAt (op.mem_nhds (src hz))).differentiableAt (by norm_num)
  · exact fun z hz => sup_bound ν hk.cthickening op sub fit hq gap d cap (half_pos hr) hz

namespace ComplexCover
open Morrey
variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] [CompactSpace M]
  [ConnectedSpace M] (a : ComplexCover ι κ M) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {q : ℝ}

theorem uniform_oscillation_of_derivative_moments
    (hq : 1 ≤ q) (gap : 0 < exponent (ι → ℂ) q) (P : (M → ℝ) → Prop)
    (reg : ∀ φ, P φ → a.SmoothScalar φ)
    (cap : ∀ i (D : Set (ι → ℂ)), IsCompact D → D ⊆ (a.e i).source →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ φ, P φ → FirstBound ν D q A (fderiv ℝ (φ ∘ a.e i))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ, P φ → ∀ x y, |φ x - φ y| ≤ C := by
  apply uniform_oscillation_of_local P
  intro x
  let i := a.index x
  let e := a.e i
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (e.open_source.mem_nhds (a.point_mem x))
  have hk := isCompact_closedBall (a.point x) r
  obtain ⟨δ,hδ,fit⟩ := hk.exists_cthickening_subset_open e.open_source sub
  obtain ⟨A,hA,bound⟩ := cap i _ hk.cthickening fit
  obtain ⟨L,hL,lip⟩ := lipschitz_of_derivative_moments (B := ℝ) ν hk (convex_closedBall _ _)
    e.open_source hδ fit hq gap hA
  have near := (a.e (a.index x)).image_mem_nhds (a.point_mem x) (closedBall_mem_nhds _ hr)
  rw [a.point_eq] at near
  refine ⟨_,near,L*r,?_⟩
  rintro φ hp _ ⟨z,hz,rfl⟩
  have cmp := lip _ ((reg φ hp i).of_le (by simp)) (bound φ hp)
    _ (mem_closedBall_self hr.le) _ hz
  rw [Function.comp_apply, Function.comp_apply, a.point_eq, Real.norm_eq_abs,
    ← dist_eq_norm] at cmp
  exact cmp.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) hL)

/-- The centering measure is allowed to depend on the potential.
No metric comparison between coordinates and the underlying space is required. -/
theorem uniform_abs_of_derivative_moments [MeasurableSpace M]
    (hq : 1 ≤ q) (gap : 0 < exponent (ι → ℂ) q) (P : (M → ℝ) → Prop)
    (reg : ∀ φ, P φ → a.SmoothScalar φ) (centered : ∀ φ, P φ → Centered φ)
    (cap : ∀ i (D : Set (ι → ℂ)), IsCompact D → D ⊆ (a.e i).source →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ φ, P φ → FirstBound ν D q A (fderiv ℝ (φ ∘ a.e i))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ, P φ → ∀ x, |φ x| ≤ C := by
  obtain ⟨C,hC,osc⟩ := a.uniform_oscillation_of_derivative_moments ν hq gap P reg cap
  exact ⟨C,hC,fun φ hp => (centered φ hp).bound (osc φ hp)⟩

end ComplexCover
end Kahler
