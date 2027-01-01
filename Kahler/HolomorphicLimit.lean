module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith

/-! # Locally uniform limits on complex coordinate domains -/
@[expose] public section
namespace Kahler
open Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {U : Set E} {f : ℕ → E → F} {g : E → F}

/-- Schwarz applied to differences makes the derivatives uniformly
Cauchy on the concentric ball of half the radius. -/
theorem holomorphic_cauchy_fderiv {x : E} {r : ℝ} (hr : 0 < r)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball x r))
    (c : UniformCauchySeqOn f atTop (ball x r)) :
    UniformCauchySeqOn (fderiv ℂ ∘ f) atTop (ball x (r/2)) := by
  have hp : 0 < r/2 := half_pos hr
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε he => ?_
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp c (ε*(r/2)/2) (half_pos (mul_pos he hp))
  refine ⟨N, fun m hm n hn y hy => ?_⟩
  have sub : ball y (r/2) ⊆ ball x r := ball_subset_ball' (by linarith [mem_ball.mp hy])
  have hy' := sub (mem_ball_self hp)
  have bnd (z : E) (hz : z ∈ ball x r) : ‖(f m - f n) z‖ < ε*(r/2)/2 := by
    simpa only [Pi.sub_apply, dist_eq_norm] using hN m hm n hn z hz
  let M := ε*(r/2)/2 + ‖(f m - f n) y‖
  have maps : Set.MapsTo (f m - f n) (ball y (r/2)) (closedBall ((f m - f n) y) M) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add_left (bnd z (sub hz)).le _)
  rw [Function.comp_apply, Function.comp_apply, dist_eq_norm, ← fderiv_sub
    ((hf m).differentiableAt (isOpen_ball.mem_nhds hy'))
    ((hf n).differentiableAt (isOpen_ball.mem_nhds hy'))]
  refine (Complex.norm_fderiv_le_div_of_mapsTo_ball
    (((hf m).sub (hf n)).mono sub) maps hp).trans_lt ((div_lt_iff₀ hp).mpr ?_)
  unfold M
  linarith only [bnd y hy']

/-- The limit and its Fréchet derivative are obtained simultaneously.
The Banach-valued version also applies to sequences of derivatives. -/
theorem holomorphic_limit_fderiv [FiniteDimensional ℂ E] [CompleteSpace F]
    (ho : IsOpen U) (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (lim : TendstoLocallyUniformlyOn f g atTop U) :
    (∀ x ∈ U, HasFDerivAt g (fderiv ℂ g x) x) ∧
      TendstoLocallyUniformlyOn (fderiv ℂ ∘ f) (fderiv ℂ g) atTop U := by
  have := FiniteDimensional.proper ℂ E
  let D (x : E) := atTop.limUnder (fun n => fderiv ℂ (f n) x)
  have der : TendstoLocallyUniformlyOn (fderiv ℂ ∘ f) D atTop U := by
    refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε he x hx => ?_
    obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
    have conv : TendstoUniformlyOn f g atTop (closedBall x r) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_closedBall x r)).mp (lim.mono sub)
    have c := holomorphic_cauchy_fderiv hr
      (fun n => (hf n).mono (ball_subset_closedBall.trans sub))
      (conv.uniformCauchySeqOn.mono ball_subset_closedBall)
    have d : TendstoUniformlyOn (fderiv ℂ ∘ f) D atTop (ball x (r/2)) :=
      c.tendstoUniformlyOn_of_tendsto fun _ hy => (c.cauchySeq hy).tendsto_limUnder
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hr)),
      Metric.tendstoUniformlyOn_iff.mp d ε he⟩
  have hd (x) (hx : x ∈ U) : HasFDerivAt g (D x) x :=
    hasFDerivAt_of_tendsto_locally_uniformly_on' ho der hf (fun _ => lim.tendsto_at) hx
  exact ⟨fun x hx => (hd x hx).differentiableAt.hasFDerivAt,
    der.congr_right fun x hx => (hd x hx).fderiv.symm⟩

/-- Local uniform convergence on an open subset of a finite-dimensional
complex space preserves the two complex derivatives used in the chart tests. -/
theorem holomorphic_limit [FiniteDimensional ℂ E] (ho : IsOpen U)
    {f : ℕ → E → ℂ} {g : E → ℂ}
    (hf : ∀ n x, x ∈ U → ContDiffAt ℂ 2 (f n) x)
    (lim : TendstoLocallyUniformlyOn f g atTop U) :
    ∀ x ∈ U, ContDiffAt ℂ 2 g x := by
  have d (n) : DifferentiableOn ℂ (f n) U := fun x hx =>
    ((hf n x hx).differentiableAt (by norm_num)).differentiableWithinAt
  have d' (n) : ContDiffOn ℂ 1 ((fderiv ℂ ∘ f) n) U := fun x hx =>
    ((hf n x hx).fderiv_right (m := 1) (by norm_num)).contDiffWithinAt
  obtain ⟨first, l₁⟩ := holomorphic_limit_fderiv ho d lim
  obtain ⟨second, l₂⟩ := holomorphic_limit_fderiv ho
    (fun n => (d' n).differentiableOn one_ne_zero) l₁
  have co := l₂.continuousOn (Eventually.of_forall
    (fun n => (d' n).continuousOn_fderiv_of_isOpen ho le_rfl)).frequently
  intro x hx
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
    ⟨_, ⟨U, ho.mem_nhds hx, first⟩, ?_⟩
  exact (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
    ⟨_, ⟨U, ho.mem_nhds hx, second⟩, contDiffAt_zero.mpr ⟨U, ho.mem_nhds hx, co⟩⟩

end Kahler
