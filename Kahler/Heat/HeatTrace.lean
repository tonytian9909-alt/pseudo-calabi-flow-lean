module

public import Kahler.Heat.HeatPath
public import Kahler.RiemannianVolume
import Kahler.InitialComparison
import Kahler.CoverShift
import Kahler.TestDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering continuity at time zero from a heat solution with L² trace

Approximate the prescribed continuous datum by one fixed chart test.
Use its Laplacian to build two affine barriers. Subsolution comparison
needs only the mean square initial trace, without pointwise initial
convergence or a uniform bound on the solution at small times.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Filter Set
open scoped Topology

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {k : a.Potential}

def MeanSquareTrace (k : a.Potential)
    (u : ℝ → C(X, ℝ)) (f : C(X, ℝ)) : Prop :=
  Tendsto (fun t => ∫ x, (u t x - f x)^2 ∂k.riemannianProbability) (𝓝[>] 0) (𝓝 0)

/-- Only continuous initial data are needed. The value at zero is
assigned to be f without any continuity requirement there. -/
def HeatExistence (k : a.Potential) : Prop :=
  ∀ f : C(X, ℝ), ∃ u : ℝ → C(X, ℝ), u 0 = f ∧ k.HeatEvolution u ∧ k.MeanSquareTrace u f

variable [CompactSpace X] [Nonempty X] (w : a.Partition)
  {f : C(X, ℝ)} {u : ℝ → C(X, ℝ)} (h : k.HeatEvolution u) (trace : k.MeanSquareTrace u f)

include w h trace

theorem HeatEvolution.barrier {g : X → ℝ} (hg : a.Twice g) {σ ε B : ℝ} (hs : |σ| = 1)
    (hp : 0 ≤ B) (err : ∀ x, |g x - f x| ≤ ε)
    (lap : ∀ x, |2 * k.laplacian g x| ≤ B) {t : ℝ} (ht : 0 < t) (x : X) :
    σ * (u t x - g x) ≤ ε + B * t := by
  let v (s : ℝ) (y : X) := σ * u s y + -σ * g y - (ε + B*s)
  let D (s : ℝ) (y : X) := σ * (2 * k.laplacian (u s) y) - B
  let b (s : ℝ) (y : X) := σ * (u s y - f y)
  have cg := a.continuous_test hg
  have hc : ContinuousOn (Function.uncurry v) (Ioi 0 ×ˢ univ) :=
    ((continuousOn_const.mul h.continuous).add
      (continuous_const.mul (cg.comp continuous_snd)).continuousOn).sub
      (continuous_const.add (continuous_const.mul continuous_fst)).continuousOn
  have dc : ContinuousOn (Function.uncurry D) (Ioi 0 ×ˢ univ) :=
    (continuousOn_const.mul (continuousOn_const.mul h.laplace)).sub continuousOn_const
  have hv (s : ℝ) (p : 0 < s) : a.Twice (v s) := fun i =>
    (((h.space s p).linear hg σ (-σ)) i).sub contDiffOn_const
  have hd (s : ℝ) (p : 0 < s) (y : X) : HasDerivAt (fun r => v r y) (D s y) s := by
    have d : HasDerivAt (fun r => ε + B*r) B s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul B).const_add ε
    exact (((h.time s p y).const_mul σ).add_const (-σ * g y)).sub d

  have op (s : ℝ) (p : 0 < s) (y : X) : D s y ≤ 2 * k.laplacian (v s) y := by
    have cap : σ * (2 * k.laplacian g y) ≤ B := by
      apply (le_abs_self _).trans
      rw [abs_mul,hs,one_mul]
      exact lap y
    unfold v D
    rw [k.laplacian_sub_const,k.laplacian_linear (h.space s p) hg]
    linarith only [cap]
  have ini : Tendsto (fun s => ∫ y, (b s y)^2 ∂k.probability MeasureTheory.volume) (𝓝[>] 0) (𝓝 0) := by
    have sq : σ ^ 2 = 1 := by rw [← sq_abs,hs,one_pow]
    simp only [b,mul_pow,sq,one_mul]
    rw [k.probability_eq_riemannian]
    exact trace
  have cmp (s : ℝ) (p : 0 < s) (y : X) : v s y ≤ b s y := by
    have cap : σ * (f y - g y) ≤ ε := by
      apply (le_abs_self _).trans
      rw [abs_mul,hs,one_mul,abs_sub_comm]
      exact err y
    unfold v b
    linarith only [cap,mul_nonneg hp p.le]
  have z := k.subheat_nonpos w MeasureTheory.volume hc dc hv hd op
    (fun s _ => continuous_const.mul ((u s).continuous.sub f.continuous)) ini cmp ht x
  unfold v at z
  linarith only [z]

theorem HeatEvolution.uniform_error {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 < t → ∀ x, |u t x - f x| ≤ 2*ε + B*t := by
  obtain ⟨g,near⟩ := a.approximate_test4 f.continuous he
  have hg : a.Twice g.val := fun i => (g.property i).of_le (by norm_num)
  have c : Continuous (fun x => |2 * k.laplacian g.val x|) :=
    (continuous_const.mul (k.continuous_laplacian hg)).abs
  obtain ⟨B,bound⟩ := isCompact_univ.bddAbove_image c.continuousOn
  have cap (x : X) : |2 * k.laplacian g.val x| ≤ max B 0 :=
    (bound (mem_image_of_mem _ (mem_univ x))).trans (le_max_left _ _)
  have hp := le_max_right B (0:ℝ)
  refine ⟨_,hp,fun t ht x => ?_⟩
  have up := h.barrier w trace hg (σ := 1) (by norm_num) hp near cap ht x
  have lo := h.barrier w trace hg (σ := -1) (by norm_num) hp near cap ht x
  exact abs_le.mpr ⟨by linarith only [lo,(abs_le.mp (near x)).1],
    by linarith only [up,(abs_le.mp (near x)).2]⟩

/-- Recover joint continuity at the initial face using a uniform
estimate in space and continuity of the given datum. -/
theorem HeatEvolution.extend (initial : u 0 = f) : k.HeatPath u := by
  refine ⟨h,?_⟩
  rintro ⟨t,x⟩ ⟨ht,_⟩
  rcases (show 0 ≤ t from ht).eq_or_lt with rfl|pos
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨B,hB,err⟩ := h.uniform_error w trace (show 0 < ε/8 by positivity)
    have time : ∀ᶠ p : ℝ × X in 𝓝 ((0:ℝ),x), B * p.1 < ε/4 :=
      (continuous_const.mul continuous_fst).continuousAt.eventually
        (gt_mem_nhds (by simp; positivity))
    have space : ∀ᶠ p : ℝ × X in 𝓝 ((0:ℝ),x), dist (f p.2) (f x) < ε/2 :=
      Metric.tendsto_nhds.mp (f.continuous.comp continuous_snd).continuousAt.tendsto _
        (half_pos he)
    filter_upwards [self_mem_nhdsWithin, time.filter_mono nhdsWithin_le_nhds,
      space.filter_mono nhdsWithin_le_nhds] with p hp hi hx
    rw [initial]
    rcases (show 0 ≤ p.1 from hp.1).eq_or_lt with eq|pt
    · rw [← eq,initial]
      exact hx.trans (half_lt_self he)
    refine (dist_triangle _ (f p.2) _).trans_lt ?_
    rw [Real.dist_eq]
    linarith only [hi,hx,err _ pt p.2]
  · exact (h.continuous.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (t,x) ∈ Ioi (0:ℝ) ×ˢ (univ : Set X) from ⟨pos,mem_univ _⟩))).continuousWithinAt

omit h trace in
theorem HeatExistence.solvable (ex : k.HeatExistence) : k.HeatSolvable := by
  intro f
  obtain ⟨u,init,heat,tr⟩ := ex f
  exact ⟨u,init,heat.extend w tr init⟩

end Kahler.ComplexCover.Potential
