module

public import Kahler.DirichletInterpolation
public import Kahler.DirichletVariation
import Kahler.HessianVariationBound
import Kahler.WeightedAverage
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-! # Passing the Dirichlet slope estimate to C² tests

The derivative of each interpolant is a fixed linear combination of
finitely many energies. Green's formula requires only uniform convergence
of the test and its Laplacian at those nodes. The current metric is
included separately to pass the squared source to the limit.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Filter Set MeasureTheory
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private theorem uniform_limit {u : ℕ → X → ℝ} {v : X → ℝ} {ε : ℕ → ℝ}
    (cu : ∀ n, Continuous (u n)) (cv : Continuous v)
    (pos : ∀ n, 0 < ε n) (lim : Tendsto ε atTop (𝓝 0))
    (bound : ∀ n x, |u n x - v x| ≤ ε n) :
    Tendsto (fun n => (⟨u n, cu n⟩ : C(X, ℝ))) atTop (𝓝 ⟨v, cv⟩) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => dist_nonneg) ?_
  intro n
  exact (ContinuousMap.dist_le (pos n).le).mpr fun x => by
    rw [Real.dist_eq]
    exact bound n x

variable [MeasurableSpace X] [BorelSpace X]

private theorem integral_limit (μ : Measure X) [IsFiniteMeasure μ]
    {u : ℕ → C(X, ℝ)} {v : C(X, ℝ)} (lim : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, v x ∂μ)) := by
  simpa only [Function.comp_def, WeightedAverage.integral_apply] using
    ((WeightedAverage.integral μ).continuous.tendsto v).comp lim

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {a : ComplexCover ι κ X} {b k u : a.Potential} {φ ψ v f : X → ℝ} {L B t : ℝ}

/-- Upper bound for the negative derivative of energy. The approximation
hypothesis is used for a single finite list of metrics on the segment.
Neither differentiability of the Poisson inverse nor estimates on the
fourth derivatives of the approximants are assumed. -/
theorem Represents.dirichlet_slope_le (w : a.Partition) (ν : Measure (ι → ℂ))
    [ν.IsAddHaarMeasure]
    (approx : ∀ {J : Type} [Fintype J] (gs : J → a.Potential) {v : X → ℝ},
      a.Twice v → ∀ {ε : ℝ}, 0 < ε → ∃ f : a.Test4, (∀ x, |f.val x - v x| ≤ ε) ∧
        ∀ j x, |(gs j).laplacian f.val x - (gs j).laplacian v x| ≤ ε)
    (hu : k.Represents u φ) (rep : b.Represents (k.segment u t) ψ)
    (low : ∀ x, -B ≤ b.ratio (k.segment u t) x)
    (cap : ∀ x, |φ x| ≤ L) (hl : 0 ≤ L) (ht : t ∈ Ioo 0 1) (hv : a.Twice v)
    (eq : ∀ x, -(Real.exp (b.ratio (k.segment u t) x) *
      (k.segment u t).laplacian v x) = f x) :
    ∃ l : ℝ, HasDerivAt (fun s => (k.segment u s).dirichlet ν v) (-l) t ∧
      l ≤ 2 * Real.exp B * L * ∫ x, f x ^ 2 ∂b.probability ν := by
  obtain ⟨r, A, _, diff, interpolate⟩ := hu.dirichlet_interpolation w ν
  let D (y : X → ℝ) := ∑ i, deriv (A i) t * (k.segment u (r i)).dirichlet ν y
  have slope {y : X → ℝ} (hy : a.Twice y) :
      HasDerivAt (fun s => (k.segment u s).dirichlet ν y) (D y) t := by
    have der := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((diff i t).hasDerivAt).mul_const ((k.segment u (r i)).dirichlet ν y)
    exact der.congr_of_eventuallyEq (Filter.Eventually.mono (Icc_mem_nhds ht.1 ht.2)
      (interpolate y hy))
  refine ⟨-D v, by rw [neg_neg]; exact slope hv, ?_⟩
  let gs (j : Option (Fin (Fintype.card ι + 1))) := k.segment u (j.elim t r)
  obtain ⟨ε, _, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose y close lap using fun n => approx gs hv (pos n)
  have reg (n) : a.Twice (y n).val := fun i => ((y n).property i).of_le (by norm_num)
  have fin (g : a.Potential) : IsFiniteMeasure (g.probability ν) := by
    cases isEmpty_or_nonempty X <;> infer_instance
  have value := uniform_limit (u := fun n => (y n).val) (fun n => a.continuous_test (reg n))
    (a.continuous_test hv) pos lim close
  have op (j) := uniform_limit (u := fun n => (gs j).laplacian (y n).val)
    (fun n => (gs j).continuous_laplacian (reg n)) ((gs j).continuous_laplacian hv)
    pos lim (fun n => lap n j)
  have node (i) :
      Tendsto (fun n => (gs (some i)).dirichlet ν (y n).val) atTop
        (𝓝 ((gs (some i)).dirichlet ν v)) := by
    have p : Tendsto (fun n => (gs (some i)).pairing ν (y n).val (y n).val) atTop
        (𝓝 ((gs (some i)).pairing ν v v)) :=
      (integral_limit ((gs (some i)).probability ν) (value.mul (op (some i)))).neg
    have same (n : ℕ) := (gs (some i)).pairing_self w ν (reg n)
    simpa only [pairing_self _ w ν hv, same] using p
  have rate : Tendsto (fun n => D (y n).val) atTop (𝓝 (D v)) :=
    tendsto_finsetSum _ fun i _ => (node i).const_mul (deriv (A i) t)
  let src (z : X → ℝ) (x : X) :=
    -(Real.exp (b.ratio (k.segment u t) x) * (k.segment u t).laplacian z x)
  let density : C(X, ℝ) := ⟨_, (b.continuous_ratio (k.segment u t)).rexp⟩
  have source : Tendsto (fun n => ∫ x, src (y n).val x ^ 2 ∂b.probability ν) atTop
      (𝓝 (∫ x, src v x ^ 2 ∂b.probability ν)) :=
    integral_limit (b.probability ν) (((op none).const_mul density).neg.pow 2)
  rw [show src v = f from funext eq] at source
  refine le_of_tendsto_of_tendsto' rate.neg (source.const_mul (2 * Real.exp B * L)) ?_
  intro n
  rw [(slope (reg n)).unique (hu.dirichlet_deriv w ν (y n) ht), neg_neg]
  exact hessian_variation_le w ν rep low (y n) (f := src (y n).val) (fun _ => rfl)
    (a.continuous_test (fun i => (hu.smooth i).of_le (by norm_num))) cap hl

end Kahler.ComplexCover.Potential
