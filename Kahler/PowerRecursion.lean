module

public import Kahler.ChartWedgeMeasure
public import Kahler.CoverSegment
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Kahler.VariationDensity
import Kahler.CoverPotentialPull
import Kahler.NormalCover
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # The weak recursion for powers of a continuous potential

Test the k-th power against a scalar times the (n-k)-th power of a
variable background in the same class. The binomial coefficient is
included. The derivative on the left is in the smooth test background,
never in the rough potential. In particular this definition contains
no sequence of approximants or presumed convergence of products.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι]
  [MetricSpace M] [MeasurableSpace M] {a : ComplexCover ι κ M}

local notation "n" => Fintype.card ι

structure PowerRecursion (b : a.Potential) (f : C(M,ℝ))
    (T : ℕ → a.Potential → C(M,ℝ) →L[ℝ] ℝ) : Prop where
  base : ∀ (c : a.Potential) (g : C(M,ℝ)), T 0 c g = ∫ x, g x ∂a.wedgeMeasure c.metric univ
  step : ∀ {k : ℕ}, k < n → ∀ {c v : a.Potential} {ψ g : C(M,ℝ)},
    b.Represents c ψ → c.Represents v g →
    HasDerivWithinAt (fun s => T k (c.segment v s) (f - ψ))
      (((k:ℝ)+1) * T (k+1) c g - ((n:ℝ)-k) * T k c g) (Ici 0) 0

variable [CompactSpace M] {b : a.Potential} {f : C(M,ℝ)}
  {T S : ℕ → a.Potential → C(M,ℝ) →L[ℝ] ℝ}

/-- The step fixes the functional on all continuous tests. At the next
step one may therefore test with the continuous potential itself. -/
theorem PowerRecursion.unique (r : b.PowerRecursion f T) (q : b.PowerRecursion f S)
    {k : ℕ} (hk : k ≤ n) {c : a.Potential} {ψ : C(M,ℝ)} (p : b.Represents c ψ) :
    T k c = S k c := by
  induction k generalizing c ψ with
  | zero =>
    exact ContinuousLinearMap.ext fun g => (r.base c g).trans (q.base c g).symm
  | succ k ih =>
    have h : k < n := hk
    apply c.eq_of_variations
    intro v g dir
    have step := r.step h p dir
    have eq : ∀ᶠ s in 𝓝[≥] (0:ℝ), S k (c.segment v s) (f - ψ) = T k (c.segment v s) (f - ψ) := by
      filter_upwards [Icc_mem_nhdsGE zero_lt_one] with s hs
      rw [ih h.le (ψ := ψ + s • g) (p.add (dir.segment hs))]
    have e := (uniqueDiffWithinAt_Ici 0).eq_deriv _
      (step.congr_of_eventuallyEq_of_mem eq self_mem_Ici) (q.step h p dir)
    rw [ih h.le p] at e
    exact mul_left_cancel₀ (by positivity : (k:ℝ)+1 ≠ 0) (sub_left_inj.mp e)

theorem PowerRecursion.top_unique (r : b.PowerRecursion f T) (q : b.PowerRecursion f S) :
    T n b = S n b :=
  r.unique q le_rfl (ψ := 0) b.represents_self

end Kahler.ComplexCover.Potential
