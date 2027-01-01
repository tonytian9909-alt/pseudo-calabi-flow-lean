module

public import Kahler.PowerRecursion
import Kahler.LocalPrimitiveTest
import Kahler.LocalVariationDensity
import Kahler.CoverPotentialPull
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Local scalar tests for the Bedford–Taylor recursion

On the support of g, H agrees with the total local potential. Moving
the test form c along g inserts i∂∂̄g in one of the n-k slots of c.
At k=n-1 there is just one such slot. The highest power is then tested
against scalar functions alone.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι]
  [MetricSpace M] [MeasurableSpace M] {a : ComplexCover ι κ M}

local notation "n" => Fintype.card ι

structure LocalPowerRecursion (b : a.Potential) (f : C(M,ℝ))
    (T : ℕ → a.Potential → C(M,ℝ) →L[ℝ] ℝ) : Prop where
  base : ∀ (c : a.Potential) (g : C(M,ℝ)), T 0 c g = ∫ x, g x ∂a.wedgeMeasure c.metric univ
  step : ∀ {k : ℕ}, k < n → ∀ {c v : a.Potential} {ψ g : C(M,ℝ)},
    b.Represents c ψ → c.Represents v g →
    ∀ (i : κ), tsupport g ⊆ (a.e i).target →
    ∀ H : C(M,ℝ), (∀ x ∈ tsupport g, H x = b.v i ((a.e i).symm x) + f x) →
    HasDerivWithinAt (fun s => T k (c.segment v s) H)
      (((k:ℝ)+1) * T (k+1) c g) (Ici 0) 0

variable [CompactSpace M] {b : a.Potential} {f : C(M,ℝ)}
  {T S : ℕ → a.Potential → C(M,ℝ) →L[ℝ] ℝ}

/-- The step fixes the functional on all continuous tests. At the next
step one may therefore test with the continuous potential itself. -/
theorem LocalPowerRecursion.unique (r : b.LocalPowerRecursion f T) (q : b.LocalPowerRecursion f S)
    {k : ℕ} (hk : k ≤ n) {c : a.Potential} {ψ : C(M,ℝ)} (p : b.Represents c ψ) :
    T k c = S k c := by
  induction k generalizing c ψ with
  | zero =>
    exact ContinuousLinearMap.ext fun g => (r.base c g).trans (q.base c g).symm
  | succ k ih =>
    have h : k < n := hk
    apply c.eq_of_local_variations
    intro i v g dir hs
    obtain ⟨a₀,agree,_⟩ := b.exists_primitive_test i g hs
    have ext (x : M) (hx : x ∈ tsupport g) :
        (a₀ + f) x = b.v i ((a.e i).symm x) + f x := by
      rw [_root_.add_apply, agree x hx]
    have step := r.step h p dir i hs _ ext
    have eq : ∀ᶠ s in 𝓝[≥] (0:ℝ), S k (c.segment v s) (a₀ + f) = T k (c.segment v s) (a₀ + f) := by
      filter_upwards [Icc_mem_nhdsGE zero_lt_one] with s hs
      rw [ih h.le (ψ := ψ + s • g) (p.add (dir.segment hs))]
    have e := (uniqueDiffWithinAt_Ici 0).eq_deriv _
      (step.congr_of_eventuallyEq_of_mem eq self_mem_Ici) (q.step h p dir i hs _ ext)
    exact mul_left_cancel₀ (by positivity : (k:ℝ)+1 ≠ 0) e

theorem LocalPowerRecursion.top_unique (r : b.LocalPowerRecursion f T) (q : b.LocalPowerRecursion f S) :
    T n b = S n b :=
  r.unique q le_rfl (ψ := 0) b.represents_self

end Kahler.ComplexCover.Potential
