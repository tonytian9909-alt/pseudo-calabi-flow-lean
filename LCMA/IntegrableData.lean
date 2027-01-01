module

public import LCMA.SourceRegularity
public import LCMA.LpEstimates
public import LCMA.HigherLog
public import LCMA.ConditionA
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # From integrable data to the power and logarithmic estimates

When the data already imply square integrability, the weak solution in
the estimates can be constructed. The auxiliary L² calculation is for
one slice and does not change the uniform constants. The estimates for
a given solution still apply to the full range of exponents on curves.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory LogBands
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  {w : a.Partition} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {s : ModulusConstants} {Λ p γ β C K : ℝ} {r f : X → ℝ}

local notation "μ" => b.probability ν

namespace SourceEstimates
variable (e : SourceEstimates w ν g s Λ)
include e

/-- The pure estimate keeps the exponent γ. -/
theorem solve_lp (bounds : LpEstimates ν g p γ β C) (hp : 2 ≤ p)
    (mem : MemLp f (ENNReal.ofReal p) μ) (mean : (∫ x, f x ∂g.val.probability ν) = 0) :
    let M := C * lpNorm f (ENNReal.ofReal p) μ
    ∃ v : C(X,ℝ), ChartSolution ν g v f ∧ (∀ z : C(X,ℝ), ChartSolution ν g z f → z = v) ∧
      (∀ x, |v x| ≤ M) ∧ HolderBound γ (2*M) v := by
  have le : (2:ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  exact e.solve_continuous (mem.mono_exponent le) mean (fun h => bounds.pure h mem)

/-- The mixed estimate only loses the minimum with the trace exponent.
Measurability is needed since an a.e. upper bound alone cannot supply it. -/
theorem solve_mixed_lp (bounds : LpEstimates ν g p γ β C) (hp : 2 ≤ p)
    (meas : AEMeasurable f μ) (mean : (∫ x, f x ∂g.val.probability ν) = 0)
    (hk : 0 ≤ K) (mem : MemLp r (ENNReal.ofReal p) μ)
    (size : ∀ᵐ x ∂g.val.probability ν, |f x| ≤ K * Wedge.trace (b.frame g.val x).w + |r x|) :
    let M := C * (K + lpNorm r (ENNReal.ofReal p) μ)
    ∃ v : C(X,ℝ), ChartSolution ν g v f ∧ (∀ z : C(X,ℝ), ChartSolution ν g z f → z = v) ∧
      (∀ x, |v x| ≤ M) ∧ HolderBound β (2*M) v := by
  have le : (2:ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have mf := memLp_two_of_trace_le (w := w) meas (mem.mono_exponent le) size
  exact e.solve_continuous mf mean (fun h => bounds.mixed h hk mem size)

end SourceEstimates

section Moment
variable {n : ℕ} {m : ℝ}

/-- The elementary integrability step also applies at the critical
logarithmic exponent in dimension at least two. -/
theorem memLp_two_of_log_moment {Y : Type*} [MeasurableSpace Y]
    {σ : Measure Y} [IsFiniteMeasure σ] {h : Y → ℝ} (hn : 2 ≤ n) (hm : 0 ≤ m)
    (meas : AEMeasurable h σ) (mom : Integrable (fun x => |h x| ^ n * height h x ^ m) σ) :
    MemLp h 2 σ := by
  apply (memLp_two_iff_integrable_sq meas.aestronglyMeasurable).mpr
  apply ((integrable_const (1:ℝ)).add mom).mono' (meas.pow_const 2).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  change ‖h x ^ 2‖ ≤ 1 + |h x| ^ n * height h x ^ m
  rw [norm_pow, Real.norm_eq_abs]
  have log := Real.one_le_rpow (one_le_height h x) hm
  rcases le_total |h x| 1 with lo | hi
  · exact (pow_le_one₀ (abs_nonneg _) lo).trans
      (le_add_of_nonneg_right (mul_nonneg (pow_nonneg (abs_nonneg _) _) (zero_le_one.trans log)))
  exact (pow_le_pow_right₀ hi hn).trans ((le_mul_of_one_le_right
    (pow_nonneg (abs_nonneg _) _) log).trans (le_add_of_nonneg_left zero_le_one))

variable {a' : ComplexCover (Fin n) κ X} {b' : a'.Potential} {w' : a'.Partition}
  {ν' : Measure (Fin n → ℂ)} [ν'.IsAddHaarMeasure]

/-- The constant is fixed before the metric, the forcing and the solution. -/
theorem UniformSourceEstimates.solve_higher_log (e : UniformSourceEstimates w' ν' b')
    (higher : UniformHigherLog b' ν') (hn : 2 ≤ n) {l : ℝ}
    (hl : 0 < l) (le : l ≤ Λ) (hm : (n:ℝ)-1 < m) (hk : 0 ≤ K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ g : b'.SameClass, g.val.Smooth →
      (∀ x, l ≤ Real.exp (b'.ratio g.val x) ∧ Real.exp (b'.ratio g.val x) ≤ Λ) →
      ∀ f : X → ℝ, AEMeasurable f (b'.probability ν') →
      (∫ x, f x ∂g.val.probability ν') = 0 →
      Integrable (fun x => |f x| ^ n * height f x ^ m) (b'.probability ν') →
      (∫ x, |f x| ^ n * height f x ^ m ∂b'.probability ν') ≤ K →
      ∃ v : C(X,ℝ), ChartSolution ν' g v f ∧ (∀ z : C(X,ℝ), ChartSolution ν' g z f → z = v) ∧
        BddAbove (LogModulus.values v ((m-(n:ℝ)+1)/n)) ∧
        ‖v‖ + sSup (LogModulus.values v ((m-(n:ℝ)+1)/n)) ≤ L := by
  obtain ⟨s, cap⟩ := e l Λ hl le
  obtain ⟨L,hL,est⟩ := higher l Λ hl le m K hm hk
  refine ⟨L,hL,fun g hg rho f meas mean mom bound => ?_⟩
  have dim : (2:ℝ) ≤ n := by exact_mod_cast hn
  have mem := memLp_two_of_log_moment hn (by linarith : 0 ≤ m) meas mom
  exact (cap g hg rho).solve_continuous mem mean (fun h => est g hg rho h mom bound)

/-- Condition (A) with the normalized residual. No solution is supplied.
As in the original estimate, the capacity profile precedes the metric. -/
theorem UniformSourceEstimates.solve_conditionA [ConnectedSpace X]
    (e : UniformSourceEstimates w' ν' b') (hb : b'.Smooth) (hn : 2 ≤ n)
    (ref : KolodziejConditionA b') (high : n ≠ 1 → Dinew b')
    {l : ℝ} (hl : 0 < l) (le : l ≤ Λ) (d : ConditionAData a') :
    let σ := b'.probability ν'
    ∃ L : ℝ, 0 < L ∧ ∀ g : b'.SameClass, g.val.Smooth →
      (∀ x, l ≤ Real.exp (b'.ratio g.val x) ∧ Real.exp (b'.ratio g.val x) ≤ Λ) →
      ∀ (f r : X → ℝ) (K : ℝ), AEMeasurable f σ →
      (∫ x, f x ∂g.val.probability ν') = 0 → 0 ≤ K →
      MemLp r n σ → 0 < lpNorm r n σ →
      (∀ᵐ x ∂g.val.probability ν', |f x| ≤ K * Wedge.trace (b'.frame g.val x).w + |r x|) →
      d.approximation σ 1 (normalizedPower σ n r) →
      ∃ v : C(X,ℝ), ChartSolution ν' g v f ∧ (∀ z : C(X,ℝ), ChartSolution ν' g z f → z = v) ∧
        ‖v‖ ≤ L * (K + lpNorm r n σ) := by
  have weak : UniformWeakEstimates b' w' ν' := by
    intro l₀ Λ₀ hlo hle
    obtain ⟨s, cap⟩ := e l₀ Λ₀ hlo hle
    exact ⟨s, fun g hg bounds => (cap g hg bounds).toMixedEstimates⟩
  obtain ⟨_, cap⟩ := e l Λ hl le
  obtain ⟨L,hL,est⟩ := weak.conditionA hb (by omega) ref high hl le d
  refine ⟨L,hL,fun g hg rho f r K meas mean hk mem pos size data => ?_⟩
  have two : (2:ℝ≥0∞) ≤ n := by exact_mod_cast hn
  have mf := memLp_two_of_trace_le (w := w') meas (mem.mono_exponent two) size
  exact (cap g hg rho).solve_continuous mf mean
    (fun h => est g hg rho _ f r K h hk mem pos size data)

end Moment
end LCMA
