module

public import LCMA.SourceRegularity
public import LCMA.HolderSeminorm
import Mathlib.Tactic.Ring

/-! # The trace estimate for actual functions

The classical theorem needs only the weak estimates. For existence
we also use the normalized inverse. The metric-specific constant used
to verify integrability never enters the final estimate.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  {w : a.Partition} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {s : ModulusConstants} {Λ K : ℝ} {u f : X → ℝ}

/-- The factor two is needed only for the seminorm at large distances. -/
def ModulusConstants.traceConstant (s : ModulusConstants) : ℝ := 2 * (1 + s.D) * s.T

theorem ModulusConstants.traceConstant_nonneg (s : ModulusConstants) : 0 ≤ s.traceConstant :=
  mul_nonneg (mul_nonneg zero_le_two (add_nonneg zero_le_one s.smoothing_nn)) s.trace_nn

theorem ModulusConstants.traceConstant_mul (s : ModulusConstants) (K : ℝ) :
    s.traceConstant * K = 2 * ((1+s.D) * (K*s.T)) := by
  unfold traceConstant
  ring

omit [Nonempty X] in
theorem HolderRepresentative.pointwise {γ A : ℝ} (h : HolderRepresentative ν b u γ A)
    (hu : Continuous u) : (∀ x, |u x| ≤ A) ∧ HolderBound γ (2*A) u := by
  obtain ⟨v, ae, sup, semi⟩ := h
  rw [← Measure.eq_of_ae_eq ae v.continuous hu]
  exact ⟨sup, semi⟩

/-- Twice continuous differentiability suffices in the classical statement. -/
theorem MixedEstimates.classical_trace (q : MixedEstimates w ν g s Λ)
    (hu : a.Twice u) (mean : (∫ x, u x ∂b.probability ν) = 0)
    (eq : ∀ x, g.val.laplacian u x = f x)
    (hk : 0 ≤ K) (size : ∀ x, |f x| ≤ K * Wedge.trace (b.frame g.val x).w) :
    (∀ x, |u x| ≤ s.traceConstant * K) ∧ HolderBound (s.α * s.η) (s.traceConstant * K) u := by
  have sol := ChartSolution.of_classical w ν hu mean eq
  obtain ⟨sup, semi⟩ := (q.trace_source sol hk (ae_of_all _ size)).pointwise (a.continuous_test hu)
  rw [s.traceConstant_mul]
  exact ⟨fun x => (sup x).trans (le_mul_of_one_le_left
    ((abs_nonneg _).trans (sup x)) one_le_two), semi⟩

/-- Neither the exponent nor the linear coefficient depends on K. -/
theorem UniformWeakEstimates.classical_trace (e : UniformWeakEstimates b w ν)
    {l : ℝ} (hl : 0 < l) (le : l ≤ Λ) :
    ∃ α η C : ℝ, 0 < α ∧ α < 1 ∧ 0 < η ∧ η < 1 ∧ 0 ≤ C ∧
      ∀ g : b.SameClass, g.val.Smooth →
      (∀ x, l ≤ Real.exp (b.ratio g.val x) ∧ Real.exp (b.ratio g.val x) ≤ Λ) →
      ∀ u f : X → ℝ, a.Twice u → (∫ x, u x ∂b.probability ν) = 0 →
      (∀ x, g.val.laplacian u x = f x) →
      ∀ K : ℝ, 0 ≤ K → (∀ x, |f x| ≤ K * Wedge.trace (b.frame g.val x).w) →
      (∀ x, |u x| ≤ C*K) ∧ HolderBound (α*η) (C*K) u := by
  obtain ⟨s, cap⟩ := e l Λ hl le
  exact ⟨s.α, s.η, s.traceConstant, s.pos, s.lt, s.eta_pos, s.eta_lt, s.traceConstant_nonneg,
    fun g hg rho _ _ hu mean eq _ hk size => (cap g hg rho).classical_trace hu mean eq hk size⟩

/-- The max norm in (4.1), using the same difference quotient as the
dual distance for super-potentials. -/
theorem MixedEstimates.trace_norm (q : MixedEstimates w ν g s Λ)
    {v : C(X, ℝ)} (hv : a.Twice v) (mean : (∫ x, v x ∂b.probability ν) = 0)
    (eq : ∀ x, g.val.laplacian v x = f x)
    (hk : 0 ≤ K) (size : ∀ x, |f x| ≤ K * Wedge.trace (b.frame g.val x).w) :
    max (ENNReal.ofReal ‖v‖) (holderSeminorm (s.α*s.η) v) ≤ ENNReal.ofReal (s.traceConstant*K) :=
  (max_norm_le_iff (mul_nonneg s.traceConstant_nonneg hk)).mpr (q.classical_trace hv mean eq hk size)

/-- Construct the unique continuous weak solution and retain the error
at every scale. No continuity of f or positive lower bound on K is needed. -/
theorem SourceEstimates.solve_trace (e : SourceEstimates w ν g s Λ)
    (hf : AEMeasurable f (b.probability ν)) (mean : (∫ x, f x ∂g.val.probability ν) = 0)
    (hk : 0 ≤ K)
    (size : ∀ᵐ x ∂g.val.probability ν, |f x| ≤ K * Wedge.trace (b.frame g.val x).w) :
    ∃ v : C(X, ℝ), ChartSolution ν g v f ∧
      (∀ z : C(X, ℝ), ChartSolution ν g z f → z = v) ∧
      (∀ t : ℝ, 0 < t → t ≤ 1 → sourceError w ν g f t ≤ ENNReal.ofReal (K*s.T*t^s.η)) ∧
      ‖v‖ ≤ (1+s.D) * (K*s.T) ∧ HolderBound (s.α*s.η) (s.traceConstant*K) v := by
  have mem : MemLp f 2 (b.probability ν) :=
    memLp_two_of_trace_le (w := w) (g := g) (K := K) hf (memLp_const (0 : ℝ)) (by simpa using size)
  obtain ⟨_, sol, _⟩ := e.solve_L2 mem mean
  obtain ⟨v, ae, sup, semi⟩ := e.trace_source sol hk size
  have hv := sol.congr_ae w ν ae.symm
  refine ⟨v, hv, fun _ hz => e.unique_continuous hz hv, ?_, ?_, ?_⟩
  · intro t ht ht₁
    simpa only [mul_zero, zero_mul, zero_add, mul_assoc] using
      e.pointwise_error sol (A := 0) le_rfl hk (by simpa using size) ht ht₁
  · exact (v.norm_le (mul_nonneg (add_nonneg zero_le_one s.smoothing_nn)
      (mul_nonneg hk s.trace_nn))).mpr (fun x => by simpa only [Real.norm_eq_abs] using sup x)
  · rw [s.traceConstant_mul]
    exact semi

end LCMA
