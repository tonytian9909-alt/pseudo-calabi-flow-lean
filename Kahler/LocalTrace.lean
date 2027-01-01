module

public import Kahler.CoverLengthTrace
public import Kahler.CoverCutoff
import Mathlib.Tactic.NormNum

/-! # Local integral comparisons for two Kähler metrics

The cutoff bound uses trᵤ k and the length estimate on the inner set
uses trₖ u. The measure can be chosen independently in the two estimates,
as in (4.20) and (4.23) of Tian–Zheng.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {a : ComplexCover ι κ X} {k : a.Potential} {S J : Set X} {ξ g : X → ℝ} {r K : ℝ}

private theorem integrable_restrict {f : X → ℝ} (hf : Continuous f) :
    Integrable f (μ.restrict J) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Outside the support of the cutoff its gradient vanishes in every
metric, so the full energy costs only a trace integral on S. -/
theorem ScaledCutoff.integral_le (c : k.ScaledCutoff J S r K ξ)
    (u : a.Potential) (hs : MeasurableSet S) (hr : 0 ≤ r) :
    r * (∫ x, (u.length ξ x)^2 ∂μ) ≤ K * ∫ x in S, Wedge.trace (k.frame u x).w ∂μ := by
  have zero : ∀ x ∉ S, (u.length ξ x)^2 = 0 := by
    intro x hx
    rw [u.length_zero_of_notMem_tsupport (fun h => hx (c.support h)), zero_pow (by decide)]
  have cont := u.continuous_length (fun i => (c.twice i).of_le (by norm_num))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero zero, ← integral_const_mul,
    ← integral_const_mul]
  refine setIntegral_mono_on (integrable_restrict (continuous_const.mul (cont.pow 2)))
    (integrable_restrict (continuous_const.mul (k.continuous_trace_frame u))) hs ?_
  intro x hx
  have tr : 0 ≤ Wedge.trace (k.frame u x).w :=
    Finset.sum_nonneg fun i _ => (inv_pos.mpr ((k.frame u x).pos i)).le
  refine (mul_le_mul_of_nonneg_left (u.length_sq_le_trace k ξ x) hr).trans ?_
  rw [mul_left_comm, mul_comm K]
  exact mul_le_mul_of_nonneg_left (c.gradient x hx) tr

/-- The opposite trace controls the scaled L¹ gradient by the local
energy. No lower bound on either metric relative to the other is used. -/
theorem integral_length_le_trace_add (k u : a.Potential) (hg : a.Twice g) (hr : 0 ≤ r) :
    Real.sqrt r * (∫ x in J, k.length g x ∂μ) ≤
      (∫ x in J, Wedge.trace (u.frame k x).w ∂μ) + r * ∫ x in J, (u.length g x)^2 ∂μ := by
  have cont (v : a.Potential) := v.continuous_length (fun i => (hg i).of_le (by norm_num))
  have tr := integrable_restrict (μ := μ) (J := J) (u.continuous_trace_frame k)
  have en : Integrable (fun x => r * (u.length g x)^2) (μ.restrict J) :=
    (integrable_restrict ((cont u).pow 2)).const_mul r
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add tr en]
  exact integral_mono ((integrable_restrict (cont k)).const_mul _) (tr.add en)
    (fun x => k.length_le_trace_add u g x hr)

end Kahler.ComplexCover.Potential
