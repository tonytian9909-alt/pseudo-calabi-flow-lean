module

public import PCF.LCMA.Holder
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-! # Uniform trace estimates on pointwise representatives, Tian–Zheng (1.6b) -/

@[expose] public section
namespace PCF.LCMA

variable {H X : Type*} [PseudoMetricSpace X]

/-- F = log ρ, trace = tr_ω ω₀ and solves h u f stands for Δ_φ u = f.
The mean is with respect to the fixed probability measure ν. -/
structure Family (H X : Type*) where
  F : H → X → ℝ
  trace : H → X → ℝ
  mean : (X → ℝ) → ℝ
  solves : H → (X → ℝ) → (X → ℝ) → Prop

/-- Outstanding estimates (4.27), (5.12a) and (1.4a), uniform in the metric. -/
def UniformResolvent (d : Family H X) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ α η C D : ℝ, 0 < α ∧ α < 1 ∧ 0 < η ∧ η < 1 ∧
    0 ≤ C ∧ 0 ≤ D ∧ ∀ h : H, (∀ x, |d.F h x| ≤ B) →
      ∀ u f : X → ℝ, d.mean u = 0 → d.solves h u f →
        TraceResolvent α η C D (fun x => Real.exp (d.F h x)) (d.trace h) f u

def TraceEstimate (d : Family H X) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ β C : ℝ, 0 < β ∧ β < 1 ∧ 0 ≤ C ∧
    ∀ h : H, (∀ x, |d.F h x| ≤ B) →
      ∀ u f : X → ℝ, d.mean u = 0 → d.solves h u f →
        ∀ K : ℝ, 0 ≤ K → (∀ x, |f x| ≤ K * d.trace h x) →
          (∀ x, |u x| ≤ C * K) ∧ HolderBound β (C * K) u

theorem UniformResolvent.traceEstimate {d : Family H X} (hr : UniformResolvent d) :
    TraceEstimate d := by
  intro B hB
  obtain ⟨α, η, C, D, ha, ha₁, he, he₁, hc, hd, h⟩ := hr B hB
  refine ⟨α * η, 2 * (C + D * C), mul_pos ha he, ?_, by positivity, ?_⟩
  · exact (mul_lt_of_lt_one_right ha he₁).trans ha₁
  intro g hg u f hu hf K hK htr
  obtain ⟨hs, hh⟩ := trace_holder_estimate (h g hg u f hu hf) ha he hc hd
    (fun x => (Real.exp_pos _).le) hK htr
  rw [show 2 * (C + D * C) * K = 2 * (K * C + D * (K * C)) by ring]
  refine ⟨fun x => (hs x).trans ?_, hh⟩
  have : 0 ≤ K * C + D * (K * C) := by positivity
  linarith

theorem HolderBound.unshift {β C c : ℝ} {u : X → ℝ}
    (h : HolderBound β C (fun x => u x - c)) : HolderBound β C u := by
  intro x y
  simpa only [sub_sub_sub_cancel_right] using h x y

theorem HolderBound.continuous {β C : ℝ} {u : X → ℝ}
    (h : HolderBound β C u) (hβ : 0 < β) : Continuous u := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc : Continuous (fun r : ℝ => C * r ^ β) :=
    continuous_const.mul (Real.continuous_rpow_const hβ.le)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have ht := (hc.tendsto 0).comp (tendsto_iff_dist_tendsto_zero.mp
    (show Filter.Tendsto (fun y : X => y) (nhds x) (nhds x) from Filter.tendsto_id))
  simp only [Function.comp_def, Real.zero_rpow hβ.ne', mul_zero] at ht
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => by
    rw [Real.dist_eq]; exact h y x) ht

end PCF.LCMA
