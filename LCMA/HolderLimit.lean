module

public import LCMA.Trace
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Order.Compact

/-! # Compactness for uniform Hölder estimates

Both bounds define closed conditions for pointwise convergence.
Arzelà–Ascoli upgrades compactness to the compact-open topology, hence
to uniform convergence when the underlying space is compact.
-/

@[expose] public section
namespace LCMA
open Filter Set Topology

variable {X : Type*} [PseudoMetricSpace X] {α M : ℝ}

/-- The bound on values and the Hölder constant may be chosen independently. -/
theorem isCompact_holderBound (ha : 0 < α) (M C : ℝ) :
    IsCompact {u : C(X, ℝ) | (∀ x, |u x| ≤ M) ∧ HolderBound α C u} := by
  let S := {u : C(X, ℝ) | (∀ x, |u x| ≤ M) ∧ HolderBound α C u}
  refine ArzelaAscoli.isCompact_of_equicontinuous S ?_ ?_
  · have eq : ContinuousMap.toFun '' S =
        Icc (fun _ : X => -M) (fun _ => M) ∩ {u | HolderBound α C u} := by
      ext u
      constructor
      · rintro ⟨v, ⟨bound, hold⟩, rfl⟩
        exact ⟨⟨fun x => (abs_le.mp (bound x)).1, fun x => (abs_le.mp (bound x)).2⟩, hold⟩
      · rintro ⟨⟨low, high⟩, hold⟩
        exact ⟨⟨u, hold.continuous ha⟩, ⟨fun x => abs_le.mpr ⟨low x, high x⟩, hold⟩, rfl⟩
    rw [eq]
    refine isCompact_Icc.inter_right ?_
    simp only [HolderBound, ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((continuous_apply x).sub (continuous_apply y)).abs continuous_const
  · have cont : Continuous (fun r : ℝ => C * r ^ α) :=
      continuous_const.mul (Real.continuous_rpow_const ha.le)
    refine Metric.equicontinuous_of_continuity_modulus (fun r => C * r ^ α)
      (by simpa only [Real.zero_rpow ha.ne', mul_zero] using cont.tendsto 0) _ ?_
    intro x y u
    rw [Real.dist_eq]
    exact u.property.2 x y

/-- Uniform subsequential convergence with no loss of exponent or constant. -/
theorem holder_subseq [CompactSpace X] (ha : 0 < α) (v : ℕ → C(X, ℝ))
    (hv : ∀ n, (∀ x, |v n x| ≤ M) ∧ HolderBound α M (v n)) :
    ∃ u : C(X, ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => v (φ n)) atTop (𝓝 u) ∧ (∀ x, |u x| ≤ M) ∧ HolderBound α M u := by
  obtain ⟨u, hu, φ, mono, lim⟩ :=
    (isCompact_holderBound (X := X) ha M M).tendsto_subseq (x := v) hv
  exact ⟨u, φ, mono, lim, hu⟩

end LCMA
