module

public import Kahler.Parabolic.ParabolicResponse
import Mathlib.Topology.MetricSpace.Contracting

/-! # A heat equation with proportional endpoint values

The forcing cancels when comparing two trajectories. Thus the Schauder
estimate controls the return map for any choice of solutions.
-/
@[expose] public section
namespace Kahler.Parabolic.Heat
open Set
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]
  {ι D : E →L[ℝ] F} {C T k : ℝ}

theorem endpoint_of_continuous (h : Heat ι D T C) (ht : 0 < T) {w : ℝ} (hw : C < w)
    {g : ℝ → F} (hg : ContinuousOn g (Icc 0 T)) :
    ∃ (a : E) (u : ℝ → E), Solves ι D T a g u ∧ u T = w • a := by
  have pos := h.pos.trans hw
  let u (a : E) := (h.solve T ht le_rfl a g hg).choose
  have sol (a : E) : Solves ι D T a g (u a) := (h.solve T ht le_rfl a g hg).choose_spec
  let R (a : E) := w⁻¹ • u a T
  let K : ℝ≥0 := ⟨w⁻¹ * C, mul_nonneg (inv_pos.mpr pos).le h.pos.le⟩
  have contract : ContractingWith K R := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    · change w⁻¹ * C < 1
      rwa [inv_mul_lt_iff₀ pos, mul_one]
    · change dist (w⁻¹ • u a T) (w⁻¹ • u b T) ≤ w⁻¹ * C * dist a b
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr pos).le, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr pos).le
      simpa only [Pi.sub_apply, add_zero] using
        h.schauder T ht le_rfl _ _ _ ((sol a).sub (sol b)) T (right_mem_Icc.mpr ht.le)
          0 (fun _ _ => by simp)
  let a := contract.fixedPoint R
  have eq : w⁻¹ • u a T = a := contract.fixedPoint_isFixedPt
  exact ⟨a, u a, sol a, (smul_inv_smul₀ pos.ne' _).symm.trans (congrArg (w • ·) eq)⟩

theorem endpoint (h : Heat ι D 1 C) (hk : C < weight k 1) (f : F) :
    ∃ (a : E) (u : ℝ → E), Solves ι D 1 a (fun t => weight k t • f) u ∧
      u 1 = weight k 1 • a :=
  h.endpoint_of_continuous zero_lt_one hk ((weight_cont k).smul continuous_const).continuousOn

end Kahler.Parabolic.Heat
