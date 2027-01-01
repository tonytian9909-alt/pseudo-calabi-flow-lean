module

public import Kahler.LeviMeasure
public import Kahler.Pluripotential.WeakLeviParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Passing Levi positivity to a locally integrable limit

The sequence is bounded below by its limit and above by its first term,
almost everywhere. Local integrability suffices since each test is
supported in a compact subset.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsLocallyFiniteMeasure ν]
  {U : Set E} {u : E → ℝ} {f : ℕ → E → ℝ}

theorem PositiveLeviCurrent.of_ae_limit (op : IsOpen U) (loc : LocallyIntegrableOn u U ν)
    (pos : ∀ n, ContinuousWeakPSHOn ν U (f n))
    (bounds : ∀ᵐ x ∂ν.restrict U, ∀ n, u x ≤ f n x ∧ f n x ≤ f 0 x)
    (lim : ∀ᵐ x ∂ν.restrict U, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    PositiveLeviCurrent ν U u := by
  apply PositiveLeviCurrent.of_nonneg op loc
  intro v g hg compact sub nn
  let k := lineTrace v g
  have ck : Continuous k := continuous_lineTrace v (hg.of_le (by simp))
  let K := tsupport g
  have hK : IsCompact K := compact.isCompact
  have eq (a : E → ℝ) : (∫ x in K, a x * k x ∂ν) = ∫ x, a x * lineTrace v g x ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [show k x = 0 from not_not.mp fun e => hx (support_lineTrace_subset v g e),mul_zero]
  rw [← eq]
  have upper : IntegrableOn (f 0) K ν :=
    ((pos 0).cont.mono sub).integrableOn_compact hK
  have dom : IntegrableOn (fun x => (‖u x‖ + ‖f 0 x‖) * ‖k x‖) K ν :=
    IntegrableOn.mul_continuousOn ((loc.integrableOn_compact_subset sub hK).norm.add upper.norm)
      ck.norm.continuousOn hK
  have conv : Tendsto (fun n => ∫ x in K, f n x * k x ∂ν) atTop
      (𝓝 (∫ x in K, u x * k x ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (((pos n).cont.mono sub).mul ck.continuousOn).aestronglyMeasurable hK.measurableSet)
      dom ?_ ?_
    · intro n
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sub bounds] with x hx
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨(neg_le_neg (le_add_of_nonneg_right (norm_nonneg _))).trans
        ((neg_abs_le (u x)).trans (hx n).1),
        (hx n).2.trans ((le_abs_self (f 0 x)).trans (le_add_of_nonneg_left (norm_nonneg _)))⟩
    · exact (ae_restrict_of_ae_restrict_of_subset sub lim).mono fun _ hx => hx.mul_const _
  apply ge_of_tendsto' conv
  intro n
  rw [eq]
  exact (pos n).nonneg v g hg compact sub nn

end Kahler
