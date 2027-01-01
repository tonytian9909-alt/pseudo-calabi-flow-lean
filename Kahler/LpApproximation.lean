module

public import Kahler.TraceLp
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Strong approximation with chosen representatives

Keep ordinary functions for the differential identities and use Lᵖ
classes only to take limits. This allows estimates on a smaller domain
and multiplication by bounded, spatially varying coefficients.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter
open scoped ENNReal Topology

variable {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedAddCommGroup F]
  {μ ν : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : ℕ → X → E} {u v : X → E}

structure LpApprox (μ : Measure X) (p : ℝ≥0∞) (f : ℕ → X → E) (u : X → E) : Prop where
  seq : ∀ n, MemLp (f n) p μ
  mem : MemLp u p μ
  small : Tendsto (fun n => eLpNorm (f n - u) p μ) atTop (𝓝 0)

namespace LpApprox

theorem tendsto (h : LpApprox μ p f u) :
    Tendsto (fun n => (h.seq n).toLp (f n)) atTop (𝓝 (h.mem.toLp u)) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f h.seq u h.mem).mpr h.small

omit [Fact (1 ≤ p)] in
theorem mono (h : LpApprox μ p f u) (le : ν ≤ μ) : LpApprox ν p f u :=
  ⟨fun n => (h.seq n).mono_measure le, h.mem.mono_measure le,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.small
      (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ le)⟩

omit [Fact (1 ≤ p)] in
theorem congr (h : LpApprox μ p f u)
    (e : ∀ n, f n =ᵐ[μ] g n) (eq : u =ᵐ[μ] v) : LpApprox μ p g v :=
  ⟨fun n => (h.seq n).ae_eq (e n), h.mem.ae_eq eq,
    h.small.congr fun n => eLpNorm_congr_ae ((e n).sub eq)⟩

theorem sub (h : LpApprox μ p f u) (k : LpApprox μ p g v) :
    LpApprox μ p (fun n => f n - g n) (u - v) := by
  refine ⟨fun n => (h.seq n).sub (k.seq n), h.mem.sub k.mem, ?_⟩
  have lim := h.small.add k.small
  rw [zero_add] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => bot_le) fun n => ?_
  rw [sub_sub_sub_comm]
  exact eLpNorm_sub_le Fact.out

theorem add (h : LpApprox μ p f u) (k : LpApprox μ p g v) :
    LpApprox μ p (fun n => f n + g n) (u + v) := by
  refine ⟨fun n => (h.seq n).add (k.seq n), h.mem.add k.mem, ?_⟩
  have lim := h.small.add k.small
  rw [zero_add] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => bot_le) fun n => ?_
  rw [add_sub_add_comm]
  exact eLpNorm_add_le Fact.out

theorem moment (h : LpApprox μ p f u) (ht : p ≠ ∞) :
    Tendsto (fun n => ∫ x, ‖f n x‖ ^ p.toReal ∂μ) atTop
      (𝓝 (∫ x, ‖u x‖ ^ p.toReal ∂μ)) := by
  rw [← lp_moment_of_ae ht h.mem.coeFn_toLp]
  exact (h.tendsto.norm.rpow_const (Or.inr ENNReal.toReal_nonneg)).congr
    fun n => lp_moment_of_ae ht (h.seq n).coeFn_toLp

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

omit [Fact (1 ≤ p)] in
theorem apply_field (h : LpApprox μ p f u) {A : X → E →L[ℝ] F}
    (meas : AEStronglyMeasurable A μ) {C : ℝ} (cap : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) :
    LpApprox μ p (fun n x => A x (f n x)) (fun x => A x (u x)) := by
  have bound (g : X → E) : ∀ᵐ x ∂μ, ‖A x (g x)‖ ≤ C * ‖g x‖ :=
    cap.mono fun x hx => (A x).le_of_opNorm_le hx _
  have mem {g : X → E} (m : MemLp g p μ) : MemLp (fun x => A x (g x)) p μ := by
    have ev : Continuous (fun a : (E →L[ℝ] F) × E => a.1 a.2) :=
      continuous_fst.clm_apply continuous_snd
    exact m.of_le_mul (ev.comp_aestronglyMeasurable (meas.prodMk m.aestronglyMeasurable)) (bound g)
  refine ⟨fun n => mem (h.seq n),mem h.mem,?_⟩
  have lim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) h.small
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => bot_le) fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((mem (h.seq n)).sub (mem h.mem)).aestronglyMeasurable ?_ _
  simpa only [Pi.sub_apply, map_sub] using bound (f n - u)

omit [Fact (1 ≤ p)] in
theorem map (h : LpApprox μ p f u) (A : E →L[ℝ] F) :
    LpApprox μ p (fun n => A ∘ f n) (A ∘ u) :=
  h.apply_field (A := fun _ => A) aestronglyMeasurable_const (ae_of_all _ fun _ => le_rfl)

theorem pair {g : ℕ → X → F} {v : X → F} (h : LpApprox μ p f u) (k : LpApprox μ p g v) :
    LpApprox μ p (fun n x => (f n x, g n x)) (fun x => (u x, v x)) := by
  have a := h.map (ContinuousLinearMap.inl ℝ E F)
  have b := k.map (ContinuousLinearMap.inr ℝ E F)
  simpa only [Function.comp_def, Pi.add_def,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk,
    zero_add, add_zero] using a.add b

end LpApprox
end Kahler
