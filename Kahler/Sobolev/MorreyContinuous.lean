module

public import Kahler.Sobolev.MorreyLinear
public import Kahler.SmoothJet
import Kahler.TraceLp
import Mathlib.Tactic.NormNum

/-! # Interior Hölder continuity in the parameter

Continuous Lᵖ paths of the value and its derivative suffice for
classical C¹ slices. Only the compact set on which Hölder regularity
is requested must have a margin inside the open domain. The estimate
allows equality at the Morrey exponent.
-/
@[expose] public section
namespace Kahler.Morrey
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem moment_subset {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {ν : Measure X} {U D : Set X} {u : Lp F p (ν.restrict U)} {f : X → F}
    (ht : p ≠ ∞) (inc : D ⊆ U) (eq : ⇑u =ᵐ[ν.restrict U] f) :
    (∫ z in D, ‖f z‖ ^ p.toReal ∂ν) ≤ ‖u‖ ^ p.toReal := by
  rw [lp_moment_of_ae ht eq]
  have hp := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  exact setIntegral_mono_set (((Lp.memLp u).ae_eq eq).integrable_norm_rpow hp ht)
    (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _) (Eventually.of_forall inc)

variable {W B : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [CompleteSpace B] {ν : Measure W} [ν.IsAddHaarMeasure]
  {K U : Set W} [CompactSpace ↥K] {α : ℝ}

/-- The same bound holds for differences, including when both norms vanish. -/
theorem field_bound_of_lp (ν : Measure W) [ν.IsAddHaarMeasure]
    (hk : IsCompact K) (ho : IsOpen U) (sub : K ⊆ U)
    (ht : p ≠ ∞) (ha : 0 < α) (gap : α ≤ exponent W p.toReal) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f : W → B, ContDiffOn ℝ 1 f U →
      ∀ (v : Lp B p (ν.restrict U)) (d : Lp (W →L[ℝ] B) p (ν.restrict U)),
      ⇑v =ᵐ[ν.restrict U] f → ⇑d =ᵐ[ν.restrict U] fderiv ℝ f →
      ∀ w : Little.Space α ↥K B, (∀ x : K, Little.ev x w = f x) →
        ‖w‖ ≤ L * max ‖v‖ ‖d‖ := by
  have hp : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ht (Fact.out : 1 ≤ p)
  obtain ⟨V,op,inside,inc,hc⟩ := exists_open_between_and_isCompact_closure hk ho sub
  have near := inside.trans (interior_maximal (subset_closure (s := V)) op)
  obtain ⟨L,hL,est⟩ := interior_linear_bound (B := B) ν hk hc ho inc near hp ha gap
  refine ⟨L,hL,fun f reg v d val der => est f reg _
    ((norm_nonneg _).trans (le_max_left _ _)) ?_⟩
  exact ⟨(moment_subset ht inc val).trans (Real.rpow_le_rpow (norm_nonneg _)
      (le_max_left _ _) ENNReal.toReal_nonneg),
    (moment_subset ht inc der).trans (Real.rpow_le_rpow (norm_nonneg _)
      (le_max_right _ _) ENNReal.toReal_nonneg)⟩

/-- There is no compactness assumption on the parameter space. -/
theorem continuous_field_of_lp {T : Type*} [TopologicalSpace T] {f : T → W → B}
    {v : T → Lp B p (ν.restrict U)} {d : T → Lp (W →L[ℝ] B) p (ν.restrict U)}
    (hk : IsCompact K) (ho : IsOpen U) (sub : K ⊆ U)
    (ht : p ≠ ∞) (ha : 0 < α) (lt : α < 1) (gap : α ≤ exponent W p.toReal)
    (reg : ∀ t, ContDiffOn ℝ 1 (f t) U)
    (cv : Continuous v) (cd : Continuous d)
    (val : ∀ t, ⇑(v t) =ᵐ[ν.restrict U] f t)
    (der : ∀ t, ⇑(d t) =ᵐ[ν.restrict U] fderiv ℝ (f t)) :
    ∃ w : T → Little.Space α ↥K B, Continuous w ∧ ∀ t, ∀ x : K, Little.ev x (w t) = f t x := by
  let w (t : T) := Little.Jet.field ha lt hk ho sub (reg t)
  obtain ⟨L,_,est⟩ := field_bound_of_lp (B := B) ν hk ho sub ht ha gap
  refine ⟨w,continuous_iff_continuousAt.mpr fun s => ?_,fun _ _ => rfl⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have bound := ((tendsto_iff_norm_sub_tendsto_zero.mp (cv.tendsto s)).max
    (tendsto_iff_norm_sub_tendsto_zero.mp (cd.tendsto s))).const_mul L
  rw [max_self, mul_zero] at bound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound
    (fun _ => norm_nonneg _) fun t => ?_
  refine est (f t - f s) ((reg t).sub (reg s)) (v t - v s) (d t - d s)
    ((Lp.coeFn_sub _ _).trans ((val t).sub (val s))) ?_ _ (fun x => by rw [map_sub]; rfl)
  refine (Lp.coeFn_sub _ _).trans (((der t).sub (der s)).trans ?_)
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  exact (fderiv_sub (((reg t).contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero)
    (((reg s).contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero)).symm

end Kahler.Morrey
