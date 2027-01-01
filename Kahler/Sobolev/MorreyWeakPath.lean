module

public import Kahler.InteriorPath
public import Kahler.SpatialFirstPath
public import Kahler.Sobolev.MorreyCompletion
public import Kahler.LpApproximation
import Kahler.HolderSpaces.LittlePullback
import Kahler.WeakJetApproximation
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

/-! # Interior first-order Hölder paths for continuous weak solutions

Approximate the value and both weak derivatives on one intermediate
domain. The approximants need no continuity in the parameter. Morrey
completion gives two continuous paths and the closed graph of the
interior derivative identifies them as the value and differential of
the original continuous function, even on compact sets of measure zero.
-/

@[expose] public section
namespace Kahler
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}

namespace Morrey
variable {T B : Type*} [TopologicalSpace T] [NormedAddCommGroup B] [NormedSpace ℝ B]

private theorem continuous_local_toLp {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {v : T → Lp B p μ} {g : T → X → B}
    (le : ν ≤ μ) (cv : Continuous v) (eq : ∀ t, ⇑(v t) =ᵐ[μ] g t)
    (mem : ∀ t, MemLp (g t) p ν) : Continuous (fun t => (mem t).toLp (g t)) := by
  have dom : ν ≤ (1 : ℝ≥0∞) • μ := by simpa using le
  refine ((Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top dom).continuous.comp cv).congr fun t => ?_
  exact Lp.ext ((Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top dom (v t)).trans
    (((eq t).filter_mono (ae_mono le)).trans (mem t).coeFn_toLp.symm))

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {ν : Measure W} [ν.IsAddHaarMeasure] {K V : Set W}

/-- A family of C¹ approximations determines a continuous path of interior
representatives. Only the two limiting Lᵖ fields have to vary continuously. -/
theorem continuous_field_of_approx [CompactSpace ↥K] [CompleteSpace B]
    (hk : IsCompact K) (ov : IsOpen V) (sub : K ⊆ V)
    (ht : p ≠ ∞) (ha : 0 < α) (lt : α < 1) (gap : α ≤ exponent W p.toReal)
    {f : T → ℕ → W → B} {g : T → W → B} {G : T → W → W →L[ℝ] B}
    (reg : ∀ t n, ContDiffOn ℝ 1 (f t n) V)
    (val : ∀ t, LpApprox (ν.restrict V) p (f t) (g t))
    (der : ∀ t, LpApprox (ν.restrict V) p (fun n => fderiv ℝ (f t n)) (G t))
    (cv : Continuous (fun t => (val t).mem.toLp (g t)))
    (cd : Continuous (fun t => (der t).mem.toLp (G t))) :
    ∃ w : T → Little.Space α ↥K B, Continuous w ∧ ∀ t,
      Tendsto (fun n => Little.forget (Little.Jet.field ha lt hk ov sub (reg t n)))
        atTop (𝓝 (Little.forget (w t))) ∧
      ∀ᵐ x ∂ν.restrict K, ∀ h : x ∈ K, Little.ev ⟨x,h⟩ (w t) = g t x := by
  obtain ⟨L,w,_,bd,rep⟩ := fields_of_approx (ν := ν) hk ov sub ht ha lt gap reg
    (fun t n => ((val t).seq n).coeFn_toLp) (fun t n => ((der t).seq n).coeFn_toLp)
    (fun t => (val t).tendsto) (fun t => (der t).tendsto)
  refine ⟨w,continuous_iff_continuousAt.mpr fun s => ?_,fun t => ⟨?_,?_⟩⟩
  · rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have lim := ((tendsto_iff_dist_tendsto_zero.mp (cv.tendsto s)).max
      (tendsto_iff_dist_tendsto_zero.mp (cd.tendsto s))).const_mul L
    rw [max_self, mul_zero] at lim
    exact squeeze_zero (fun _ => dist_nonneg) (fun t => bd t s) lim
  · refine ContinuousMap.tendsto_iff_tendstoUniformly.mpr (Metric.tendstoUniformly_iff.mpr ?_)
    intro ε he
    filter_upwards [(rep t).1 ε he] with n hn x
    rw [dist_comm]
    exact hn x
  · filter_upwards [(rep t).2, ae_restrict_of_ae_restrict_of_subset sub
      (val t).mem.coeFn_toLp] with x hx ex h
    exact (hx h).trans ex

omit [FiniteDimensional ℝ W] [NormedSpace ℝ W] in
private theorem eq_on_closure {D : Set W} {g : W → B} {w : Little.Space α ↥(closure D) B}
    (od : IsOpen D) (cg : ContinuousOn g (closure D))
    (eq : ∀ᵐ x ∂ν.restrict (closure D), ∀ h : x ∈ closure D, Little.ev ⟨x,h⟩ w = g x) :
    ∀ x : closure D, g x = Little.forget w x := by
  let G := Function.extend Subtype.val (Little.forget w) 0
  have val (x : closure D) : G x = Little.forget w x :=
    Subtype.val_injective.extend_apply _ _ x
  have cG : ContinuousOn G (closure D) := continuousOn_iff_continuous_domRestrict.mpr
    ((Little.forget w).continuous.congr fun x => (val x).symm)
  have ae : g =ᵐ[ν.restrict (closure D)] G := by
    filter_upwards [eq, ae_restrict_mem isClosed_closure.measurableSet] with x hx xd
    exact (hx xd).symm.trans (val ⟨x,xd⟩).symm
  have dense := closure_mono (interior_maximal (subset_closure (s := D)) od)
  exact fun x => (Measure.eqOn_of_ae_eq ae cg cG dense x.property).trans (val x)

private theorem continuous_restriction {X : Type*} [MetricSpace X] {K D : Set X}
    [CompactSpace ↥K] [CompactSpace ↥D]
    {w : T → Little.Space α ↥D B} (ha : 0 < α) (incl : K ⊆ D) (cw : Continuous w) :
    ∃ u : T → Little.Space α ↥K B, Continuous u ∧
      ∀ t x, Little.ev x (u t) = Little.ev (inclusion incl x) (w t) := by
  have iso : Isometry (inclusion incl) := fun _ _ => rfl
  exact ⟨fun t => Little.pull ha iso.lipschitzWith (w t),
    Little.continuous_pull ha (g := fun _ => inclusion incl) cw
      (iso.continuous.comp continuous_snd)
      (fun _ => ⟨1, Eventually.of_forall fun _ => iso.lipschitzWith⟩) (fun _ _ => rfl),
    fun _ _ => rfl⟩

end Morrey

namespace ContinuousW2pOn
open Morrey Schauder
variable {I : Set ℝ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {ν : Measure W} [ν.IsAddHaarMeasure]
  {U K : Set W} {f : ℝ → W → ℝ}

/-- Simultaneously obtain the first-order path and the differentiability
needed to use its derivative in first-order spatial bounds. The extra
compact neighborhood keeps every point of K in the interior. -/
theorem firstPath_and_differentiable
    (h : ContinuousW2pOn ν U p I f) (ho : IsOpen U) (hk : IsCompact K) (sub : K ⊆ U)
    (reg : ∀ t ∈ I, ContinuousOn (f t) U)
    (ht : p ≠ ∞) (ha : 0 < α) (lt : α < 1) (gap : α ≤ exponent W p.toReal) :
    Little.FirstPath α K (fun t : I => f t) ∧
      ∀ t : I, ∀ x ∈ K, DifferentiableAt ℝ (f t) x := by
  obtain ⟨V,ov,kv,vu,hv⟩ := exists_open_between_and_isCompact_closure hk ho sub
  obtain ⟨D,od,kd,dv,hd⟩ := exists_open_between_and_isCompact_closure hk ov kv
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk
  let : CompactSpace ↥(closure D) := isCompact_iff_compactSpace.mp hd
  obtain ⟨v,J,cv,cj,rep⟩ := h
  choose w sm val grad hess using fun t : I =>
    smooth_approximation_of_weak ht ho ov hv vu ((Lp.memLp (v t)).ae_eq (rep t).1)
      (Lp.memLp (J t)).fst (Lp.memLp (J t)).snd (rep t).2.1 (rep t).2.2
  have dom : ν.restrict V ≤ ν.restrict U := Measure.restrict_mono (subset_closure.trans vu) le_rfl
  let P := ContinuousLinearMap.fst ℝ (W →L[ℝ] ℝ) (Hess W)
  let Q := ContinuousLinearMap.snd ℝ (W →L[ℝ] ℝ) (Hess W)
  have c₀ := continuous_local_toLp dom cv (fun t => (rep t).1) (fun t => (val t).mem)
  have c₁ := continuous_local_toLp dom ((P.compLpL p _).continuous.comp cj)
    (fun t => P.coeFn_compLpL (J t)) (fun t => (grad t).mem)
  have c₂ := continuous_local_toLp dom ((Q.compLpL p _).continuous.comp cj)
    (fun t => Q.coeFn_compLpL (J t)) (fun t => (hess t).mem)
  have r₀ (t n) : ContDiffOn ℝ 1 (w t n) V := ((sm t n).of_le (by norm_num)).contDiffOn
  have r₁ (t n) : ContDiffOn ℝ 1 (fderiv ℝ (w t n)) V :=
    ((sm t n).fderiv_right (by norm_num)).contDiffOn
  obtain ⟨u,cu,eu⟩ := continuous_field_of_approx hd ov dv ht ha lt gap r₀ val grad c₀ c₁
  obtain ⟨g,cg,eg⟩ := continuous_field_of_approx hd ov dv ht ha lt gap r₁ grad hess c₁ c₂
  have eq (t : I) := eq_on_closure od
    ((reg t t.property).mono (dv.trans (subset_closure.trans vu))) (eu t).2
  have deriv (t : I) : HasInteriorDeriv (closure D) (Little.forget (u t)) (Little.forget (g t)) :=
    (isClosed_hasInteriorDeriv (closure D)).mem_of_tendsto
      ((eu t).1.prodMk_nhds (eg t).1)
      (Eventually.of_forall fun n => Little.Jet.deriv_field ha lt hd ov dv (r₀ t n) (r₁ t n))
  have inc := kd.trans (subset_closure (s := D))
  have inside := kd.trans (interior_maximal (subset_closure (s := D)) od)
  have diff (t : I) (x : K) : HasFDerivAt (f t) (Little.ev (inclusion inc x) (g t)) x :=
    (deriv t).hasFDerivAt (eq t) (inside x.property)
  obtain ⟨a,ca,ea⟩ := continuous_restriction ha inc cu
  obtain ⟨b,cb,eb⟩ := continuous_restriction ha inc cg
  exact ⟨⟨a,b,ca,cb,fun t x => ⟨(ea t x).trans (eq t (inclusion inc x)).symm,
    (eb t x).trans (diff t x).fderiv.symm⟩⟩, fun t x hx => (diff t ⟨x,hx⟩).differentiableAt⟩

/-- Morrey continuity up to the limiting exponent for a W²ᵖ path
with continuous representatives on each time slice. -/
theorem firstPath_of_continuous
    (h : ContinuousW2pOn ν U p I f) (ho : IsOpen U) (hk : IsCompact K) (sub : K ⊆ U)
    (reg : ∀ t ∈ I, ContinuousOn (f t) U)
    (ht : p ≠ ∞) (ha : 0 < α) (lt : α < 1) (gap : α ≤ exponent W p.toReal) :
    Little.FirstPath α K (fun t : I => f t) :=
  (h.firstPath_and_differentiable ho hk sub reg ht ha lt gap).1

end ContinuousW2pOn
end Kahler
