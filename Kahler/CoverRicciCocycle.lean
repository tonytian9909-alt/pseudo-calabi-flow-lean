module

public import Kahler.CoverTwistIntegral
public import Kahler.CoverRicciShift
public import Kahler.DetPencil
public import Kahler.CompactParameter

/-! # The Ricci cocycle and the average of the Ricci trace

Differentiate the ordinary cocycle after shifting all three metrics by
the same multiple of Ric(b). The reference probability volume remains
fixed. A common parameter neighborhood covers the full closed segment.
Only the fixed background needs C⁴ log volume.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory Filter MatrixCalculus
open scoped Topology ComplexOrder Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} {b u v : a.Potential} {φ ψ f : M → ℝ}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include w

theorem Represents.ricciShift_deriv (h : b.Represents u φ) (k : b.Represents v ψ)
    (hb : b.RegularLogVolume) (cf : Continuous f) :
    HasDerivAt (fun t => b.fixedEnergy ν (b.ricciShift u t) (b.ricciShift v t) f)
      (b.ricciPrimitive ν u v f) 0 := by
  let z (t r : ℝ) := (b.ricciShift u t).segment (b.ricciShift v t) r
  let F (t r : ℝ) (x : M) := Real.exp (b.ratio (z t r) x) * f x
  let g (r : ℝ) (x : M) := f x * b.ricciDensity (u.segment v r) x
  have eq : b.ricciPrimitive ν u v f =
      ∫ r in (0 : ℝ)..1, ∫ x, g r x ∂b.probability ν := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun r hr => (h.between k hr).ricci_integral w ν f
  let S := {t : ℝ | ∀ r ∈ Icc (0:ℝ) 1, ∀ i y, y ∈ (a.e i).source →
    (z t r).metric i y = (u.segment v r).metric i y + t • b.chartRicci i y}
  have hs : S ∈ 𝓝 (0:ℝ) := b.ricciShift_segment_metric u v hb
  have chart {r : ℝ} (hr : r ∈ Icc 0 1) {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source)
      {t : ℝ} (ht : t ∈ S) :
      F t r (a.e i y) = ((u.segment v r).metric i y + t • b.chartRicci i y).det.re /
        (b.metric i y).det.re * f (a.e i y) := by
    unfold F
    rw [b.exp_ratio _ hy, ht r hr i y hy]
  rw [eq]
  refine CompactParameter.hasDerivAt_intervalIntegral_integral (b.probability ν)
    (f := F) (g := g) (n := Fintype.card ι) hs (fun t _ => ?_) ?_ ?_ ?_
  · exact (b.exp_ratio_segment (b.ricciShift u t) (b.ricciShift v t)).mul
      (cf.comp continuous_snd).continuousOn
  · exact (cf.comp continuous_snd).continuousOn.mul (b.ricciDensity_segment u v)
  · intro r hr x
    let i := a.index x
    let y := a.point x
    have hy : y ∈ (a.e i).source := a.point_mem x
    obtain ⟨q, hq, eq⟩ := det_pencil_poly ((u.segment v r).metric i y) (b.chartRicci i y)
    let c := (b.metric i y).det.re
    refine ⟨q * Polynomial.C (c⁻¹ * f x), (Polynomial.natDegree_mul_C_le _ _).trans hq,
      fun t ht => ?_⟩
    have e := chart hr hy ht
    rw [show a.e i y = x from a.point_eq x, eq] at e
    rw [e, Polynomial.eval_mul, Polynomial.eval_C, div_eq_mul_inv, mul_assoc]
  · intro r hr x
    suffices step : ∀ i y, y ∈ (a.e i).source →
        HasDerivAt (fun t => F t r (a.e i y)) (g r (a.e i y)) 0 by
      simpa only [point_eq] using step (a.index x) _ (a.point_mem x)
    intro i y hy
    have d := ((det_pencil_deriv ((u.segment v r).metric i y) (b.chartRicci i y)
      ((u.segment v r).metric_det_pos hy)).div_const (b.metric i y).det.re).mul_const
        (f (a.e i y))
    unfold g ricciDensity
    rw [b.exp_ratio _ hy, b.traceRicci_chart _ hy, mul_comm (f _), ← mul_div_right_comm]
    exact d.congr_of_eventuallyEq (mem_of_superset hs fun _ ht => chart hr hy ht)

theorem Represents.ricciPrimitive_cocycle (h : b.Represents u φ) (k : b.Represents v ψ)
    (hb : b.RegularLogVolume) :
    b.ricciPrimitive ν b v ψ - b.ricciPrimitive ν b u φ =
      b.ricciPrimitive ν u v (ψ - φ) := by
  have cf := a.continuous_test h.twice
  have cg := a.continuous_test k.twice
  have d := (b.represents_self.ricciShift_deriv w ν k hb cg).sub
    (b.represents_self.ricciShift_deriv w ν h hb cf)
  refine d.unique ((h.ricciShift_deriv w ν k hb (cg.sub cf)).congr_of_eventuallyEq ?_)
  filter_upwards [h.ricciShift b hb, k.ricciShift b hb] with t ht kt
  exact ht.fixedEnergy_cocycle b w ν kt

omit w [CompactSpace M] [Nonempty M] in
theorem ricciPrimitive_one (b u : a.Potential) :
    b.ricciPrimitive ν u u 1 = ∫ x, (b.frame u x).traceRicci ∂u.probability ν := by
  let c := ∫ x, (b.frame u x).traceRicci ∂u.probability ν
  have e : (∫ _ in (0:ℝ)..1, c) = c := by simp
  refine Eq.trans ?_ e
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro r hr
  simp only [u.segment_same hr, Pi.one_apply, one_mul, c]

/-- The mean of trᵤ Ric(b) equals the background mean scalar curvature.
Differentiate the equality of volumes in the shifted class. -/
theorem Represents.mean_traceRicci (h : b.Represents u φ) (hb : b.RegularLogVolume) :
    (∫ x, (b.frame u x).traceRicci ∂u.probability ν) =
      ∫ x, (b.frame b x).traceRicci ∂b.probability ν := by
  rw [← b.ricciPrimitive_one ν u, ← b.ricciPrimitive_one ν b]
  have cf : Continuous (1 : M → ℝ) := continuous_const
  refine (h.ricciShift_deriv w ν h hb cf).unique
    ((b.represents_self.ricciShift_deriv w ν b.represents_self hb cf).congr_of_eventuallyEq ?_)
  filter_upwards [h.ricciShift b hb] with t ht
  exact ht.fixedEnergy_one b w ν

end Kahler.ComplexCover.Potential
