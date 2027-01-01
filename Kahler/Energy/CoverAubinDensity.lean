module

public import Kahler.Energy.CoverAubinRicci
public import Kahler.JointCover
import Mathlib.Tactic.Ring

/-! # The signed Ricci density on a fixed probability space -/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory MatrixCalculus ComplexHessian ComplexCoordinates
open scoped Matrix.Norms.Operator ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u : a.Potential) {I : Set ℝ}

theorem traceRicci_chart {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source) :
    (b.frame u (a.e i y)).traceRicci = ((u.metric i y)⁻¹ * b.chartRicci i y).trace.re := by
  let x := a.e i y
  obtain ⟨ha, hg, _⟩ := (b.frame_metric_germ u x).self_of_nhds
  rw [(b.coordinates u x).center] at hg
  have e := relative_trace_change ha hg (b.frame_ricci u x).2
  have h := relative_trace_change (a.tr_unit hy (a.mem x)) (u.congruence hy (a.mem x))
    (b.chartRicci_transition hy (a.mem x))
  exact congrArg Complex.re (e.trans h.symm)

def ricciDensity (x : M) : ℝ := Real.exp (b.ratio u x) * (b.frame u x).traceRicci

/-- Work in any chart. Only the metric, not the normalizing frame, needs
a differentiable extension in the segment parameter at the endpoints. -/
theorem ricciDensity_continuous (v : ℝ → a.Potential)
    (ext : ∀ i, ∃ G : ℝ × (ι → ℂ) → Matrix ι ι ℂ, ∀ p ∈ I ×ˢ (a.e i).source,
      ContDiffAt ℝ 1 G p ∧ G p = (v p.1).metric i p.2) :
    ContinuousOn (Function.uncurry fun r => b.ricciDensity (v r)) (I ×ˢ univ) := by
  apply a.time_continuousOn
  intro i
  obtain ⟨G, hG⟩ := ext i
  let f (p : ℝ × (ι → ℂ)) := (G p).det.re / (b.metric i p.2).det.re *
    ((G p)⁻¹ * b.chartRicci i p.2).trace.re
  suffices c : ContinuousOn f (I ×ˢ (a.e i).source) by
    refine c.congr fun p hp => ?_
    unfold f
    rw [Function.uncurry_apply_pair, ricciDensity, b.exp_ratio _ hp.2, b.traceRicci_chart _ hp.2,
      (hG p hp).2]
  intro p hp
  have dg := (hG p hp).1
  have det : IsUnit (G p).det := by
    rw [(hG p hp).2]
    exact isUnit_iff_ne_zero.mpr ((v _).metric_det_pos hp.2).ne'
  have base := (contDiffAt_det (contDiff_gram X Y (b.smooth_at hp.2)
    (m := 1) (by norm_num))).continuousAt.re
  have ric := (b.continuous_chartRicci i).continuousAt ((a.e i).open_source.mem_nhds hp.2)
  have tr := continuousAt_trace_re ((contDiff_inv dg det).continuousAt.mul
    (ric.comp (continuousAt_snd (p := p))))
  exact (((contDiffAt_det dg).continuousAt.re.div (base.comp continuousAt_snd)
    (b.density_pos i _ hp.2).ne').mul tr).continuousWithinAt

theorem ricciDensity_segment (v : a.Potential) :
    ContinuousOn (Function.uncurry fun s => b.ricciDensity (u.segment v s))
      (Icc 0 1 ×ˢ univ) := by
  apply b.ricciDensity_continuous
  intro i
  refine ⟨fun p => u.metric i p.2 + p.1 • (v.metric i p.2 - u.metric i p.2), fun p hp =>
    ⟨?_, (u.segment_metric v hp.1 hp.2).symm⟩⟩
  have d (z : a.Potential) : ContDiffAt ℝ 1 (fun q : ℝ × (ι → ℂ) => z.metric i q.2) p :=
    (contDiff_gram X Y (z.smooth_at hp.2) (m := 1) (by norm_num)).comp p contDiffAt_snd
  exact (d u).add (contDiffAt_fst.smul ((d v).sub (d u)))

theorem ricciDensity_path (v : ℝ → a.Potential) (ho : IsOpen I)
    (joint : ∀ i, ContDiffOn ℝ 4 (fun p : ℝ × (ι → ℂ) => (v p.1).v i p.2)
      (I ×ˢ (a.e i).source)) {s : ℝ} (hs : s ∈ Icc 0 1) :
    ContinuousOn (Function.uncurry fun r => b.ricciDensity (u.segment (v r) s))
      (I ×ˢ univ) := by
  apply b.ricciDensity_continuous
  intro i
  refine ⟨fun p => u.metric i p.2 + s • ((v p.1).metric i p.2 - u.metric i p.2), fun p hp =>
    ⟨?_, (u.segment_metric _ hs hp.2).symm⟩⟩
  have d : ContDiffAt ℝ 1 (fun q : ℝ × (ι → ℂ) => u.metric i q.2) p :=
    (contDiff_gram X Y (u.smooth_at hp.2) (m := 1) (by norm_num)).comp p contDiffAt_snd
  have e := ((joint_metric v ho joint i).contDiffAt
    ((ho.prod (a.e i).open_source).mem_nhds hp)).of_le one_le_two
  exact d.add ((contDiffAt_const (c := s)).smul (e.sub d))

theorem segment_same {s : ℝ} (hs : s ∈ Icc 0 1) : b.segment b s = b := by
  apply eq_of_v
  funext i y
  rw [b.segment_v b hs]
  ring

variable {b u} [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {φ ψ : M → ℝ}

include w in
theorem Represents.ricci_integral (h : b.Represents u φ) (f : M → ℝ) :
    (∫ x, f x * (b.frame u x).traceRicci ∂u.probability ν) =
      ∫ x, f x * b.ricciDensity u x ∂b.probability ν := by
  rw [h.probability_ratio w ν, integral_exp_density (b.continuous_ratio _)]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)

include w in
theorem Represents.ricci_integral_continuous [Nonempty M] {v : a.Potential}
    (h : b.Represents u φ) (k : b.Represents v ψ) {f : M → ℝ} (cf : Continuous f) :
    ContinuousOn (fun s => ∫ x, f x * (b.frame (u.segment v s) x).traceRicci
      ∂(u.segment v s).probability ν) (Icc 0 1) := by
  have c : ContinuousOn (Function.uncurry fun s x => f x * b.ricciDensity (u.segment v s) x)
      (Icc 0 1 ×ˢ univ) :=
    (cf.comp continuous_snd).continuousOn.mul (b.ricciDensity_segment u v)
  exact (continuousOn_integral_of_compact_support (μ := b.probability ν)
    isCompact_univ c (fun _ _ _ hx => absurd (mem_univ _) hx)).congr
      (fun _ hs => (h.between k hs).ricci_integral w ν f)

end Kahler.ComplexCover.Potential
