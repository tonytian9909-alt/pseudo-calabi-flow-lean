module

public import Kahler.VolumePencil
public import Kahler.SegmentOperator
import Kahler.VolumeUnits
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Interchanging variations in a Kähler volume pencil

The ordinary derivative in the positive pencil parameter is related to
a right derivative at the starting background. We use the weighted
Laplacian on the closed segment to reach the endpoint, then Green
symmetry to exchange the two test functions.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set Filter MeasureTheory
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u v : a.Potential} {φ f g : M → ℝ}

theorem Represents.segment_right (dir : b.Represents v g) (u : a.Potential)
    {r : ℝ} (hr : r ∈ Icc 0 1) :
    (b.segment u r).Represents (v.segment u r) ((1-r) • g) := by
  intro i y hy
  rw [segment_v _ _ hr, segment_v _ _ hr, Pi.smul_apply, smul_eq_mul, ← dir i y hy]
  ring

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

section
include w

theorem Represents.continuous_segment_pairing [Nonempty M] (rep : b.Represents u φ)
    (hf : Continuous f) (hg : a.Twice g) :
    ContinuousOn (fun s => (b.segment u s).pairing ν f g) (Icc 0 1) := by
  have c := (b.continuous_segment_operator b u hg).mul (hf.comp continuous_snd).continuousOn
  let z := fun s x => Real.exp (b.ratio (b.segment u s) x) * (b.segment u s).laplacian g x * f x
  have cz : ContinuousOn (Function.uncurry z) (Icc 0 1 ×ˢ univ) := c
  refine (continuousOn_integral_of_compact_support (μ := b.probability ν) isCompact_univ
    cz (fun _ _ _ hx => absurd (mem_univ _) hx)).neg.congr ?_
  intro s hs
  simp only [Pi.neg_apply]
  rw [pairing, (rep.segment hs).probability_ratio w ν, integral_exp_density (b.continuous_ratio _)]
  simp only [z, mul_assoc, mul_comm (f _)]

/-- The derivative is taken on the right because the segment is
constant outside the unit interval. -/
theorem Represents.segmentMean_right_deriv [Nonempty M] (rep : b.Represents u φ)
    (hf : Continuous f) :
    HasDerivWithinAt (b.segmentMean ν u f) (-b.pairing ν f φ) (Ici 0) 0 := by
  have diff := fun s (hs : s ∈ Ioo (0:ℝ) 1) => rep.segmentMean_deriv w ν hf hs
  have hz := left_mem_Icc.mpr (show (0:ℝ) ≤ 1 from zero_le_one)
  refine hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun s hs => (diff s hs).differentiableAt.differentiableWithinAt)
    (((rep.segmentMean_continuous w ν hf) 0 hz).mono Ioo_subset_Icc_self)
    (Ioo_mem_nhdsGT zero_lt_one) ?_
  have tend := (((rep.continuous_segment_pairing w ν hf rep.twice).neg 0 hz).tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one)))
  simp only [Pi.neg_apply, segment_zero] at tend
  refine tend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with s hs
  exact (diff s hs).deriv.symm

theorem Represents.segment_volume [Nonempty M] (rep : b.Represents u φ)
    (f : M → ℝ) (s : ℝ) :
    (∫ x, f x ∂(b.segment u s).volume ν) = (b.volume ν).real univ * b.segmentMean ν u f s := by
  have mass : (b.volume ν).real univ = ((b.segment u s).volume ν).real univ := by
    by_cases hs : s ∈ Icc (0:ℝ) 1
    · exact (rep.segment hs).mass_real w ν
    · rw [b.segment_of_notMem u hs]
  rw [mass, segmentMean, ← (b.segment u s).inVolumeUnits_probability ν,
    integral_inVolumeUnits]
  simp only [inVolumeUnits_probability, referenceMass]

omit w in
private theorem homogeneous_derivative (n : ℕ) {m : ℝ → ℝ} {d t : ℝ}
    (ht : 0 < t) (hm : HasDerivAt m d (t/(1+t))) :
    (1+t) * deriv (fun x : ℝ => (1+x)^n * m (x/(1+x))) t -
        n * ((1+t)^n * m (t/(1+t))) =
      (1+t)^n * ((1 - t/(1+t)) * d) := by
  have hp : 0 < 1+t := by positivity
  have h := (hasDerivAt_id' t).const_add 1
  have dr := (hasDerivAt_id' t).div h hp.ne'
  have dm := hm.comp t dr
  have de := (h.fun_pow n).mul dm
  change HasDerivAt (fun x : ℝ => (1+x)^n * m (x/(1+x))) _ t at de
  rw [de.deriv]
  simp only [Function.comp_apply, Pi.div_apply]
  cases n with
  | zero => simp only [Nat.cast_zero, zero_mul, zero_add, sub_zero, pow_zero]; field_simp
  | succ n => simp only [Nat.add_one_sub_one, pow_succ]; field_simp; ring

/-- A moving first endpoint can be differentiated by fixing both
interpolated endpoints and varying the segment parameter at zero. -/
theorem Represents.pencil_background_deriv [Nonempty M] (dir : b.Represents v g)
    (u : a.Potential) (hf : Continuous f) {t : ℝ} (ht : 0 < t) :
    let r := t / (1+t)
    let p := b.segment u r
    HasDerivWithinAt (fun s => (b.segment v s).volumePencil u ν f t)
      ((1+t)^Fintype.card ι * ((p.volume ν).real univ * -p.pairing ν f ((1-r) • g)))
      (Ici 0) 0 := by
  intro r p
  have hr : r ∈ Icc 0 1 :=
    ⟨div_nonneg ht.le (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
  have ds := dir.segment_right u hr
  have d := ds.segmentMean_right_deriv w ν hf
  have d' := (d.const_mul ((p.volume ν).real univ)).const_mul ((1+t)^Fintype.card ι)
  refine d'.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
  filter_upwards [Icc_mem_nhdsGE (show (0:ℝ) < 1 from zero_lt_one)] with s hs
  have e : (b.segment v s).segment u r = p.segment (v.segment u r) s := by
    apply eq_of_v
    funext i x
    simp only [p, segment_v _ _ hr, segment_v _ _ hs]
    ring
  unfold volumePencil
  rw [show t / (1+t) = r from rfl, e, ds.segment_volume w ν f s]

private theorem segment_formula [Nonempty M] (rep : b.Represents u φ) (g : M → ℝ) :
    b.volumePencil u ν g = fun s => (1+s)^Fintype.card ι *
      ((b.volume ν).real univ * b.segmentMean ν u g (s / (1+s))) := by
  funext s
  rw [volumePencil, rep.segment_volume w ν]

end

/-- The weighted derivative compensates exactly for variation of the
homogeneity factor. No uniform lower metric bound is used. -/
theorem Represents.pencil_variation (rep : b.Represents u φ) (w : a.Partition)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (dir : b.Represents v g) {t : ℝ} (ht : 0 < t) :
    HasDerivWithinAt (fun s => (b.segment v s).volumePencil u ν φ t)
      ((1+t) * deriv (b.volumePencil u ν g) t - (Fintype.card ι:ℝ) * b.volumePencil u ν g t)
      (Ici 0) 0 := by
  rcases isEmpty_or_nonempty M with empty | inhabited
  · unfold volumePencil
    simp only [integral_of_isEmpty, mul_zero, deriv_const, sub_zero]
    exact (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt
  let r := t / (1+t)
  let p := b.segment u r
  have hr : r ∈ Ioo 0 1 :=
    ⟨div_pos ht (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
  have d := (rep.segmentMean_deriv w ν (a.continuous_test dir.twice) hr).const_mul
    ((b.volume ν).real univ)
  rw [segment_formula w ν rep g, homogeneous_derivative _ ht d]
  have mass : (b.volume ν).real univ = (p.volume ν).real univ :=
    (rep.segment (Ioo_subset_Icc_self hr)).mass_real w ν
  have scaled := (dir.segment_right u (Ioo_subset_Icc_self hr)).twice
  have h := dir.pencil_background_deriv w ν u (a.continuous_test rep.twice) ht
  dsimp only at h
  rw [mass]
  rw [pairing_comm _ w ν rep.twice scaled, pairing_smul] at h
  convert h using 1
  ring

end Kahler.ComplexCover.Potential
