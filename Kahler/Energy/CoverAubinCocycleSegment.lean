module

public import Kahler.Energy.CoverAubinRicci
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two affine directions in the space of Kähler potentials

The radial parameter interpolates from a fixed origin. The other
parameter moves both the endpoint and the test. Green symmetry moves
the Laplacian from one direction to the other.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u v : a.Potential} {φ ψ f g : M → ℝ} {s t : ℝ}

theorem segment_swap (b u v : a.Potential) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    b.segment (u.segment v t) s = (b.segment u s).segment (b.segment v s) t := by
  apply eq_of_v
  funext i x
  simp only [segment_v _ _ hs, segment_v _ _ ht]
  ring

theorem Represents.diff (h : b.Represents u φ) (k : b.Represents v ψ) :
    u.Represents v (ψ - φ) := by
  intro i y hy
  rw [Pi.sub_apply, ← k i y hy, ← h i y hy, sub_sub_sub_cancel_right]

theorem Represents.twice (h : b.Represents u φ) : a.Twice φ :=
  fun i => (h.smooth i).of_le (by norm_num)

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

omit [Nonempty M] [CompactSpace M] in
theorem pairing_smul (u : a.Potential) (f g : M → ℝ) (r : ℝ) :
    u.pairing ν (r • f) g = r * u.pairing ν f g := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, mul_neg]

theorem segmentMean_linear (b u : a.Potential) (hf : Continuous f) (hg : Continuous g)
    (p q r : ℝ) :
    b.segmentMean ν u (p • f + q • g) r =
      p * b.segmentMean ν u f r + q * b.segmentMean ν u g r := by
  have i {l : M → ℝ} (h : Continuous l) : Integrable l ((b.segment u r).probability ν) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [segmentMean, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add ((i hf).const_mul _) ((i hg).const_mul _), integral_const_mul, integral_const_mul]

theorem segmentMean_bound (b u : a.Potential) (t : ℝ) {B : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ B) : ‖b.segmentMean ν u f t‖ ≤ B := by
  exact (norm_integral_le_of_norm_le_const (μ := (b.segment u t).probability ν)
    (ae_of_all _ hf)).trans (by rw [probReal_univ, mul_one])

include w

theorem Represents.segmentMean_continuous (h : b.Represents u φ) (hf : Continuous f) :
    ContinuousOn (b.segmentMean ν u f) (Icc 0 1) := by
  have c := a.time_continuousOn (φ := b.segmentDensity u) (I := Icc 0 1)
    (fun i => (b.segmentDensity_chart u i).continuousOn)
  have z : ContinuousOn (Function.uncurry fun r x => b.segmentDensity u r x * f x)
      (Icc 0 1 ×ˢ univ) := c.mul (hf.comp continuous_snd).continuousOn
  refine (continuousOn_integral_of_compact_support (μ := b.probability ν) isCompact_univ z
    (fun _ _ _ hx => absurd (mem_univ _) hx)).congr fun r hr => ?_
  rw [segmentMean, (h.segment hr).probability_ratio w ν]
  exact integral_exp_density (b.continuous_ratio _) f

theorem Represents.varying_deriv (h : b.Represents u φ) (hf : a.Twice f) (hg : a.Twice g)
    (ht : t ∈ Ioo 0 1) :
    HasDerivAt (fun r => b.segmentMean ν u ((1 - r) • f + r • g) r)
      (b.segmentMean ν u (g - f) t - (b.segment u t).pairing ν φ ((1 - t) • f + t • g)) t := by
  have cf := a.continuous_test hf
  have cg := a.continuous_test hg
  have df := h.segmentMean_deriv w ν cf ht
  have dg := h.segmentMean_deriv w ν cg ht
  have dt := hasDerivAt_id' t
  have de := (((dt.const_sub 1).mul df).add (dt.mul dg))
  have p := (b.segment u t).pairing_linear ν h.twice hf hg (1 - t) t
  change (b.segment u t).pairing ν φ ((1 - t) • f + t • g) = _ at p
  have m : b.segmentMean ν u (g - f) t = b.segmentMean ν u g t - b.segmentMean ν u f t := by
    simpa only [one_smul, neg_smul, one_mul, neg_one_mul, ← sub_eq_add_neg] using
      b.segmentMean_linear ν u cg cf 1 (-1) t
  simp_rw [b.segmentMean_linear ν u cf cg]
  rw [m, p]
  convert de using 1
  rw [(b.segment u t).pairing_comm w ν hf h.twice, (b.segment u t).pairing_comm w ν hg h.twice]
  ring

/-- The factor s in the radial speed cancels the loss in converting
the reference trace to a Laplacian. Only a C⁰ bound on the test enters. -/
theorem Represents.pairing_bound (h : b.Represents u φ) (hs : s ∈ Icc 0 1)
    {B : ℝ} (hb : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B) :
    ‖(b.segment u s).pairing ν (s • f) φ‖ ≤ B * (2 * Fintype.card ι) := by
  let z := b.segment u s
  let n : ℝ := Fintype.card ι
  have i : Integrable (z.laplacian φ) (z.probability ν) :=
    (z.continuous_laplacian h.twice).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have j : Integrable (fun x => 2 * n - s * z.laplacian φ x) (z.probability ν) :=
    (integrable_const _).sub (i.const_mul _)
  rw [pairing, norm_neg]
  refine (norm_integral_le_of_norm_le (j.const_mul B) (ae_of_all _ fun x => ?_)).trans ?_
  · have tr : 0 ≤ Wedge.trace (b.frame z x).w :=
      Finset.sum_nonneg fun k _ => (b.frame z x).w_nonneg k
    rw [h.trace_segment hs] at tr
    have hn : 0 ≤ n := Nat.cast_nonneg _
    have hp : |s * z.laplacian φ x| ≤ 2 * n - s * z.laplacian φ x := by
      apply abs_le.mpr
      constructor <;> linarith only [show 0 ≤ n - s * z.laplacian φ x from tr, hn]
    rw [Pi.smul_apply, smul_eq_mul, mul_comm s, mul_assoc, norm_mul, Real.norm_eq_abs (s * _)]
    exact mul_le_mul (hf x) hp (abs_nonneg _) hb
  · rw [integral_const_mul, integral_sub (integrable_const _) (i.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul, z.mean_lap w ν h.twice, mul_zero, sub_zero]

end Kahler.ComplexCover.Potential
