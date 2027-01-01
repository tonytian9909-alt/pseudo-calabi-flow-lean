module

public import PCF.LCMA.HeatEquation
import Kahler.CompactIntegral
import Kahler.CoverAubinGreen
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dual estimate for the half-time heat remainder

For the high-frequency estimate in Lemma 4.1 we use z − Q₁/₂ z.
The first variation of ∫ (v − s Qₜ z)² is controlled by the Dirichlet
form of v, by completing a square in the same metric. This argument
needs neither a spectral expansion nor regularity of the heat kernel.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler ComplexCover MeasureTheory Set

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {s : ℝ}

namespace HeatEquation

private theorem half_step {μ : Measure X} [IsFiniteMeasure μ] {F G : ℝ → X → ℝ}
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ univ))
    (gc : ContinuousOn (Function.uncurry G) (Ioo 0 1 ×ˢ univ))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, HasDerivAt (fun r => F r x) (G t x) t)
    {E : ℝ} (bound : ∀ t ∈ Ioo (0 : ℝ) 1, (∫ x, G t x ∂μ) ≤ s / 2 * E) :
    (∫ x, F (1/2) x ∂μ) - (∫ x, F 0 x ∂μ) ≤ s / 4 * E := by
  have c : ContinuousOn (fun t => ∫ x, F t x ∂μ) (Icc (0 : ℝ) 1) :=
    continuousOn_integral_of_compact_support (μ := μ) isCompact_univ hc
      (fun _ x _ hx => absurd (mem_univ x) hx)
  have der (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun r => ∫ x, F r x ∂μ) (∫ x, G t x ∂μ) t := by
    have df := TimeIntegral.integral_deriv (ν := μ) (g := G) (t := t) hc
    rw [interior_Icc] at df
    exact df gc hd ht
  have h : (1/2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨t, ht, slope⟩ := exists_hasDerivAt_eq_slope _ (fun t => ∫ x, G t x ∂μ)
    (half_pos zero_lt_one) (c.mono (Icc_subset_Icc_right h))
    (fun t ht => der t (Ioo_subset_Ioo_right h ht))
  have b := bound t (Ioo_subset_Ioo_right h ht)
  rw [slope, sub_zero, div_le_iff₀ (by norm_num)] at b
  linarith only [b]

private theorem endpoints {μ : Measure X} [IsFiniteMeasure μ] {z y v : X → ℝ}
    (cz : Continuous z) (cy : Continuous y) (cv : Continuous v) (hs : 0 < s)
    {E : ℝ} (he : 0 ≤ E)
    (inc : (∫ x, (v x - s*y x)^2 ∂μ) - (∫ x, (v x - s*z x)^2 ∂μ) ≤ s / 4 * E) :
    2 * (∫ x, (z x - y x) * v x ∂μ) ≤ E + s * ∫ x, z x ^ 2 ∂μ := by
  have it {f : X → ℝ} (c : Continuous f) : Integrable f μ :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have left : Integrable (fun x => 2*s * ((z x - y x) * v x)) μ :=
    (it ((cz.sub cy).mul cv)).const_mul (2*s)
  have right : Integrable (fun x => s^2 * z x^2) μ := (it (cz.pow 2)).const_mul (s^2)
  have sq {u : X → ℝ} (cu : Continuous u) : Integrable (fun x => (v x - s*u x)^2) μ :=
    it ((cv.sub (continuous_const.mul cu)).pow 2)
  have low := integral_mono (left.sub right) ((sq cy).sub (sq cz)) (fun x => by
    simp only [Pi.sub_apply]
    linarith only [sq_nonneg (s*y x)])
  simp only [Pi.sub_apply] at low
  rw [integral_sub left right, integral_sub (sq cy) (sq cz),
    integral_const_mul, integral_const_mul] at low
  apply le_of_mul_le_mul_left _ hs
  linarith only [low, inc, mul_nonneg hs.le he]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {a : ComplexCover ι κ X} {k : a.Potential} {Q : ℝ → Markov X}

/-- Complete the Dirichlet square of v − 2s f to bound the derivative
of the squared distance from v to s f along the heat equation. -/
private theorem variation [Nonempty X] (k : a.Potential) (w : a.Partition)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (hs : 0 < s)
    {v f : X → ℝ} (hv : a.Twice v) (hf : a.Twice f) :
    (∫ x, -(2*s^2) * ((1 * v x + -s * f x) * k.laplacian f x) ∂k.probability ν) ≤
      s / 2 * ∫ x, (k.length v x)^2 ∂k.probability ν := by
  have hz := hv.linear hf 1 (-(2*s))
  have p := k.dirichlet_nonneg ν (fun x => 1 * v x + -(2*s) * f x)
  rw [← k.pairing_self w ν hz, k.pairing_linear ν hz hv hf, k.pairing_comm w ν hz hv,
    k.pairing_comm w ν hz hf, k.pairing_linear ν hv hv hf, k.pairing_linear ν hf hv hf,
    k.pairing_self w ν hv, k.pairing_self w ν hf, k.pairing_comm w ν hf hv] at p
  simp_rw [k.length_energy]
  rw [integral_const_mul, neg_mul, ← mul_neg]
  change 2 * s^2 * k.pairing ν (fun x => 1 * v x + -s * f x) f ≤ s / 2 * k.dirichlet ν v
  rw [k.pairing_comm w ν (hv.linear hf 1 (-s)) hf, k.pairing_linear ν hf hv hf,
    k.pairing_self w ν hf, k.pairing_comm w ν hf hv]
  linarith only [mul_nonneg hs.le p]

/-- Dual control of the heat remainder at time 1/2. The test v can be
chosen independently of the heat datum z. Both integrals use the same
normalized volume, and s is the scale of the generator s Δₖ. -/
theorem dual (heat : HeatEquation Q k s) (w : a.Partition)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (hs : 0 < s)
    (z : C(X, ℝ)) (hz : a.Twice z) {v : X → ℝ} (hv : a.Twice v) :
    2 * (∫ x, (z x - (Q (1/2)).op z x) * v x ∂k.probability ν) ≤
      (∫ x, (k.length v x)^2 ∂k.probability ν) + s * ∫ x, z x ^ 2 ∂k.probability ν := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [integral_of_isEmpty]
  let F := fun (t : ℝ) (x : X) => (v x - s * (Q t).op z x)^2
  let G := fun (t : ℝ) (x : X) =>
    -(2*s^2) * ((1 * v x + -s * (Q t).op z x) * k.laplacian ((Q t).op z) x)
  have cv := a.continuous_test hv
  have fc : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ univ) :=
    ((cv.comp continuous_snd).continuousOn.sub (continuousOn_const.mul (heat.cont z hz))).pow 2
  have gc : ContinuousOn (Function.uncurry G) (Ioo 0 1 ×ˢ univ) :=
    continuousOn_const.mul (((continuousOn_const.mul (cv.comp continuous_snd).continuousOn).add
      (continuousOn_const.mul ((heat.cont z hz).mono
        (prod_mono Ioo_subset_Icc_self Subset.rfl)))).mul (heat.laplace z hz))
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (x : X) :
      HasDerivAt (fun r => F r x) (G t x) t := by
    have d := (heat.time z hz t (Ioo_subset_Ioc_self ht) x).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    convert ((d.const_mul s).const_sub (v x)).pow 2 using 1
    unfold G
    ring
  have bound := half_step fc gc hd (fun t ht =>
    variation k w ν hs hv (heat.space z hz t (Ioo_subset_Ioc_self ht)))
  apply endpoints z.continuous ((Q (1/2)).op z).continuous cv hs
    (integral_nonneg (fun x => sq_nonneg _))
  simpa only [F, heat.initial] using bound

end HeatEquation
end PCF.LCMA
