module

public import Kahler.AtlasDirectional
public import Kahler.PartialSobolev
public import Kahler.RealChartBasis
import Kahler.AtlasSmooth
public import Kahler.MongeAmpere.W3MeanGauge
public import Kahler.Sobolev.SobolevVolume
public import Kahler.RiemannianAverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # From Chen–He local directional estimates to arbitrary chart moments

The external estimate uses the real background volume for the input
and standard coordinate volume for the output. First obtain a global
bound on each fixed finite shrinking. Then choose a shrinking covering
the requested compact set and convert to the specified Haar unit.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set Morrey MatrixCalculus
open scoped ContDiff Manifold ComplexOrder ENNReal

variable {n : ℕ} {κ X : Type*} [Fintype κ] [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {a : ComplexCover (Fin n) κ X}
  {b u : a.Potential} {φ : X → ℝ} {q : ℝ}

/-- Smooth normalized solutions in Chen–He, §4. The measure for the
normalization, the mass constraint and the W¹ᵠ input is the same. -/
def ChenHeData (b : a.Potential) (q K : ℝ) (φ : X → ℝ) : Prop :=
  letI := a.realAtlas
  ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞ φ ∧ (∫ x, φ x ∂b.riemannianVolume) = 0 ∧
  ∃ F : X → ℝ, ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞ F ∧
    (∀ i y, y ∈ (a.e i).source → (b.metric i y + a.hessian φ i y).PosDef ∧
      (b.metric i y + a.hessian φ i y).det.re = Real.exp (F (a.e i y)) * (b.metric i y).det.re) ∧
    (∫ x, Real.exp (F x) ∂b.riemannianVolume) = b.riemannianVolume.real univ ∧
    sobolev b.riemannianVolume q F (b.differentialNorm F) ≤ K

/-- Chen–He, arXiv:1004.0543, §4, p.14, the local estimate immediately
before (4.2). Only constant real directions of norm at most one are
used. The constant may depend on the chosen direction and inner domain.
Only individual Lᵠ bounds on real partial derivatives are required. -/
def ChenHeLocal (b : a.Potential) (q : ℝ) : Prop :=
  CompactSpace X → ConnectedSpace X → b.Smooth → 0 < n → 2 * (n : ℝ) < q →
  ∀ K : ℝ, 0 < K → ∀ i V, IsOpen V → IsCompact (closure V) → closure V ⊆ (a.e i).source →
    ∀ v : Fin n → ℂ, ‖v‖ ≤ 1 → ∃ L : ℝ, 0 ≤ L ∧ ∀ φ, b.ChenHeData q K φ →
      PartialBounds MeasureTheory.volume V realCoordinateBasis 2 q L
        (fun z => fderiv ℝ (φ ∘ a.e i) z v)

/-- Finite-atlas version of (4.2). The q-th root is taken only once. -/
def ChenHeEstimate (b : a.Potential) (q : ℝ) : Prop :=
  CompactSpace X → ConnectedSpace X → b.Smooth → 0 < n → 2 * (n : ℝ) < q →
  ∀ (r : a.Shrink) (K : ℝ), 0 < K → ∃ L : ℝ, 0 ≤ L ∧ ∀ φ, b.ChenHeData q K φ →
    (r.jetMoment MeasureTheory.volume 3 q φ) ^ q⁻¹ ≤ L

omit [CompactSpace X] in
/-- Recover the zero-order term from the background mean, using
connectedness only in the passage from local to global oscillation. -/
theorem ChenHeLocal.estimate (ref : b.ChenHeLocal q) : b.ChenHeEstimate q := by
  intro compact conn hb hn hq r K hK
  let := a.realAtlas
  have one : 1 ≤ q := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have gap : 0 < exponent (Fin n → ℂ) q := by
    rw [morrey_exponent]
    exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans_le one)).mpr hq)
  have regular : ∀ ψ, b.ChenHeData q K ψ → a.SmoothScalar ψ := by
    rintro ψ ⟨reg,_⟩ i
    exact contMDiffOn_iff_contDiffOn.mp (reg.comp_contMDiffOn (a.contMDiffOn_param_smooth i))
  refine r.jetMoment_of_directional MeasureTheory.volume (k := 2) (by decide)
    one gap (b.ChenHeData q K) regular ?_ ?_
  · rintro ψ ⟨reg,mean,_⟩
    apply Centered.of_mean (μ := b.riemannianProbability) reg.continuous
    rw [b.integral_riemannianProbability, mean, zero_div]
  · intro i V op compactV sub v hv
    obtain ⟨L,nn,cap⟩ := ref compact conn hb hn hq K hK i V op compactV sub v hv
    refine ⟨_,partialSobolevBound_nonneg _ _ _ nn,fun ψ hψ =>
      (cap ψ hψ).coordinateSobolev_le realCoordinateBasis_repr_le one nn ?_⟩
    have dv : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (ψ ∘ a.e i) z v) V :=
      (((regular ψ hψ i).fderiv_of_isOpen (a.e i).open_source (by simp)).clm_apply
        contDiffOn_const).mono (subset_closure.trans sub)
    intro j _
    refine ContinuousOn.aestronglyMeasurable ?_ op.measurableSet
    exact fun y hy => ((dv.contDiffAt (op.mem_nhds hy)).continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt

omit [Fintype κ] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Represents.positive_density (rep : b.Represents u φ)
    (i : κ) (y : Fin n → ℂ) (hy : y ∈ (a.e i).source) :
    (b.metric i y + a.hessian φ i y).PosDef ∧
      (b.metric i y + a.hessian φ i y).det.re =
        Real.exp (b.ratio u (a.e i y)) * (b.metric i y).det.re := by
  rw [hessian, rep.gram hy, add_sub_cancel]
  exact ⟨u.positive i y hy,(b.exp_ratio_mul u hy).symm⟩

variable (w : a.Partition) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

include w ν in
theorem Represents.real_mass [Nonempty X] (rep : b.Represents u φ) :
    (∫ x, Real.exp (b.ratio u x) ∂b.riemannianVolume) = b.riemannianVolume.real univ := by
  have eq := rep.normalized w ν
  rw [b.probability_eq_riemannian ν, b.integral_riemannianProbability,
    div_eq_iff b.riemannianVolume_real_pos.ne', one_mul] at eq
  exact eq

include w in
theorem ChenHeEstimate.localize (ref : b.ChenHeEstimate q) : b.ChenHeW3 ν q := by
  intro conn hb hn hq C i D hd sub
  let := a.realAtlas
  have hq' := lt_trans (by positivity : (0:ℝ) < 2 * n) hq
  obtain ⟨r,inside⟩ := shrink_containing hd sub
  obtain ⟨c,_,_,scale⟩ := b.exists_riemannian_scale ν
  let K := max (c.toReal ^ q⁻¹ * C) 1
  have pos : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨L,hL,cap⟩ := ref inferInstance conn hb hn hq r K pos
  obtain ⟨A,hA,change⟩ := ThirdBound.changeHaar (B := ℝ) MeasureTheory.volume ν (L ^ q) (Real.rpow_nonneg hL _)
  refine ⟨A,hA,fun u φ rep sm mean size => ?_⟩
  have hu := hb.of_represents rep sm
  have reg : a.SmoothScalar (b.ratio u) := fun j =>
    b.smooth_ratio_of u (k := ∞) (by simp) (hb j) (hu j)
  have zero : (∫ x, φ x ∂b.riemannianVolume) = 0 := by
    rw [scale, integral_smul_measure, mean, smul_zero]
  have nn (x : X) : 0 ≤ b.differentialNorm (b.ratio u) x := by
    rw [b.differentialNorm_eq (b.smooth_ratio u)]
    exact mul_nonneg (Real.sqrt_nonneg _) (b.length_nonneg _ _)
  have bound : sobolev b.riemannianVolume q (b.ratio u)
      (b.differentialNorm (b.ratio u)) ≤ K := by
    rw [scale, sobolev_smul_measure _ _ _ _ nn]
    exact (mul_le_mul_of_nonneg_left size (Real.rpow_nonneg ENNReal.toReal_nonneg _)).trans
      (le_max_left _ _)
  have total := cap φ ⟨contMDiff_of_charts sm,zero,b.ratio u,contMDiff_of_charts reg,
    rep.positive_density,rep.real_mass w ν,bound⟩
  have large := r.thirdBound MeasureTheory.volume hq' hL total i
  obtain ⟨compact,src⟩ := r.compact_source i
  exact change D q _ (large.mono compact (a.e i).open_source src
    ((sm i).of_le (by simp)) hq' (inside.trans subset_closure))

end Kahler.ComplexCover.Potential
