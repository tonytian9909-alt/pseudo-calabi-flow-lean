module

public import PCF.Equation.Poisson.CanonicalProjection
public import PCF.CkAlphaEstimate.CoverTransport
public import Kahler.RankOneInverse

/-! # Conjugating the canonical pressure equation

Two unprojected fields suffice. Differentiating the logarithmic density
in the potential variable recovers the conjugated Laplacian. Its range
determines the moving mean, hence also the energy gauge. No differentiability
of the pullback operators in operator norm is needed.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow
open Kahler MeasureTheory Function Set Filter
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

/-- The normalized functional annihilating a codimension-one image varies
smoothly. Adding a fixed rank-one map gives a genuine inverse. -/
theorem smooth_normalized_mean {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {D : Set Z} {L : Z → E →L[ℝ] F} {m : Z → F →L[ℝ] ℝ}
    {p : E →L[ℝ] ℝ} {e : E} {a : F} (hp : p e = 1)
    (smooth : ContDiffOn ℝ ∞ L D)
    (unit : ∀ z ∈ D, m z a = 1)
    (zero : ∀ z ∈ D, L z e = 0)
    (ker : ∀ z ∈ D, ∀ v, L z v = 0 → ∃ t : ℝ, v = t • e)
    (null : ∀ z ∈ D, ∀ v, m z (L z v) = 0)
    (onto : ∀ z ∈ D, ∀ f, m z f = 0 → ∃ v, L z v = f) :
    ContDiffOn ℝ ∞ m D := by
  let A := fun z => L z + (ContinuousLinearMap.toSpanSingleton ℝ a).comp p
  have eq (z) (v) : A z v = L z v + p v • a := rfl
  have read (z) (hz : z ∈ D) (v) : m z (A z v) = p v := by
    rw [eq, map_add, null z hz, map_smul, unit z hz, smul_eq_mul, mul_one, zero_add]
  have inv (z) (hz : z ∈ D) : (A z).IsInvertible :=
    isInvertible_of_rankOne hp (unit z hz) (zero z hz) (ker z hz) (null z hz) (onto z hz)
  have sA : ContDiffOn ℝ ∞ A D := smooth.add contDiffOn_const
  have si : ContDiffOn ℝ ∞ (fun z => (A z).inverse) D := fun z hz =>
    (inv z hz).contDiffAt_map_inverse.comp_contDiffWithinAt z (sA z hz)
  apply ((contDiffOn_const (c := p)).clm_comp si).congr
  intro z hz
  ext f
  have h : A z ((A z).inverse f) = f := ((inv z hz).inverse_apply_eq.mp rfl).symm
  exact (congrArg (m z) h.symm).trans (read z hz _)

namespace CoverChart
open CoverModel.Stable

variable {H X κ : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ] {n : ℕ}
  {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F}
  (d : CoverChart H a ι) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (x₀ : X) (sol : d.Solvable ν)
  (c : CoverModel H a ν ((d.poisson ν x₀ sol).evolution ι d.canonicalLog))
  {i : κ} {y : Fin n → ℂ} (t : ChartTranslation (a.e i) y)

local notation "W" => Fin n → ℂ
local notation "A" => act c t
local notation "T" => target c t
def transportDomain : Set (W × E) := {z | (A z.1).symm z.2 ∈ d.domain}

local notation "Ω" => transportDomain d ν x₀ sol c t

/-- Smoothness prior to projection. -/
structure TransportFields : Prop where
  density : ContDiffOn ℝ ∞ (fun z : W × E => T z.1 (d.canonicalLog ((A z.1).symm z.2))) Ω
  ricci : ContDiffOn ℝ ∞ (fun z : W × E => T z.1 (d.canonicalRicci ((A z.1).symm z.2))) Ω

def transportedLap (z : W × E) : E →L[ℝ] F :=
  (T z.1).toContinuousLinearMap.comp
    ((d.lap ((A z.1).symm z.2)).comp (A z.1).symm.toContinuousLinearMap)

def transportedMean (z : W × E) : F →L[ℝ] ℝ :=
  ((d.integralAt ν ((A z.1).symm z.2)).comp d.scalar).comp (T z.1).symm.toContinuousLinearMap

omit [CompleteSpace E] [CompleteSpace F] in
theorem gauge_value {u : E} (hu : u ∈ d.domain) (v : E) :
    (d.gauge ν).value (u,v) = d.integralAt ν u (d.scalar (ι v - d.canonicalLog u)) := by
  let := d.completeStrong
  let μ := d.family.b.probability ν
  let f := d.scalar (d.canonicalLog u)
  have hm : WeightedAverage.mass μ f = 1 :=
    (WeightedAverage.functional_one μ f).symm.trans (d.integral_one ν hu)
  change WeightedAverage.moment μ (f,d.scalar (ι v) - f) / WeightedAverage.mass μ f =
    WeightedAverage.functional μ f (d.scalar (ι v - d.canonicalLog u))
  rw [hm, div_one, map_sub, WeightedAverage.functional_apply]
  rfl

variable {d ν x₀ sol c t}

namespace TransportFields
variable (h : d.TransportFields ν x₀ sol c t)

include h

theorem lap : ContDiffOn ℝ ∞ (d.transportedLap ν x₀ sol c t) Ω := by
  have op : IsOpen Ω := d.open_domain.preimage (inverseCont c t)
  have df := ((contDiffOn_infty_iff_fderiv_of_isOpen op).mp h.density).2
  apply (df.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ W E))).congr
  intro z hz
  have h₁ := ((h.density.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h₂ := ((d.smooth_canonicalLog.contDiffAt (d.open_domain.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt
  exact ((T z.1).toContinuousLinearMap.hasFDerivAt.comp z.2
    (h₂.comp z.2 (A z.1).symm.toContinuousLinearMap.hasFDerivAt)).unique
    (h₁.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2))

variable (one : ∀ x, c.ev x (ι d.unit) = 1)
include one

omit h [CompleteSpace F] in
theorem act_one (b : W) : A b d.unit = d.unit :=
  CoverModel.Stable.unit c t one b

omit h in
theorem target_one (b : W) : T b (ι d.unit) = ι d.unit :=
  (compat c t b d.unit).symm.trans (congrArg ι (act_one one b))

theorem mean : ContDiffOn ℝ ∞ (d.transportedMean ν x₀ sol c t) Ω := by
  apply smooth_normalized_mean (p := (d.ev x₀).comp ι) (e := d.unit) (a := ι d.unit)
    (d.ev_unit x₀) h.lap
  · intro z hz
    change d.integralAt ν _ (d.scalar ((T z.1).symm (ι d.unit))) = 1
    rw [(T z.1).symm_apply_eq.mpr (target_one one z.1).symm, d.scalar_unit]
    exact d.integral_one ν hz
  · intro z hz
    change T z.1 (d.lap _ ((A z.1).symm d.unit)) = 0
    rw [(A z.1).symm_apply_eq.mpr (act_one one z.1).symm, d.lap_unit hz, map_zero]
  · intro z hz v hv
    change T z.1 (d.lap _ ((A z.1).symm v)) = 0 at hv
    have he := (T z.1).injective (hv.trans (map_zero (T z.1)).symm)
    obtain ⟨r,hr⟩ := d.lap_kernel ν hz ((A z.1).symm v) 0 (he.trans (zero_smul _ _).symm)
    exact ⟨r, ((A z.1).symm_apply_eq.mp hr).trans (by rw [map_smul, act_one one z.1])⟩
  · intro z hz v
    change d.integralAt ν _ (d.scalar ((T z.1).symm (T z.1 (d.lap _ ((A z.1).symm v))))) = 0
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact d.integral_lap ν hz _
  · intro z hz f hf
    obtain ⟨v,hv⟩ := sol _ hz ((T z.1).symm f) hf
    refine ⟨A z.1 v, ?_⟩
    change T z.1 (d.lap _ ((A z.1).symm (A z.1 v))) = f
    rw [ContinuousLinearEquiv.symm_apply_apply, hv, ContinuousLinearEquiv.apply_symm_apply]

theorem gauge (z : W × E) (hz : z ∈ Ω) (v : E) :
    ContDiffAt ℝ ∞ (fun q : (W × E) × E =>
      (d.gauge ν).value ((A q.1.1).symm q.1.2,(A q.1.1).symm q.2)) (z,v) := by
  have op : IsOpen Ω := d.open_domain.preimage (inverseCont c t)
  have hm := ((h.mean one).contDiffAt (op.mem_nhds hz)).comp (z,v) contDiffAt_fst
  have hd := (h.density.contDiffAt (op.mem_nhds hz)).comp (z,v) contDiffAt_fst
  apply (hm.clm_apply ((ι.contDiff.contDiffAt.comp (z,v) contDiffAt_snd).sub hd)).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (op.eventually_mem hz)] with q hq
  rw [d.gauge_value ν hq]
  change _ = d.integralAt ν _ (d.scalar ((T q.1.1).symm (ι q.2 - T q.1.1 (d.canonicalLog _))))
  have eq : (T q.1.1).symm (ι q.2) = ι ((A q.1.1).symm q.2) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, ← compat c t, ContinuousLinearEquiv.apply_symm_apply]
  rw [map_sub (T q.1.1).symm, ContinuousLinearEquiv.symm_apply_apply, eq]

/-- Constants are preserved by the pullback. The induced action descends
to the quotient even when the anchor point moves. -/
def coefficients : Coefficients c t where
  project b := ConstantSplitting.induced (d.ev_unit x₀) (T b) (target_one one b)
  lap z hz := by
    have op : IsOpen Ω := d.open_domain.preimage (inverseCont c t)
    have reg := ((contDiffOn_const (c := d.proj x₀)).clm_comp h.lap).contDiffAt (op.mem_nhds hz)
    apply reg.congr_of_eventuallyEq
    filter_upwards with q
    apply ContinuousLinearMap.ext
    intro v
    exact ConstantSplitting.induced_projection (d.ev_unit x₀) (T q.1) (target_one one q.1)
      (d.lap ((A q.1).symm q.2) ((A q.1).symm v))
  rhs z hz := by
    have op : IsOpen Ω := d.open_domain.preimage (inverseCont c t)
    have reg := (d.proj x₀).contDiff.contDiffAt.comp z (h.ricci.contDiffAt (op.mem_nhds hz))
    apply reg.congr_of_eventuallyEq
    filter_upwards with q
    exact ConstantSplitting.induced_projection (d.ev_unit x₀) (T q.1) (target_one one q.1)
      (d.canonicalRicci ((A q.1).symm q.2))
  gauge := h.gauge one
  density := h.density

end TransportFields

variable (d ν x₀ sol c)

theorem chartCoefficients (one : ∀ x, c.ev x (ι d.unit) = 1)
    (fields : ∀ i y (hy : y ∈ (a.e i).source),
      d.TransportFields ν x₀ sol c (chartTranslation (a.e i) y hy)) : c.ChartCoefficients :=
  fun i y hy => ⟨(fields i y hy).coefficients one⟩

end CoverChart
end PCF.Flow
