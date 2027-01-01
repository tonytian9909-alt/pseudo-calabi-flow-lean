module

public import Kahler.Energy.CoverAubinCocycle
public import Kahler.Energy.CoverAubinFirstVariationBounds
public import Kahler.WeightedAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # First variation in the uniform norm, including one-sided times

Only the global potentials need to be differentiable in C(M). Continuity
of the metrics or of their densities in time is not assumed. To see why
this suffices, test the moving volume against fixed differences of
potentials. Green symmetry and the trace identity give a bound in terms
of the uniform change in the potential alone.
-/
@[expose] public section
noncomputable section
namespace Kahler.Aubin
open Set MeasureTheory Filter
open scoped Topology

/-- A bound on the change of the average of every fixed potential
increment suffices. The probability assumption controls variable tests. -/
theorem first_of_volume {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [BorelSpace M] [CompactSpace M] {I : Set ℝ} {t : ℝ} {p : ℝ → C(M,ℝ)}
    {y : C(M,ℝ)} {E : ℝ → ℝ} {C : ℝ} (μ : ℝ → Measure M) [∀ r, IsProbabilityMeasure (μ r)]
    (d : HasDerivWithinAt p y I t)
    (fixed : ∀ j ∈ I, ∀ r ∈ I,
      ‖(∫ x, (p j - p t) x ∂μ r) - (∫ x, (p j - p t) x ∂μ t)‖ ≤ ‖p r - p t‖ * C)
    (bounds : ∀ r ∈ I,
      (∫ x, (p r - p t) x ∂μ r) ≤ E r - E t ∧ E r - E t ≤ ∫ x, (p r - p t) x ∂μ t) :
    HasDerivWithinAt E (∫ x, y x ∂μ t) I t := by
  let L (r) := WeightedAverage.integral (μ r)
  have contract (r) (g : C(M,ℝ)) : ‖L r g‖ ≤ ‖g‖ := by
    rw [show L r g = _ from WeightedAverage.integral_apply _ g]
    exact (norm_integral_le_of_norm_le_const (μ := μ r)
      (ae_of_all _ g.norm_coe_le_norm)).trans (by rw [probReal_univ, mul_one])
  have test (j) (hj : j ∈ I) : ContinuousWithinAt (fun r => L r (p j - p t)) I t := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have ct : Tendsto (fun r => dist (p r) (p t) * C) (𝓝[I] t) (𝓝 0) := by
      simpa only [dist_self, zero_mul] using
        (d.continuousWithinAt.tendsto.dist (tendsto_const_nhds (x := p t))).mul_const C
    filter_upwards [Metric.tendsto_nhds.mp ct ε he, self_mem_nhdsWithin] with r e hr
    simp only [L, WeightedAverage.integral_apply, dist_eq_norm, sub_zero] at e ⊢
    exact (fixed j hj r hr).trans_lt ((le_abs_self _).trans_lt e)
  rw [← WeightedAverage.integral_apply]
  apply first_of_bounds d contract test
  simpa only [L, WeightedAverage.integral_apply] using bounds

end Kahler.Aubin

namespace Kahler.ComplexCover.Potential
open Set MeasureTheory Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u v : a.Potential} {φ ψ : M → ℝ}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include w

/-- An absolute bound for a test given by a global difference of potentials.
Its constant does not depend on the second derivatives of the test. -/
theorem Represents.mean_change (h : b.Represents u φ) (k : b.Represents v ψ)
    {B : ℝ} (hb : 0 ≤ B) (sup : ∀ x, ‖φ x‖ ≤ B) :
    ‖(∫ x, ψ x ∂u.probability ν) - (∫ x, ψ x ∂b.probability ν)‖ ≤
      B * (4 * Fintype.card ι) := by
  have cp := a.continuous_test k.twice
  obtain ⟨s, hs, eq⟩ := exists_hasDerivAt_eq_slope (b.segmentMean ν u ψ)
    (fun s => -(b.segment u s).pairing ν ψ φ) zero_lt_one
    (h.segmentMean_continuous w ν cp) (fun _ ht => h.segmentMean_deriv w ν cp ht)
  simp only [sub_zero, div_one, segmentMean, segment_one, segment_zero] at eq
  rw [← eq, norm_neg, (b.segment u s).pairing_comm w ν k.twice h.twice]
  let z := b.segment u s
  let f := s • φ
  have p : b.Represents z f := h.segment (Ioo_subset_Icc_self hs)
  have q : v.Represents z (f - ψ) := k.diff p
  have bound {c : a.Potential} {g : M → ℝ} (r : c.Represents z g) :
      ‖z.pairing ν φ g‖ ≤ B * (2 * Fintype.card ι) := by
    simpa only [segment_one, one_smul] using
      r.pairing_bound w ν (right_mem_Icc.mpr zero_le_one) hb sup
  have e : z.pairing ν φ ψ = z.pairing ν φ f - z.pairing ν φ (f - ψ) := by
    have d := z.pairing_linear ν h.twice p.twice q.twice 1 (-1)
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, Pi.sub_apply, sub_sub_cancel] at d
    exact d
  rw [e]
  exact (norm_sub_le _ _).trans (by linarith only [bound p, bound q])

/-- Two supporting inequalities on any two points in a fixed class. -/
theorem Represents.aubinMabuchi_bounds (h : b.Represents u φ) (k : b.Represents v ψ) :
    (∫ x, (ψ - φ) x ∂v.probability ν) ≤ b.aubinMabuchi ν v ψ - b.aubinMabuchi ν u φ ∧
    b.aubinMabuchi ν v ψ - b.aubinMabuchi ν u φ ≤ ∫ x, (ψ - φ) x ∂u.probability ν := by
  rw [h.aubinMabuchi_cocycle w ν k]
  exact (h.diff k).energy_bounds w ν

/-- In particular I may be half-open. Only the chart identifications
at points of I are needed. -/
theorem aubinMabuchi_derivWithinAt {I : Set ℝ} {t : ℝ} {p : ℝ → C(M,ℝ)}
    {z : ℝ → a.Potential} {y : C(M,ℝ)} (rep : ∀ r ∈ I, b.Represents (z r) (p r))
    (ht : t ∈ I) (d : HasDerivWithinAt p y I t) :
    HasDerivWithinAt (fun r => b.aubinMabuchi ν (z r) (p r))
      (∫ x, y x ∂(z t).probability ν) I t := by
  refine Aubin.first_of_volume (C := 4 * Fintype.card ι)
    (fun r => (z r).probability ν) d ?_ ?_
  · exact fun j hj r hr => ((rep t ht).diff (rep r hr)).mean_change w ν
      ((rep t ht).diff (rep j hj)) (norm_nonneg (p r - p t)) (p r - p t).norm_coe_le_norm
  · exact fun r hr => (rep t ht).aubinMabuchi_bounds w ν (rep r hr)

/-- Composition with the lower-norm realization in continuous functions.
In particular y need not itself be a tangent vector in the stronger norm. -/
theorem aubinMabuchi_first {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {z : E → a.Potential} {ι₀ : E → F} (ev : F →L[ℝ] C(M,ℝ))
    (rep : ∀ e ∈ U, b.Represents (z e) (ev (ι₀ e)))
    {I : Set ℝ} {t : ℝ} {p : ℝ → E} {y : F} (ht : t ∈ I)
    (adm : MapsTo p I U) (d : HasDerivWithinAt (ι₀ ∘ p) y I t) :
    HasDerivWithinAt (fun r => b.aubinMabuchi ν (z (p r)) (ev (ι₀ (p r))))
      (∫ x, ev y x ∂(z (p t)).probability ν) I t :=
  aubinMabuchi_derivWithinAt w ν (z := z ∘ p) (fun _ hr => rep _ (adm hr)) ht
    (ev.hasFDerivAt.comp_hasDerivWithinAt t d)

end Kahler.ComplexCover.Potential

namespace Kahler
open Set MeasureTheory Filter
open scoped Topology

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] {I : Set ℝ} {t : ℝ}

/-- A jointly continuous scalar speed on a compact space gives a derivative
in the uniform norm. Only a local time interval is used. -/
theorem TimeIntegral.deriv_continuousMap {p : ℝ → C(M,ℝ)} {g : ℝ → M → ℝ}
    (op : IsOpen I) (ht : t ∈ I)
    (cg : ContinuousOn (Function.uncurry g) (I ×ˢ univ))
    (d : ∀ r ∈ I, ∀ x, HasDerivAt (fun s => p s x) (g r x) r) :
    HasDerivAt p ⟨g t, slice cg ht⟩ t := by
  let G : C(I × M,ℝ) := ⟨fun q => g q.1 q.2,
    cg.comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨q.1.property, mem_univ _⟩)⟩
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ, hd, hδ⟩ := Metric.continuousAt_iff.mp
    (G.curry.continuousAt (x := ⟨t, ht⟩)) ε he
  let S := I ∩ Metric.ball t δ
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (show S ∈ 𝓝 t from
    inter_mem (op.mem_nhds ht) (Metric.ball_mem_nhds _ hd))
  filter_upwards [Metric.ball_mem_nhds t hr] with j hj
  apply (ContinuousMap.norm_le _ (mul_nonneg he.le (norm_nonneg _))).mpr
  intro x
  have der (s) (hs : s ∈ Metric.ball t r) :
      HasDerivWithinAt (fun y => p y x - y * g t x)
        (g s x - g t x) (Metric.ball t r) s := by
    simpa only [one_mul] using!
      ((d s (sub hs).1 x).sub ((hasDerivAt_id' s).mul_const (g t x))).hasDerivWithinAt
  have b (s) (hs : s ∈ Metric.ball t r) : ‖g s x - g t x‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist (f := G.curry ⟨s, (sub hs).1⟩)
      (g := G.curry ⟨t, ht⟩) x).trans (hδ (sub hs).2).le
  have e := (convex_ball t r).norm_image_sub_le_of_norm_hasDerivWithin_le der b
    (Metric.mem_ball_self hr) hj
  change ‖p j x - p t x - (j - t) * g t x‖ ≤ _
  rw [show p j x - p t x - (j - t) * g t x =
    p j x - j * g t x - (p t x - t * g t x) by ring]
  exact e

namespace ComplexCover.Potential
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {a : ComplexCover ι κ M}
  {b : a.Potential} [Fintype κ] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {v : ℝ → a.Potential} {φ : ℝ → M → ℝ}
  (rep : ∀ r, b.Represents (v r) (φ r))
include w rep

theorem aubinMabuchi_deriv {g : ℝ → M → ℝ} (op : IsOpen I) (ht : t ∈ I)
    (cg : ContinuousOn (Function.uncurry g) (I ×ˢ univ))
    (d : ∀ r ∈ I, ∀ x, HasDerivAt (fun s => φ s x) (g r x) r) :
    HasDerivAt (fun r => b.aubinMabuchi ν (v r) (φ r))
      (∫ x, g t x ∂(v t).probability ν) t := by
  let p (r : ℝ) : C(M,ℝ) := ⟨φ r, a.continuous_test (rep r).twice⟩
  have dp := TimeIntegral.deriv_continuousMap (p := p) op ht cg d
  exact (aubinMabuchi_derivWithinAt w ν (p := p) (fun r _ => rep r) ht
    dp.hasDerivWithinAt).hasDerivAt (op.mem_nhds ht)

/-- Local joint C¹ of the chart potentials suffices. Spatial regularity
of every individual slice is already part of the cover. -/
theorem aubinMabuchi_deriv_of_joint (ht : t ∈ interior I)
    (joint : ∀ i, ContDiffOn ℝ 1 (fun p : ℝ × (ι → ℂ) => (v p.1).v i p.2)
      (interior I ×ˢ (a.e i).source)) :
    HasDerivAt (fun r => b.aubinMabuchi ν (v r) (φ r))
      (∫ x, TimeIntegral.speed φ t x ∂(v t).probability ν) t := by
  have c (i) : ContDiffOn ℝ 1 (Function.uncurry fun r y => φ r (a.e i y))
      (interior I ×ˢ (a.e i).source) := by
    refine ((joint i).sub (((b.smooth i).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).comp
      contDiffOn_snd (fun _ hz => hz.2))).congr ?_
    exact fun _ hz => (rep _ _ _ hz.2).symm
  obtain ⟨_, cg, d⟩ := a.time_regular (φ := φ) (I := I) c
  exact aubinMabuchi_deriv w ν rep isOpen_interior ht cg
    (fun r hr x => (d r hr x).hasDerivAt)

end ComplexCover.Potential
end Kahler
