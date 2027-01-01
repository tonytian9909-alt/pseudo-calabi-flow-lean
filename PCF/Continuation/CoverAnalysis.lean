module

public import PCF.Continuation.PotentialEstimate
public import PCF.Equation.Charts.CoverSpaces
public import PCF.Equation.LogarithmicVolume
public import PCF.Flow.Compact
public import PCF.CkAlphaEstimate.Regularity

/-! # The normalized Cauchy theory and the Cheng–Tian criterion

The target exponent α in the elliptic estimate is fixed before the
solution. The same chart jets at exponent β give the restart space.
Neither LCMA decay nor higher-order estimates are needed for this part.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set PCF.ParabolicTheory.Higher
open scoped ContDiff Topology ComplexOrder

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}

variable [CompleteSpace E] [CompleteSpace F]

structure Analysis (c : CoverModel H a ν (P.evolution ι log)) where
  geometry : c.SliceGeometry
  heat : ∀ u ∈ P.U, ∀ D, c.IsLaplacian u D → ∀ T : ℝ, 0 < T → ∃ C, Parabolic.Heat ι D T C
  poincare : UniformMovingPoincare (c.family.b.energyFamily a.cutoffs ν)
  sobolev : UniformMovingSobolev n (c.family.b.energyFamily a.cutoffs ν)
  q : ℝ
  α : ℝ
  hq : 2 * (n : ℝ) < q
  gap : c.lower.β < α
  limit : α ≤ 1 - 2 * (n : ℝ) / q
  gain : c.family.b.PotentialEstimate ν q α c.distance.chartBiLip c.coordinates.pieces

namespace Analysis
variable (r : c.Analysis)

theorem ha : 0 < r.α := c.lower.pos.trans r.gap

theorem hl : r.α < 1 := ComplexCover.morrey_lt_one c.dim r.hq r.limit

theorem chenHe :
    Kahler.External.ChenHe n r.q r.α (c.family.background ν) c.potentialNorm :=
  c.toCoverChart.chenHe ν r.geometry.normalized c.smoothGeometry r.gain

/-- No enlargement of the Chen–He bound is needed before lowering
the exponent. The field with the higher norm is the same potential. -/
theorem strong (A : ℝ) : ∃ R : ℝ, ∀ h, c.potentialNorm r.α h ≤ A →
    ∃ v, ‖v‖ ≤ R ∧ c.coordinates.restart r.gap v = c.coord h := by
  refine ⟨A,fun h bound => ?_⟩
  rw [CoverChart.potentialNorm, ComplexCover.Partition.holderNorm_eq _ _ _ r.ha r.hl] at bound
  exact ⟨_,bound, c.coordinates.restart_eq c.distance.chartBiLip
    (c.potential_c3 h) r.gap r.hl (c.potential h)⟩

def norms := c.family.norms ν r.hq r.ha r.hl c.potentialNorm

include r in
theorem normalized : c.charts.Normalized ν (haar := haar) := r.geometry.normalized

variable [CompleteSpace Y]

include r in
theorem theory : (P.evolution ι log).Theory :=
  P.theory ι c.smoothLog (fun u hu => r.heat u hu _ (c.isLaplacian hu))

def data : c.SliceData := r.geometry.data r.theory

/-- The compact set for a restart also controls the spatial jets
at positive times. It is chosen before any solution or waiting time. -/
theorem enclosure : r.data.realization.Enclosed r.norms :=
  r.data.realization.enclosed r.norms (c.coordinates.restart r.gap)
      (c.coordinates.compact_restart r.gap) r.strong c.metric
      c.continuous_metric c.pos
      (fun x => a.e x.1 x.2.val) (fun x => (c.family.b.metric x.1 x.2.val).det.re)
      (fun x => (Complex.pos_iff.mp (c.family.b.metric_det_pos x.2.property)).1) c.metric_det

def criterion : CriterionInputs c.model :=
  r.data.realization.criterion r.theory.ready r.norms r.enclosure
    (c.charts.gradientEstimates ν (haar := haar) r.poincare r.sobolev r.hq r.ha r.hl c.potentialNorm)
    r.chenHe c.smooth_local c.translate

include r in
/-- Joint smoothing for an arbitrary global strong solution. No
normalization or time-zero geometric representative is required. -/
theorem strong_smooth {u : ℝ → E} (full : (P.evolution ι log).Solution u (Ici 0)) (i : κ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => c.ev (a.e i z.2) (ι (u z.1)))
      (Ioi 0 ×ˢ (a.e i).source) := by
  intro z hz
  let T := z.1 + 1
  have sub : Ico (0 : ℝ) T ⊆ Ici 0 := fun _ ht => ht.1
  have reg := r.geometry.translations.interior r.theory (full.restrict sub) i
  have h : z ∈ Ioo 0 T ×ˢ (a.e i).source :=
    ⟨⟨hz.1, lt_add_one _⟩, hz.2⟩
  apply ContDiffAt.contDiffWithinAt
  have op : IsOpen (Ioo (0:ℝ) T ×ˢ (a.e i).source) := isOpen_Ioo.prod (a.e i).open_source
  exact reg.contDiffAt (op.mem_nhds h)

include r in
/-- On the full positive time interval the scalar potential has all
mixed derivatives, even though the definition only tests order four. -/
theorem global_smooth {φ : ℝ → H} (sol : c.model.Solution φ (Ici 0)) (i : κ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => c.family.φ (φ z.1) (a.e i z.2))
      (Ioi 0 ×ˢ (a.e i).source) := by
  have full := r.data.realization.lift_on (uniqueDiffOn_Ici 0) sol
  exact (r.strong_smooth full i).congr fun _ _ => (c.potential _ _).symm

/-- The same exponents, pressure, cover, Poincaré and Sobolev inequalities
are used in both the continuation and smoothing arguments. -/
theorem higher {q : Observables H X}
    (atlas : ChartNorms c.family r.norms q.size q.ellipticity)
    (ell : Elliptic n r.α) (par : Parabolic n r.α) :
    ContinuationEstimates.Higher c.model.criterionEquation r.criterion.norms q.size q.ellipticity :=
  c.charts.higher (Classical.arbitrary X) ν (haar := haar) r.poincare r.sobolev atlas ell par

end Analysis
end PCF.Flow.CoverModel
