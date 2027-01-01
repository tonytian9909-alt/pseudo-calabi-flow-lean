module

public import PCF.Equation.Poisson.CanonicalLog
public import Kahler.Energy.CoverAubinDensity
import Kahler.SmoothJet

/-! # The unprojected Ricci source in potential coordinates

The metric varies in the little Hölder norm on each compact chart piece.
Only its inverse depends on the parameter in the trace pairing. The
fixed Ricci form needs one spatial derivative, supplied by the background
log volume. No elliptic solver or choice of pressure gauge is involved.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler Set MatrixCalculus ComplexHessian
open scoped ContDiff ComplexOrder Matrix.Norms.Operator

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private def pair {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (tr : A →L[ℝ] ℝ) (mul : A →L[ℝ] A →L[ℝ] A) : A →L[ℝ] A →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ A A ℝ tr).comp mul

/-- Trace of a fixed local tensor against the variable metric. -/
theorem traceField {i : κ} {D : Set (Fin n → ℂ)} [CompactSpace ↥D]
    (src : D ⊆ (a.e i).source) {R : (Fin n → ℂ) → Mat}
    (reg : ContDiffOn ℝ 1 R (a.e i).source) :
    ∃ T : E → Little.Space c.lower.β ↥D ℝ, ContDiffOn ℝ ∞ T c.domain ∧
      ∀ u ∈ c.domain, ∀ z : D, Little.ev z (T u) =
        relativeReal (c.family.b.metric i z + a.hessian (fun x => c.ev x (ι u)) i z) (R z) := by
  obtain ⟨G,cg,e⟩ := c.coordinates.metricField src c.family.b
  let S := {M : Mat | M.det ≠ 0}
  have op : IsOpen S := isOpen_ne_fun continuous_id.matrix_det continuous_const
  have inv : ContDiffOn ℝ ∞ (fun M : Mat => M⁻¹) S :=
    fun _ h => (MatrixCalculus.contDiff_inv (g := id) contDiffAt_id
      (isUnit_iff_ne_zero.mpr h)).contDiffWithinAt
  have ok (u) (hu : u ∈ c.domain) (z : D) : Little.ev z (G u) ∈ S := by
    rw [e]
    exact (hu i _ (src z.property)).det_pos.ne'
  let B := Little.Jet.field c.lower.pos c.lower.lt
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace ↥D)) (a.e i).open_source src reg
  let tr := Complex.reCLM.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
  let L := pair tr (ContinuousLinearMap.mul ℝ Mat)
  let C := (Little.bilinear L).flip B
  refine ⟨fun u => C (Little.subst (fun M : Mat => M⁻¹) (G u)), ?_, fun u hu z => ?_⟩
  · intro u hu
    exact (C.contDiff.contDiffAt.comp u
      ((Little.smoothAt_subst op inv _ (ok u hu)).comp u cg.contDiffAt)).contDiffWithinAt
  · change L (Little.ev z (Little.subst (fun M : Mat => M⁻¹) (G u))) (R z) = _
    rw [Little.subst_apply op inv (ok u hu),e]
    rfl

omit [CompactSpace X] in
private theorem ricci_reg (i : κ) :
    ContDiffOn ℝ 1 (c.family.b.chartRicci i) (a.e i).source := by
  intro z hz
  have d := ((PotentialChart.smooth_complexify (c.background i)).contDiffAt
    ((a.e i).open_source.mem_nhds hz)).congr_of_eventuallyEq (c.family.b.logVolume_germ hz).symm
  exact (contDiff_gram ComplexCoordinates.X ComplexCoordinates.Y d
    (m := 1) (by norm_num)).neg.contDiffWithinAt

/-- Fixed-background Ricci form contracted with the Hessian metric of a
strong coordinate, including potentials of only little Hölder regularity. -/
def ricciSource (u : E) (x : X) : ℝ :=
  relativeReal (c.family.b.metric (a.index x) (a.point x) +
    a.hessian (fun y => c.ev y (ι u)) (a.index x) (a.point x))
    (c.family.b.chartRicci (a.index x) (a.point x))

omit [CompactSpace X] in
theorem ricciSource_chart (u : E) {i : κ} {y : Fin n → ℂ} (hy : y ∈ (a.e i).source) :
    c.ricciSource u (a.e i y) = relativeReal
      (c.family.b.metric i y + a.hessian (fun x => c.ev x (ι u)) i y) (c.family.b.chartRicci i y) :=
  congrArg Complex.re (relative_trace_change (a.tr_unit hy (a.mem _))
    (c.family.b.metric_add_hessian_transition (c.coordinates.regular u) hy (a.mem _))
    (c.family.b.chartRicci_transition hy (a.mem _))).symm

theorem ricciFamily :
    ∃ T : E → F, ContDiffOn ℝ ∞ T c.domain ∧
      ∀ u ∈ c.domain, ∀ x, c.ev x (T u) = c.ricciSource u x := by
  apply c.coordinates.pieces.smoothFamily c.lower c.distance.chartBiLip
  intro i D _ src
  obtain ⟨T,ht,eval⟩ := c.traceField src (c.ricci_reg i)
  exact ⟨T,ht,fun u hu z => (eval u hu z).trans (c.ricciSource_chart u (src z.property)).symm⟩

def canonicalRicci : E → F := c.ricciFamily.choose

theorem smooth_canonicalRicci : ContDiffOn ℝ ∞ c.canonicalRicci c.domain :=
  c.ricciFamily.choose_spec.1

theorem canonicalRicci_apply {u : E} (hu : u ∈ c.domain) (x : X) :
    c.ev x (c.canonicalRicci u) = c.ricciSource u x :=
  c.ricciFamily.choose_spec.2 u hu x

theorem canonicalRicci_represents {u : E} (hu : u ∈ c.domain) {g : a.Potential}
    (rep : c.family.b.Represents g (fun x => c.ev x (ι u))) (x : X) :
    c.ev x (c.canonicalRicci u) = (c.family.b.frame g x).traceRicci := by
  rw [c.canonicalRicci_apply hu, ricciSource, ComplexCover.hessian, rep.gram (a.point_mem x),
    add_sub_cancel]
  have e := c.family.b.traceRicci_chart g (a.point_mem x)
  rw [a.point_eq] at e
  exact e.symm

theorem canonicalRicci_coord (h : H) (x : X) :
    c.ev x (c.canonicalRicci (c.coord h)) = (c.family.frame h x).traceRicci := by
  apply c.canonicalRicci_represents (c.mem_domain h) (g := c.family.u h) _ x
  rw [funext (c.potential h)]
  exact c.family.represents h

theorem exists_canonicalRicci :
    ∃ T : E → F, ContDiffOn ℝ ∞ T c.domain ∧
      ∀ h x, c.ev x (T (c.coord h)) = (c.family.frame h x).traceRicci :=
  ⟨c.canonicalRicci,c.smooth_canonicalRicci,c.canonicalRicci_coord⟩

end PCF.Flow.CoverChart
