module

public import Kahler.PathDistance.D1PathBound
public import Kahler.PathDistance.LocalD1Metric
import Kahler.CoverSegment

/-! # Darvas's unit-volume hypothesis on the original form

Normalize by the full top exterior mass of the input tensor. The
normalized tensor restricts to the normalized metric on the *same*
primitive atlas, so each smooth competitor and its constant survive
the change of cover.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Form
open MeasureTheory Set ComplexHessian ComplexCoordinates
open PotentialChart (complexify smooth_complexify)
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι]

section
variable [TopologicalSpace M] {a : ComplexCover ι κ M} {G : a.Form}

def rescale (G : a.Form) (c : ℝ) : a.Form where
  coeff i y := c • G.coeff i y
  cont i := (G.cont i).const_smul c
  herm i y hy := (G.herm i y hy).smul (show IsSelfAdjoint c from star_trivial c)
  change hi hj := by
    rw [G.change hi hj, Matrix.mul_smul, Matrix.smul_mul]

theorem LocallyKahler.rescale (h : G.LocallyKahler) {c : ℝ} (hc : 0 < c) :
    (G.rescale c).LocallyKahler where
  positive i y hy := (h.positive i y hy).smul hc
  primitive i y hy := by
    obtain ⟨U,f,op,mem,sub,reg,eq⟩ := h.primitive i y hy
    refine ⟨U,fun z => c * f z,op,mem,sub,contDiffOn_const.mul reg,?_⟩
    intro z hz
    have d : ContDiffAt ℝ 2 (complexify f) z :=
      ((smooth_complexify reg).contDiffAt (op.mem_nhds hz)).of_le (by simp)
    change gram X Y (complexify fun w => c * f w) z = c • G.coeff i z
    rw [← eq hz]
    simpa only [zero_mul,add_zero,zero_smul] using gram_real_linear X Y c 0 d d

variable [MeasurableSpace M]

/-- The top exterior mass, in the original units of the form. -/
def topMass (G : a.Form) : ℝ := (a.wedgeMeasure G.coeff univ).real univ

def unitScale (G : a.Form) : ℝ := volumeScale (Fintype.card ι) G.topMass

/-- The homothety giving unit top power for a Kähler form on a nonempty
compact manifold of positive complex dimension. -/
def unitWedge (G : a.Form) : a.Form := G.rescale G.unitScale

variable [Fintype κ] [CompactSpace M]

theorem LocallyKahler.Restricts.darvasPathBound {h : G.LocallyKahler}
    {S : a.Form} {T : h.atlas.Form} (r : h.Restricts S T) (hs : S.IsKahler)
    (ref : S.DarvasPathBound) : T.DarvasPathBound := by
  intro compact conn t2 borel _ _ hn ht mass
  let := a.realAtlas
  have unit : a.wedgeMeasure S.coeff univ univ = 1 := by
    rw [← r.wedgeMeasure_eq (fun j y hy => (ht.positive j y hy).posSemidef), mass]
  obtain ⟨C,gt,bound⟩ := ref compact conn t2 borel inferInstance a.complexAtlas_smooth hn hs unit
  refine ⟨C,gt,?_⟩
  intro φ path
  rw [r.tangentL1_eq ht.locallyKahler (path.smoothPotential 0),
    r.tangentL1_eq ht.locallyKahler (path.smoothPotential 1),r.lengthL1_eq ht.locallyKahler path]
  exact bound φ (r.smoothPath_iff.mp path)

end

namespace LocallyKahler
variable [Fintype κ] [MetricSpace M] [CompactSpace M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M} {G : a.Form}
  (h : G.LocallyKahler)

theorem topMass_eq : G.topMass = h.potential.topMass := by
  have e := h.perturbedVolume_eq h.smoothPotential_zero
  rw [perturbedVolume_zero,perturbedVolume_zero] at e
  rw [topMass,Potential.topMass,← h.potential.wedgeMeasure_eq_topPower,← e]
  rfl

theorem unitScale_eq : G.unitScale = h.potential.unitScale :=
  congrArg (volumeScale (Fintype.card ι)) h.topMass_eq

include h in
theorem unitWedge : G.unitWedge.LocallyKahler := by
  apply h.rescale
  rw [h.unitScale_eq]
  exact h.potential.unitScale_pos

theorem restricts_unitWedge : h.Restricts G.unitWedge (Form.metric h.potential.unitWedge) := by
  intro j y hy
  change (h.potential.rescale h.potential.unitScale_pos).metric j y =
    G.unitScale • G.coeff (h.old j) y
  rw [h.potential.rescale_metric _ j y hy,Complex.coe_smul,h.metric hy,h.unitScale_eq]

include h in
theorem unitWedge_mass (hn : 0 < Fintype.card ι) :
    a.wedgeMeasure G.unitWedge.coeff univ univ = 1 := by
  rw [← h.restricts_unitWedge.wedgeMeasure_eq
    (fun j y hy => (h.potential.unitWedge.positive j y hy).posSemidef)]
  exact h.potential.unitWedge_mass hn

/-- The reference uses the original tensor only. The constant is chosen
once, before any competitor on the primitive atlas is specified. -/
theorem darvasPathBound (ref : G.unitWedge.DarvasPathBound) :
    (Form.metric h.potential.unitWedge).DarvasPathBound :=
  h.restricts_unitWedge.darvasPathBound h.unitWedge.isKahler ref

end LocallyKahler
end Kahler.ComplexCover.Form
