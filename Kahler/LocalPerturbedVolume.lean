module

public import Kahler.LocalSmoothPath
import Kahler.ComplexJacobian

/-! # Top powers on the atlas of local primitives

The selected chart at a point may change under refinement. Comparing the
two chart densities on each mixed overlap preserves the full top power,
including its mass, before any normalization.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory Set ComplexCoordinates ComplexHessian Matrix
open scoped ComplexOrder

variable {ι κ M J : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [MeasurableSpace M] {a : ComplexCover ι κ M}
local notation "W" => (ι → ℂ)

theorem Form.perturbedVolume_zero (G : a.Form) :
    G.perturbedVolume 0 = a.wedgeMeasure G.coeff univ := by
  have e : a.testForm G.coeff 0 = G.coeff := by
    funext i y
    have d (j : ι) : dbar (X j) (Y j) (fun _ : W => (0 : ℂ)) = fun _ => 0 := by
      funext z
      simp [dbar]
    have z : gram X Y (fun _ : W => (0 : ℂ)) y = 0 := by
      ext j k : 1
      simp [gram, ComplexHessian.metric, d, dz]
    change G.coeff i y + gram X Y (fun _ : W => ((0 : ℝ) : ℂ)) y = _
    rw [Complex.ofReal_zero,z,add_zero]
  rw [Form.perturbedVolume,e]

variable [Fintype κ] [BorelSpace M]

theorem wedgeMeasure_piece (a : ComplexCover ι κ M) (θ : κ → W → Matrix ι ι ℂ) (i : κ) :
    (a.wedgeMeasure θ univ).restrict (a.chartPiece i) =
      (chartMeasure volume (a.e i) (fun y => topWedgeDensity (θ i y))).restrict
        (a.chartPiece i) := by
  ext S hs
  have m := hs.inter (a.measurableSet_chartPiece i)
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, wedgeMeasure,
    Measure.sum_apply _ m, tsum_eq_single i]
  · rw [Measure.restrict_apply m, inter_univ, inter_assoc, inter_self]
  · intro j hj
    rw [Measure.restrict_apply m, inter_univ, inter_assoc,
      Set.disjoint_iff_inter_eq_empty.mp (a.chartPiece_disjoint (Ne.symm hj)),
      inter_empty, measure_empty]

/-- A semipositive field and its expressions on a compatible cover give
the same top exterior measure, independently of the two chart selections. -/
theorem Compatible.wedgeMeasure_eq [Fintype J] {c : ComplexCover ι J M} (hc : a.Compatible c)
    (θ : κ → W → Matrix ι ι ℂ) (η : J → W → Matrix ι ι ℂ)
    (pos : ∀ j y, y ∈ (c.e j).source → (η j y).PosSemidef)
    (congr : ∀ i j y, y ∈ (a.e i).source → a.e i y ∈ (c.e j).target →
      let φ := (c.e j).symm ∘ a.e i
      θ i y = jac φ y * η j (φ y) * (jac φ y)ᴴ) :
    a.wedgeMeasure θ univ = c.wedgeMeasure η univ := by
  apply Measure.ext_of_iUnion_eq_univ a.iUnion_chartPiece
  intro i
  apply Measure.ext_of_iUnion_eq_univ c.iUnion_chartPiece
  intro j
  rw [Measure.restrict_restrict (c.measurableSet_chartPiece j),
    Measure.restrict_restrict (c.measurableSet_chartPiece j), inter_comm (c.chartPiece j),
    Measure.restrict_congr_mono inter_subset_left (a.wedgeMeasure_piece θ i),
    Measure.restrict_congr_mono inter_subset_right (c.wedgeMeasure_piece η j)]
  apply Measure.restrict_congr_mono (inter_subset_inter (a.chartPiece_subset i) (c.chartPiece_subset j))
  refine chartMeasure_overlap volume _ _ _ _ (fun y hy => (hc.forward hy.1 hy.2).restrictScalars ℝ)
    (fun y hy => ?_)
  have p := pos j _ ((c.e j).map_target hy.2)
  rw [congr i j y hy.1 hy.2, Function.comp_apply, topWedgeDensity_eq (p.mul_mul_conjTranspose_same _),
    topWedgeDensity_eq p, density_congruence (hc.forward hy.1 hy.2), mul_left_comm]

namespace Form.LocallyKahler
variable [CompactSpace M] {G : a.Form} {f : M → ℝ}

namespace Restricts
variable {h : G.LocallyKahler} {S : a.Form} {T : h.atlas.Form} (r : h.Restricts S T)
include r

theorem wedgeMeasure_eq (p : ∀ j y, y ∈ (h.atlas.e j).source → (T.coeff j y).PosSemidef) :
    h.atlas.wedgeMeasure T.coeff univ = a.wedgeMeasure S.coeff univ :=
  (h.compatible.wedgeMeasure_eq S.coeff T.coeff p fun _ _ _ hy hj => r.recover hy hj).symm

theorem perturbedVolume_eq (hf : T.smoothPotential 1 f) :
    T.perturbedVolume f = S.perturbedVolume f := by
  have sf := h.compatible.smoothScalar_iff.mp hf.charts
  rw [smoothPotential_charts_iff,inv_one,one_smul] at hf
  exact (r.addHessian sf).wedgeMeasure_eq fun j y hy => (hf.2 j y hy).posSemidef

end Restricts

theorem perturbedVolume_eq (h : G.LocallyKahler) (hf : G.smoothPotential 1 f) :
    (Form.metric h.potential).perturbedVolume f = G.perturbedVolume f :=
  h.restricts_metric.perturbedVolume_eq (h.smoothPotential_iff.mpr hf)

end Form.LocallyKahler
end Kahler.ComplexCover
