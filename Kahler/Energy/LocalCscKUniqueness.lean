module

public import Kahler.Energy.CscKUniqueness
public import Kahler.LocalOrbitPull
public import Kahler.ExactPotential
import Kahler.CompatibleRegularity
import Kahler.PerturbedForm

/-! # Transport of cscK uniqueness to the local potential atlas

An exact form on the restricted atlas admits a global real potential
by the background Poisson solver. Perturbing the original background
then recovers a metric in its de Rham class. This descent is applied to
each endpoint before invoking uniqueness on the original cover.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form
open MeasureTheory Filter ComplexCoordinates ComplexHessian MatrixCalculus
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι]

/-- Only the coefficient germs on the chart domains affect the cscK equation. -/
theorem constantScalar_congr [TopologicalSpace M] {a : ComplexCover ι κ M}
    {U V : a.Form} (eq : ∀ i y, y ∈ (a.e i).source → U.coeff i y = V.coeff i y) :
    U.ConstantScalar ↔ V.ConstantScalar := by
  unfold ConstantScalar
  refine exists_congr fun _ => forall_congr' fun i => forall_congr' fun y =>
    forall_congr' fun hy => ?_
  have germ : logDet (U.coeff i) =ᶠ[𝓝 y] logDet (V.coeff i) := by
    filter_upwards [(a.e i).open_source.mem_nhds hy] with z hz
    rw [logDet,logDet,eq i z hz]
  rw [eq i y hy, gram_congr X Y germ]

namespace LocallyKahler
variable [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} (h : G.LocallyKahler)
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
local notation "B" => Form.metric h.potential

/-- Recover each Kähler metric on the finite primitive atlas in the
original class. Equality is on chart sources, with no claim on arbitrary
extensions of the matrix fields. -/
theorem descend_in_class (solve : h.potential.ClassicalPoisson ν)
    {U : h.atlas.Form} (ku : U.IsKahler) (same : Nonempty (U.diff (B)).DeRhamPrimitive) :
    ∃ H : a.Form, H.IsKahler ∧ Nonempty (H.diff G).DeRhamPrimitive ∧
      (U.ConstantScalar ↔ H.ConstantScalar) ∧
      ∀ i y, y ∈ (h.atlas.e i).source → U.coeff i y = H.coeff (h.old i) y := by
  obtain ⟨p⟩ := same
  obtain ⟨f,hf,eq⟩ := solve.potential_of_exact h.smooth
    (ku.locallyKahler.primitive.diff (locallyKahler_metric h.smooth).primitive) p
  have coeff (i) (y) (hy : y ∈ (h.atlas.e i).source) :
      h.potential.metric i y + h.atlas.hessian f i y = U.coeff i y := by
    rw [eq i y hy]
    exact add_sub_cancel _ _
  obtain ⟨u,rep⟩ := (h.potential.admissible_iff (f := f)).mpr
    ⟨fun i => (hf i).of_le (by simp),fun i y hy => by rw [coeff i y hy]; exact ku.positive i y hy⟩
  have sm := h.compatible.smoothScalar_iff.mp hf
  let H := G.addHessian sm
  have kh : H.LocallyKahler := h.addHessian sm fun _ _ hy => h.positive_of_represented rep hy
  have hu (i) (y) (hy : y ∈ (h.atlas.e i).source) :
      U.coeff i y = u.metric i y := by
    rw [← coeff i y hy,hessian,rep.gram hy,add_sub_cancel]
  have uh (i) (y) (hy : y ∈ (h.atlas.e i).source) :
      u.metric i y = H.coeff (h.old i) y := h.represented_metric rep hy
  refine ⟨H,kh.isKahler,?_,?_,fun i y hy => (hu i y hy).trans (uh i y hy)⟩
  · apply Form.deRham_of_hessian sm
    intro i y _
    change a.hessian f i y = G.coeff i y + a.hessian f i y - G.coeff i y
    rw [add_sub_cancel_left]
  · exact (constantScalar_congr (V := Form.metric u) hu).trans
      ((constantScalar_metric_iff u).trans (h.constantScalar_iff kh uh).symm)

/-- The same biholomorphism pulls back the second endpoint to the first
on both atlases. No separate uniqueness theorem on the refinement is needed. -/
theorem bermanUniqueness (solve : h.potential.ClassicalPoisson ν)
    (ref : G.BermanUniqueness) : (B).BermanUniqueness := by
  intro _ conn _ _ hn _ U V ku kv eu ev cu cv
  obtain ⟨S,ks,es,cs,us⟩ := h.descend_in_class solve ku eu
  obtain ⟨T,kt,et,ct,vt⟩ := h.descend_in_class solve kv ev
  let := a.realAtlas
  obtain ⟨σ,mem,pull⟩ := ref inferInstance conn inferInstance a.complexAtlas_smooth hn
    h.isKahler S T ks kt es et (cs.mp cu) (ct.mp cv)
  have hol := mapsHolomorphically_of_biholomorphic (connectedComponentIn_subset _ _ mem)
  have pair := (h.pullsCoefficients_iff S T hol).mpr pull
  rw [h.biholomorphicMaps_eq]
  refine ⟨σ,mem,?_⟩
  intro i j y hi hj
  have hj' : h.atlas.inCharts σ i j y ∈ (h.atlas.e j).source := (h.atlas.e j).map_target hj
  dsimp only
  rw [us i y hi,vt j _ hj']
  exact pair i j y hi hj

end LocallyKahler
end Kahler.ComplexCover.Form
