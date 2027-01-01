module

public import Kahler.CoverLength
import Kahler.FrameContinuity
import Mathlib.Tactic.NormNum
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Joint continuity of the length of a fixed C¹ test

The local metric can depend on a parameter in any topological space.
All derivatives are spatial. Inversion is used only at a positive matrix.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MatrixCalculus ComplexCoordinates ComplexHessian
open ScalarHessian (grad)
open PotentialChart (complexify smooth_complexify)
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Operator

variable {ι κ X A : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [TopologicalSpace A] {a : ComplexCover ι κ X} (u : A → a.Potential)
local notation "W" => (ι → ℂ)

theorem continuousAt_family_chartNormSq
    {i : κ} {p : A} {y : ι → ℂ} (hy : y ∈ (a.e i).source)
    (metric : ContinuousAt (fun z : A × W => (u z.1).metric i z.2) (p,y))
    {f : X → ℝ} (hf : ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) :
    ContinuousAt (fun z : A × W => ((u z.1).chartNormSq f i z.2).re) (p,y) := by
  have d := (smooth_complexify hf).contDiffAt ((a.e i).open_source.mem_nhds hy)
  have dg (k : ι) := contDiff_dz (ComplexCoordinates.X k) (Y k) d (m := 0) (by norm_num)
  have tensor : ContDiffAt ℝ 0
      (fun z => MixedGradient.tensor (grad ComplexCoordinates.X Y (complexify (f ∘ a.e i)) z)) y :=
    contDiffAt_entries.mpr fun k l =>
      (dg k).mul (Complex.conjCLE.contDiff.contDiffAt.comp y (dg l))
  have inv : ContinuousAt (fun B : Matrix ι ι ℂ => B⁻¹) ((u p).metric i y) :=
    (contDiff_inv (n := 1) (g := id) contDiffAt_id
      (isUnit_iff_ne_zero.mpr ((u p).positive i y hy).det_pos.ne')).continuousAt
  unfold chartNormSq
  apply continuousAt_trace_re
  apply ContinuousAt.mul
  · exact tensor.continuousAt.comp (f := Prod.snd) (continuousAt_snd (p := (p,y)))
  · exact inv.comp_of_eq metric rfl

theorem continuous_family_length
    (metric : ∀ i p y, y ∈ (a.e i).source →
      ContinuousAt (fun z : A × W => (u z.1).metric i z.2) (p,y))
    {f : X → ℝ} (hf : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) :
    Continuous (fun z : A × X => (u z.1).length f z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨p,x⟩
  obtain ⟨i,hx⟩ := a.covers x
  let e := (OpenPartialHomeomorph.refl A).prod (a.e i)
  have hit : (p,x) ∈ e.target := ⟨Set.mem_univ _,hx⟩
  apply (e.continuousAt_iff_continuousAt_comp_right hit).mpr
  let y := (a.e i).symm x
  have hy : y ∈ (a.e i).source := (a.e i).map_target hx
  have c := continuousAt_family_chartNormSq u hy (metric i p y hy) (f := f) (hf i)
  refine c.sqrt.congr ?_
  filter_upwards [e.open_source.eventually_mem (e.map_target hit)] with z hz
  exact ((u z.1).length_chart f hz.2).symm

end Kahler.ComplexCover.Potential
