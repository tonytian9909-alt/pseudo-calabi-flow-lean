module

public import Kahler.VariationDensity
import Kahler.LocalExtension

/-! # Testing the local primitive of a Kähler form

The cutoff preserves the primitive on a neighborhood of the prescribed
closed set. A single positive parameter then gives a global Kähler
variation which is a constant homothety there in every chart.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Filter Set ComplexHessian ComplexCoordinates
open PotentialChart (complexify)
open scoped Topology

variable {ι κ M : Type*} [Fintype ι]

/-- Any fourth-order local scalar can be used as a global variation on
a closed subset of its chart. The extension vanishes near the boundary. -/
theorem chart_test4_extension [MetricSpace M] [CompactSpace M] (a : ComplexCover ι κ M)
    (i : κ) {S : Set M} (closed : IsClosed S) (sub : S ⊆ (a.e i).target)
    {u : (ι → ℂ) → ℝ} (reg : ContDiffOn ℝ 4 u (a.e i).source) :
    ∃ h : a.Test4, tsupport h.val ⊆ (a.e i).target ∧
      ∀ x ∈ S, h.val =ᶠ[𝓝 x] u ∘ (a.e i).symm := by
  obtain ⟨χ,_,supp,one⟩ := a.local_cutoff (a.e i).open_target closed sub
  let f := u ∘ (a.e i).symm
  refine ⟨⟨χ.val * f,?_⟩,tsupport_mul_subset_left.trans supp,fun x hx => ?_⟩
  · intro j
    refine (a.e j).open_source.contDiffOn_iff.mpr fun y hy => ?_
    by_cases hi : a.e j y ∈ (a.e i).target
    · have d := reg.contDiffAt ((a.e i).open_source.mem_nhds (a.tr_mem hi))
      exact ((χ.property j).contDiffAt ((a.e j).open_source.mem_nhds hy)).mul
        (d.comp y ((a.transition j i y hy hi).restrict_scalars ℝ))
    · have zero := notMem_tsupport_iff_eventuallyEq.mp (mt (@supp _) hi)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [zero.comp_tendsto ((a.e j).continuousAt hy).tendsto] with z hz
      exact (congrArg (· * f (a.e j z)) hz).trans (zero_mul _)
  · filter_upwards [one x hx] with y hy
    exact (congrArg (· * f y) hy).trans (one_mul _)

namespace Potential
variable [DecidableEq ι]

/-- The parameter may have either sign. A germ in chart i determines
the metric at this point in every chart j meeting it. -/
theorem Represents.metric_of_primitive_germ [TopologicalSpace M] {a : ComplexCover ι κ M}
    {b w : a.Potential} {r : ℝ} {f : M → ℝ} (rep : b.Represents w (r • f))
    {i j : κ} {y : ι → ℂ} (hy : y ∈ (a.e j).source) (hi : a.e j y ∈ (a.e i).target)
    (germ : f =ᶠ[𝓝 (a.e j y)] b.v i ∘ (a.e i).symm) :
    w.metric j y = (1 + r) • b.metric j y := by
  have hz := a.tr_mem hi
  have pull : Tendsto (a.e i) (𝓝 (a.tr j i y)) (𝓝 (a.e j y)) := by
    simpa only [tr, Function.comp_apply, (a.e i).right_inv hi] using
      ((a.e i).continuousAt hz).tendsto
  have localEq : w.localPotential i =ᶠ[𝓝 (a.tr j i y)]
      complexify (fun z => (1 + r) * b.v i z) := by
    filter_upwards [(a.e i).open_source.mem_nhds hz, germ.comp_tendsto pull] with z h he
    have eq : w.v i z - b.v i z = r * f (a.e i z) := rep i z h
    change f (a.e i z) = b.v i ((a.e i).symm (a.e i z)) at he
    rw [he, (a.e i).left_inv h] at eq
    apply congrArg Complex.ofReal
    change w.v i z = (1 + r) * b.v i z
    rw [sub_eq_iff_eq_add.mp eq, add_mul, one_mul, add_comm]
  have smooth : ContDiffAt ℝ 2 (complexify (b.v i)) (a.tr j i y) :=
    (b.smooth_at hz).of_le (by decide)
  have scale : w.metric i (a.tr j i y) = (1 + r) • b.metric i (a.tr j i y) := by
    refine (gram_congr X Y localEq).trans ?_
    simpa only [zero_mul, add_zero, zero_smul] using!
      gram_real_linear X Y (1 + r) 0 smooth smooth
  rw [w.congruence hy hi, b.congruence hy hi, scale, Matrix.mul_smul, Matrix.smul_mul]

/-- One global admissible direction realizes the local primitive throughout
the support of g. The step is chosen after fixing the cutoff. -/
theorem exists_primitive_test [MetricSpace M] [CompactSpace M] {a : ComplexCover ι κ M}
    (b : a.Potential) (i : κ) (g : C(M,ℝ)) (hs : tsupport g ⊆ (a.e i).target) :
    ∃ h : C(M,ℝ), (∀ x ∈ tsupport g, h x = b.v i ((a.e i).symm x)) ∧
      ∃ (r : ℝ) (w : a.Potential), 0 < r ∧ b.Represents w (r • h : C(M,ℝ)) ∧
        ∀ j y, y ∈ (a.e j).source → g (a.e j y) ≠ 0 →
          w.metric j y = (1 + r) • b.metric j y := by
  obtain ⟨h,_,germ⟩ := a.chart_test4_extension i (isClosed_tsupport g) hs (b.smooth i)
  have small := (b.eventually_admissible h).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨r,hr,w,rep⟩ := (eventually_mem_nhdsWithin.and small).exists
  refine ⟨⟨h.val,a.continuous_test4 h⟩,fun x hx => (germ x hx).eq_of_nhds,
    r,w,hr,rep,fun j y hy ne => ?_⟩
  have mem := subset_tsupport g (Function.mem_support.mpr ne)
  exact rep.metric_of_primitive_germ hy (hs mem) (germ _ mem)

end Potential
end Kahler.ComplexCover
