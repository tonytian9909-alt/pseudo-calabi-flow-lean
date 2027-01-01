module

public import PCF.Linearization.Cover
public import Kahler.LinearizedSymmetry
import Mathlib.Tactic.NormNum

/-! # From the differentiated pressure equation to its weak form

The local primitives of the tensor T are −log det b − P. Their
derivatives are used to justify integration by parts but do not occur
in the L² operator constant.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory
open Kahler ComplexCover ComplexCoordinates ComplexHessian MatrixCalculus MeasureTheory Filter
open PotentialChart (complexify smooth_complexify)
open scoped Topology Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u : a.Potential)
  {P : M → ℝ} (hp : ∀ i, ContDiffOn ℝ 2 (P ∘ a.e i) (a.e i).source)

theorem pressureTensor_local
    (hb : ∀ i, ContDiffOn ℝ 6 (b.v i) (a.e i).source)
    (hp' : ∀ i, ContDiffOn ℝ 4 (P ∘ a.e i) (a.e i).source) :
    (pressureTensor b hp).LocallyHessian := by
  let p (i : κ) (y : ι → ℂ) := -(logDet (b.metric i) y).re - P (a.e i y)
  refine ⟨p,fun i => ?_,fun i y hy => ?_⟩
  · have d : ContDiffOn ℝ 4 (logDet (b.metric i)) (a.e i).source :=
      fun _ hy => (b.smooth_logDet_of (by norm_num) hy (hb i)).contDiffWithinAt
    exact (Complex.reCLM.contDiff.comp_contDiffOn d).neg.sub (hp' i)
  · have he : complexify (p i) =ᶠ[𝓝 y] fun z =>
        (-1 : ℂ) * logDet (b.metric i) z + (-1 : ℂ) * complexify (P ∘ a.e i) z := by
      filter_upwards [(a.e i).open_source.mem_nhds hy] with z hz
      simp [p, complexify, b.logDet_real hz, sub_eq_add_neg]
    rw [gram_congr X Y he, gram_linear X Y _ _ (b.smooth_logDet hy)
      ((smooth_complexify (hp i)).contDiffAt ((a.e i).open_source.mem_nhds hy)),
      neg_one_smul, neg_one_smul, ← sub_eq_add_neg]
    rfl

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {m : ℝ}
include w

/-- A classical solution of (5.6) satisfies the transposed equation
used in Lemma 5.12. Both transformations of the Laplacian are proved
on the same cover, with the same volume. -/
theorem classical_weak (v : a.Test4) {q : M → ℝ}
    (hb : ∀ i, ContDiffOn ℝ 6 (b.v i) (a.e i).source)
    (hp' : ∀ i, ContDiffOn ℝ 4 (P ∘ a.e i) (a.e i).source)
    (hq : ∀ i, ContDiffOn ℝ 2 (q ∘ a.e i) (a.e i).source)
    (p : ∀ x, IsPressure (u.metric (a.index x) (a.point x))
      (a.hessian P (a.index x) (a.point x)) (b.chartRicci (a.index x) (a.point x)) m)
    (eq : ∀ x, IsVariation (u.metric (a.index x) (a.point x))
      (a.hessian P (a.index x) (a.point x)) (b.chartRicci (a.index x) (a.point x))
      (a.hessian v.val (a.index x) (a.point x)) (a.hessian q (a.index x) (a.point x)))
    (z : a.Test4) :
    (∫ x, q x * u.laplacian z.val x ∂u.volume ν) =
      ∫ x, v.val x * (pressureTensor b hp).contractTest u z x ∂u.volume ν := by
  have c (x) : u.formTrace (pressureTensor b hp) x = m := (p x).constant_trace
  have j (x) := (variation_iff b u hp v q x).mp (eq x)
  rw [u.integral_laplacian_symm (fun i => (z.property i).of_le (by norm_num)) hq w ν]
  simp_rw [j]
  exact u.integral_contractTest_symm w ν (pressureTensor_local b hp hb hp') c z v

end PCF.ParabolicTheory
