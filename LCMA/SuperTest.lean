module

public import Kahler.SmoothProbability
public import Kahler.CoverPartition
public import Kahler.CoverPoissonUnique
public import LCMA.SourceError
public import LCMA.MixedMeasure
import Kahler.SmoothStep
import Mathlib.Tactic.Linarith

/-! # Smooth tests for the linearized super-potential

Definition 5.25 and Lemma 5.26. The inverse is the centered elliptic
solve on a single slice. Neither a flow nor a family estimate enters.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
    {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
    {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {f u : X → ℝ}
local notation "μ" => b.probability ν
local notation "H" => Lp ℝ 2 (μ)
local notation "J" => ContinuousMap.toLp 2 (μ) ℝ

/-- Classical smooth elliptic regularity on a fixed compact manifold.
The lower-order coefficient is constant. This reference asserts no
existence, uniqueness, estimates, positivity or control of a family. -/
def SmoothElliptic (g : b.SameClass) : Prop :=
  b.Smooth → g.val.Smooth → ∀ (c : ℝ) (v : a.Test),
    a.SmoothScalar (fun x => c * v.val x - b.lcmaTest g.val v x) → a.SmoothScalar v.val

open Kahler.ComplexCoordinates Kahler.ComplexHessian Kahler.MatrixCalculus Filter
open Kahler.PotentialChart (smooth_complexify)
open scoped ContDiff Matrix.Norms.Operator ComplexOrder Topology

omit [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X] in
theorem smooth_lcma (hb : b.Smooth) (hg : g.val.Smooth) (v : a.Test)
    (hv : a.SmoothScalar v.val) : a.SmoothScalar (b.lcmaTest g.val v) := by
  intro i
  refine ((hb.ratio hg i).exp.mul ?_ : ContDiffOn ℝ ∞
    ((Real.exp ∘ (b.ratio g.val ∘ a.e i)) * (g.val.laplacian v.val ∘ a.e i)) _)
  intro y hy
  have nb := (a.e i).open_source.mem_nhds hy
  have hm : ContDiffAt ℝ ∞ (g.val.metric i) y :=
    contDiff_gram ComplexCoordinates.X ComplexCoordinates.Y ((smooth_complexify (hg i)).contDiffAt nb) (by simp)
  have hi := contDiff_inv hm (isUnit_iff_ne_zero.mpr (g.val.positive i y hy).det_pos.ne')
  have hh := contDiff_gram ComplexCoordinates.X ComplexCoordinates.Y
    ((smooth_complexify (hv i)).contDiffAt nb) (m := ∞) (by simp)
  have dt := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.contDiff.contDiffAt.comp y
    (hi.mul hh)
  refine ((Complex.reCLM.contDiff.contDiffAt.comp y dt).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [nb] with z hz
  exact g.val.laplacian_chart v.property hz

/-- The test set in Definition 5.25. Its normalization uses the background
probability, even though the super-potential integrates in moving volume. -/
@[ext] structure SuperTest (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (g : b.SameClass) where
  test : a.Test
  smooth : a.SmoothScalar test.val
  centered : (∫ x, test.val x ∂b.probability ν) = 0
  positive : ∀ x, 0 ≤ 1 + b.lcmaTest g.val test x

namespace SuperTest

def density (v : SuperTest ν g) : C(X, ℝ) := 1 + b.lcmaTest g.val v.test

def potential (v : SuperTest ν g) (f : X → ℝ) :=
  ∫ x, v.test.val x * f x ∂g.val.probability ν

def distance (v z : SuperTest ν g) :=
  ∫ x, |v.test.val x - z.test.val x| ∂(μ)

theorem density_mass (v : SuperTest ν g) : (∫ x, v.density x ∂(μ)) = 1 := by
  obtain ⟨_,rep⟩ := g.property
  have zero := g.val.mean_lap a.cutoffs ν v.test.property
  rw [rep.probability_ratio a.cutoffs ν,integral_exp_density (b.continuous_ratio g.val)] at zero
  have hi : Integrable (⇑(b.lcmaTest g.val v.test)) (μ) := (b.lcmaTest g.val v.test).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  change (∫ x, 1 + b.lcmaTest g.val v.test x ∂(μ)) = 1
  rw [integral_add (integrable_const _) hi, integral_const,probReal_univ,one_smul]
  exact (add_eq_left.mpr zero)

def probe (hb : b.Smooth) (hg : g.val.Smooth) (v : SuperTest ν g) :
    SmoothProbability a (μ) :=
  ⟨v.density,fun i => contDiffOn_const.add (smooth_lcma hb hg v.test v.smooth i),
    v.positive,v.density_mass⟩

theorem vector_eq (hb : b.Smooth) (hg : g.val.Smooth) (v : SuperTest ν g) :
    (v.probe hb hg).vector = J (ContinuousMap.const X 1) + b.lcmaL2 g.val ν v.test :=
  map_add (J) (ContinuousMap.const X 1) (b.lcmaTest g.val v.test)

theorem avg_eq {z : H} (hb : b.Smooth) (hg : g.val.Smooth) (v : SuperTest ν g)
    (zero : (∫ x, z x ∂(μ)) = 0) :
    (v.probe hb hg).avg z = distributionL ν g z v.test := by
  have one : ⟪J (ContinuousMap.const X 1),z⟫ = 0 := by
    change testPairing b ν z (a.constant 1) = 0
    simpa [testPairing_apply,ComplexCover.constant] using zero
  rw [SmoothProbability.avg,vector_eq,inner_add_left,one,zero_add]
  rfl

theorem potential_eq (hb : b.Smooth) (hg : g.val.Smooth)
    (sol : ChartSolution ν g u f) (v : SuperTest ν g) :
    v.potential f = (v.probe hb hg).avg (sol.data ν) := by
  rw [avg_eq hb hg v (sol.data_centered ν),distributionL_moving a.cutoffs ν]
  exact ((sol.tested a.cutoffs ν).2 v.test).symm

theorem probe_injective [ConnectedSpace X] (hb : b.Smooth) (hg : g.val.Smooth) :
    Function.Injective (probe (ν := ν) hb hg) := by
  intro v z e
  apply SuperTest.ext
  apply Subtype.ext
  apply g.val.poisson_unique v.test.property z.test.property
    (v.centered.trans z.centered.symm)
  intro x
  have eq : 1 + Real.exp (b.ratio g.val x) * g.val.laplacian v.test.val x =
      1 + Real.exp (b.ratio g.val x) * g.val.laplacian z.test.val x :=
    congrArg (fun d : SmoothProbability a (μ) => d.val x) e
  exact mul_left_cancel₀ (Real.exp_pos _).ne' (add_left_cancel eq)

variable (w : a.Partition)
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (p : SlicePoisson g E Y)

omit [CompleteSpace E] [CompleteSpace Y] in
include w p in
theorem probe_surjective (hb : b.Smooth) (hg : g.val.Smooth) (reg : SmoothElliptic g) :
    Function.Surjective (probe (ν := ν) hb hg) := by
  intro q
  let r : a.Test4 := ⟨fun x => 1 - q.val x,
    fun i => contDiffOn_const.sub ((q.smooth i).of_le (by simp))⟩
  have zero : (∫ x, r.val x ∂(μ)) = 0 := by
    change (∫ x, 1 - q.val x ∂(μ)) = 0
    rw [integral_sub (integrable_const _) (q.val.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),q.mass]
    simp
  obtain ⟨v,cent,eq⟩ := (slicePoisson_tests w ν p).centered r zero
  have id (x : X) : 1 + b.lcmaTest g.val v x = q.val x := by
    have e : -(b.lcmaTest g.val v x) = 1 - q.val x := eq x
    linarith
  have sm : a.SmoothScalar v.val := by
    apply reg hb hg 0 v
    have e : (fun x => 0 * v.val x - b.lcmaTest g.val v x) = fun x => 1 - q.val x := by
      funext x
      rw [zero_mul,zero_sub]
      exact eq x
    rw [e]
    exact fun i => contDiffOn_const.sub (q.smooth i)
  exact ⟨⟨v,sm,cent,fun x => (q.nonneg x).trans_eq (id x).symm⟩,
    SmoothProbability.ext (ContinuousMap.ext id)⟩

omit [CompleteSpace E] [CompleteSpace Y] in
include w p in
theorem probe_bijective [ConnectedSpace X] (hb : b.Smooth) (hg : g.val.Smooth)
    (reg : SmoothElliptic g) : Function.Bijective (probe (ν := ν) hb hg) :=
  ⟨probe_injective hb hg,probe_surjective w p hb hg reg⟩

end SuperTest
end LCMA
