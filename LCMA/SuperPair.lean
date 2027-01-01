module

public import LCMA.SuperTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Resolvent pairs in the smooth test set

Commutation is proved in L², before imposing positivity on the shifted
test. It therefore needs no differentiation of a fourth order equation.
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

namespace SuperTest
variable {t : ℝ}

theorem distance_bound (v z : SuperTest ν g) (ht : 0 < t)
    (shift : Approx g t v.test.val z.test.val) : v.distance z ≤ 2*t := by
  have hi : Integrable (⇑z.density) (μ) :=
    z.density.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have c := (a.continuous_val v.test).sub (a.continuous_val z.test)
  have le : v.distance z ≤ ∫ x, t * (z.density x + 1) ∂(μ) := by
    apply integral_mono (c.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hi.add (integrable_const _)).const_mul _)
    intro x
    have nn : 0 ≤ z.density x := z.positive x
    have e : z.test.val x - t * (z.density x - 1) = v.test.val x := by
      change z.test.val x - t * (1 + b.lcmaTest g.val z.test x - 1) = _
      rw [add_sub_cancel_left]
      exact shift x
    change |v.test.val x - z.test.val x| ≤ t * (z.density x + 1)
    rw [abs_le]
    constructor <;> nlinarith only [e,ht,mul_nonneg ht.le nn]
  rw [integral_const_mul,integral_add hi (integrable_const _),z.density_mass,
    integral_const,probReal_univ,one_smul] at le
  exact le.trans_eq (by ring)

variable (w : a.Partition)
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (p : SlicePoisson g E Y)

variable (ht : 0 < t)
local notation "R" => l2Resolvent w ν p ht

private theorem commute_test (v z : a.Test)
    (shift : Approx g t v.val z.val) :
    R (b.testL2 ν v) = b.testL2 ν z ∧ R (b.lcmaL2 g.val ν v) = b.lcmaL2 g.val ν z := by
  have e : b.shiftedL2 g.val ν t z = b.testL2 ν v :=
    b.shiftedL2_eq g.val ν t z ⟨v.val,a.continuous_val v⟩ shift
  have rwv := l2Resolvent_shift w ν p ht z
  rw [e] at rwv
  have h := l2Resolvent_shift w ν p ht v
  rw [b.shiftedL2_apply,map_sub,map_smul,rwv] at h
  rw [b.shiftedL2_apply] at e
  exact ⟨rwv,smul_right_injective _ ht.ne' (sub_right_inj.mp (h.trans e.symm))⟩

/-- The same shifted test works against every L² input. -/
theorem resolvent_pair (hb : b.Smooth) (hg : g.val.Smooth) (reg : SmoothElliptic g)
    (v : SuperTest ν g) :
    ∃ z : SuperTest ν g, Approx g t v.test.val z.test.val ∧ v.distance z ≤ 2*t ∧
      (z.probe hb hg).vector = R (v.probe hb hg).vector := by
  obtain ⟨y,⟨hy,eq⟩,_⟩ := Approx.exists_unique w ν p ht v.test.property
  let ξ : a.Test := ⟨y,hy⟩
  obtain ⟨vy,ly⟩ := commute_test (ν := ν) w p ht v.test ξ eq
  have sm : a.SmoothScalar ξ.val := by
    apply reg hb hg t⁻¹ ξ
    have e : (fun x => t⁻¹ * ξ.val x - b.lcmaTest g.val ξ x) =
        fun x => t⁻¹ * v.test.val x := funext ((Approx.shifted_iff ht).mp eq)
    rw [e]
    exact fun i => contDiffOn_const.mul (v.smooth i)
  have mean : (∫ x, ξ.val x ∂(μ)) = 0 := by
    rw [← integral_congr_ae (b.testL2_ae ν ξ),← vy,l2Resolvent_mean,
      integral_congr_ae (b.testL2_ae ν v.test),v.centered]
  have im : R (v.probe hb hg).vector = J (ContinuousMap.const X 1) + b.lcmaL2 g.val ν ξ := by
    rw [vector_eq,map_add,l2Resolvent_const,ly]
  have nn := l2Resolvent_nonneg w ν p ht (u := (v.probe hb hg).vector) (by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [(v.probe hb hg).vector_ae] with x hx
    exact (v.positive x).trans_eq hx.symm)
  rw [im] at nn
  let d := ContinuousMap.const X (1 : ℝ) + b.lcmaTest g.val ξ
  have h : 0 ≤ J d := by
    unfold d
    rw [map_add]
    exact nn
  have ae : ∀ᵐ x ∂(μ), 0 ≤ d x := by
    filter_upwards [(Lp.coeFn_nonneg _).mpr h,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (μ) d] with x hx he
    exact hx.trans_eq he
  let z : SuperTest ν g := ⟨ξ,sm,mean,fun x =>
    (isClosed_le continuous_const d.continuous).closure_subset (Measure.dense_of_ae ae x)⟩
  exact ⟨z,eq,distance_bound v z ht eq,(vector_eq hb hg z).trans im.symm⟩

theorem paired_error (hb : b.Smooth) (hg : g.val.Smooth) (reg : SmoothElliptic g)
    (sol : ChartSolution ν g u f) (v : SuperTest ν g) :
    ∃ z : SuperTest ν g, v.distance z ≤ 2*t ∧
      v.potential f - z.potential f = (v.probe hb hg).avg (sol.data ν - R (sol.data ν)) := by
  obtain ⟨z,_,le,he⟩ := resolvent_pair w p ht hb hg reg v
  refine ⟨z,le,?_⟩
  rw [potential_eq hb hg sol,potential_eq hb hg sol,SmoothProbability.avg,
    SmoothProbability.avg,SmoothProbability.avg,he,inner_sub_right]
  exact congrArg (_ - ·) ((l2Resolvent_selfAdjoint w ν p ht).isSymmetric _ _)

end SuperTest
end LCMA
