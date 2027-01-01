module

public import LCMA.ContinuousResolvent
import Kahler.Parabolic.ParabolicExtrema
import Kahler.Heat.HeatLinearity
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Continuous LCMA resolvents without a fixed cohomology class

Work directly in the uniform norm on continuous functions. Density of
the shifted tests follows from a single projected Poisson solver.
The classical maximum principle passes through this dense range by
compactness. This also applies to distance data, with no differentiability
assumption at their centers or cut loci.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory Set Filter

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [CompactSpace X] [Nonempty X] {a : ComplexCover ι κ X}
  {b g : a.Potential} {t s : ℝ}

namespace ChartResolvent

def testMap (a : ComplexCover ι κ X) : a.Test →ₗ[ℝ] C(X, ℝ) where
  toFun u := ⟨u.val, a.continuous_val u⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def shift (b g : a.Potential) (t : ℝ) : a.Test →ₗ[ℝ] C(X, ℝ) :=
  testMap a - t • b.lcmaTest g

omit [CompactSpace X] [Nonempty X] in
theorem shift_apply (b g : a.Potential) (t : ℝ) (u : a.Test) (x : X) :
    shift b g t u x = u.val x - t * (Real.exp (b.ratio g x) * g.laplacian u.val x) := rfl

private theorem test_maximum (b g : a.Potential) (ht : 0 < t) (u : a.Test) :
    ∃ x, (∀ y, u.val y ≤ u.val x) ∧ u.val x ≤ shift b g t u x := by
  obtain ⟨x, _, peak⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (a.continuous_val u).continuousOn
  have hi (y) : u.val y ≤ u.val x := peak (mem_univ y)
  refine ⟨x, hi, ?_⟩
  have reg : a.Twice (fun y => -u.val y) := fun i => (u.property i).neg
  have sign := g.laplacian_nonneg_of_isLocalMin reg
    (x := x) (Eventually.of_forall fun y => neg_le_neg (hi y))
  have eq : g.laplacian (fun y => -u.val y) x = -g.laplacian u.val x := by
    simpa only [neg_one_mul, zero_mul, add_zero] using!
      g.laplacian_linear u.property u.property (-1) 0 x
  rw [eq, neg_nonneg] at sign
  rw [shift_apply]
  exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le sign)))

theorem test_bound (b g : a.Potential) (ht : 0 < t) (u : a.Test) :
    ‖testMap a u‖ ≤ 1 * ‖shift b g t u‖ := by
  have up (v : a.Test) (y) : v.val y ≤ ‖shift b g t v‖ := by
    obtain ⟨x, peak, cmp⟩ := test_maximum b g ht v
    exact ((peak y).trans cmp).trans ((le_abs_self _).trans ((shift b g t v).norm_coe_le_norm x))
  rw [one_mul]
  refine ((testMap a u).norm_le (norm_nonneg _)).mpr (fun y => abs_le.mpr ⟨?_, up u y⟩)
  have h := up (-u) y
  rw [map_neg, norm_neg] at h
  exact neg_le.mp h

end ChartResolvent

/-- An inverse on continuous data specified only by its action on a dense
range. No uniform estimate, positivity or symmetry is part of this input. -/
structure ChartResolvent (b g : a.Potential) where
  R : ∀ {t : ℝ}, 0 < t → C(X, ℝ) →L[ℝ] C(X, ℝ)
  dense : ∀ {t : ℝ}, 0 < t → DenseRange (ChartResolvent.shift b g t)
  test : ∀ {t : ℝ} (ht : 0 < t) (u : a.Test),
    R ht (ChartResolvent.shift b g t u) = ChartResolvent.testMap a u

namespace ChartResolvent
variable (P : ChartResolvent b g)

omit [CompactSpace X] [Nonempty X] in
/-- Uniqueness does not depend on the chosen Banach realization. In
particular the inverse from projected data agrees with the weak LCMA
resolvent whenever both are available. -/
theorem unique (Q : ChartResolvent b g) (ht : 0 < t) : P.R ht = Q.R ht := by
  refine DFunLike.coe_injective ((P.dense ht).equalizer (P.R ht).continuous
    (Q.R ht).continuous ?_)
  exact funext fun u => (P.test ht u).trans (Q.test ht u).symm

theorem maximum (ht : 0 < t) (f : C(X, ℝ)) :
    ∃ x, (∀ y, P.R ht f y ≤ P.R ht f x) ∧ P.R ht f x ≤ f x := by
  let S := P.R ht
  let A := {p : C(X, ℝ) × X | (∀ y, S p.1 y ≤ S p.1 p.2) ∧ S p.1 p.2 ≤ p.1 p.2}
  have closed : IsClosed A := by
    have left : Continuous (fun p : C(X, ℝ) × X => S p.1 p.2) :=
      (S.continuous.comp continuous_fst).eval continuous_snd
    have right : Continuous (fun p : C(X, ℝ) × X => p.1 p.2) := continuous_fst.eval continuous_snd
    unfold A
    rw [ofPred_and]
    refine IsClosed.inter ?_ (isClosed_le left right)
    simp only [ofPred_forall]
    exact isClosed_iInter fun y => isClosed_le
      ((S.continuous.comp continuous_fst).eval continuous_const) left
  have sub : range (shift b g t) ⊆ Prod.fst '' A := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨x, peak, cmp⟩ := test_maximum b g ht u
    refine ⟨(_, x), ?_, rfl⟩
    change (∀ y, P.R ht (shift b g t u) y ≤ P.R ht (shift b g t u) x) ∧
      P.R ht (shift b g t u) x ≤ shift b g t u x
    rw [P.test]
    exact ⟨peak, cmp⟩
  obtain ⟨⟨_, x⟩, hx, rfl⟩ := closure_minimal sub
    (isClosedMap_fst_of_compactSpace _ closed) (P.dense ht f)
  exact ⟨x, hx⟩

theorem mono (ht : 0 < t) : Monotone (P.R ht) := by
  intro f h le y
  obtain ⟨x, peak, cmp⟩ := P.maximum ht (f - h)
  have cap := ((peak y).trans cmp).trans (show (f - h) x ≤ 0 from sub_nonpos.mpr (le x))
  rw [map_sub] at cap
  exact sub_nonpos.mp cap

omit [CompactSpace X] [Nonempty X] in
theorem const (ht : 0 < t) (c : ℝ) :
    P.R ht (ContinuousMap.const X c) = ContinuousMap.const X c := by
  have eq : shift b g t (a.constant c) = ContinuousMap.const X c := by
    ext x
    rw [shift_apply]
    change c - t * (_ * g.laplacian (fun _ => c) x) = c
    rw [g.laplacian_const, mul_zero, mul_zero, sub_zero]
  exact (congrArg (P.R ht) eq.symm).trans (P.test ht _)

omit [Nonempty X] in
/-- The two-scale identity follows from agreement on shifted tests. -/
theorem identity (ht : 0 < t) (hs : 0 < s) (f : C(X, ℝ)) :
    t • P.R ht f - s • P.R hs f = (t-s) • P.R ht (P.R hs f) := by
  refine (P.dense hs).induction_on (p := fun v =>
    t • P.R ht v - s • P.R hs v = (t-s) • P.R ht (P.R hs v)) f
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u
  rw [P.test hs]
  calc
    _ = t • P.R ht (shift b g s u) - s • P.R ht (shift b g t u) := by rw [P.test ht]
    _ = _ := by
      simp only [shift, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
      module

section Projected

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

include w ν in
theorem dense_of_projected (p : Shifted.Projected g (fun x => Real.exp (b.ratio g x)) E Y)
    (ht : 0 < t) : DenseRange (shift b g t) := by
  refine a.denseRange_test4.mono ?_
  rintro _ ⟨u, rfl⟩
  have reg : a.Twice (fun x => t⁻¹ * u.val x) :=
    fun i => contDiffOn_const.mul ((u.property i).of_le (by norm_num))
  obtain ⟨v, ⟨hv, eq⟩, _⟩ := p.solve w ν (inv_pos.mpr ht) (fun _ => Real.exp_pos _) reg
  refine ⟨⟨v, hv⟩, ContinuousMap.ext fun x => ?_⟩
  have e := congrArg (fun z => t * z) (eq x)
  simpa only [mul_sub, mul_inv_cancel_left₀ ht.ne'] using! e

/-- This construction accepts any moving potential on the atlas. -/
def ofProjected (p : Shifted.Projected g (fun x => Real.exp (b.ratio g x)) E Y) :
    ChartResolvent b g where
  R {_} _ := (testMap a).extendOfNorm (shift b g _)
  dense := dense_of_projected w ν p
  test {_} ht _ := LinearMap.extendOfNorm_eq (dense_of_projected w ν p ht)
    ⟨1, test_bound b g ht⟩ _

/-- On the original LCMA branch use the existing resolvent on continuous
representatives, so no conversion of estimates or solutions is needed. -/
def ofSlice {k : b.SameClass} (p : SlicePoisson k E Y) : ChartResolvent b k.val where
  R := continuousResolvent w ν p
  dense := dense_of_projected w ν p
  test {_} ht u := continuousResolvent_classical w ν p ht _ _ u.property (fun _ => rfl)

end Projected
end ChartResolvent
end LCMA
