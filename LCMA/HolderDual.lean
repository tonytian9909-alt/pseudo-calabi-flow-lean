module

public import Kahler.SmoothProbability
public import LCMA.Holder
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Distance dual to the Hölder seminorm on a compact metric space

The linearized equation is not needed here. A smooth probability is used
only as a positive functional taking the value one at the constant one.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace Probe
variable {ι κ X : Type*} [Fintype ι] [MetricSpace X] [MeasurableSpace X]
    [CompactSpace X] [BorelSpace X] {a : ComplexCover ι κ X}
    {μ : Measure X} [IsProbabilityMeasure μ] {γ K : ℝ}
local notation "H" => Lp ℝ 2 μ
local notation "J" => ContinuousMap.toLp 2 μ ℝ
local notation "Q" => SmoothProbability a μ

def expect (q : Q) : C(X,ℝ) →ₗ[ℝ] ℝ where
  toFun v := q.avg (J v)
  map_add' u v := by simp only [SmoothProbability.avg,map_add,inner_add_right]
  map_smul' r v := by simp only [SmoothProbability.avg,map_smul,real_inner_smul_right,smul_eq_mul,RingHom.id_apply]

theorem expect_const (q : Q) (r : ℝ) : expect q (ContinuousMap.const X r) = r :=
  q.avg_const r

theorem expect_mono (q : Q) {u v : C(X,ℝ)} (le : u ≤ v) : expect q u ≤ expect q v := by
  apply (SmoothProbability.order_iff a).mp _ q
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ u,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ v] with x l h
  exact l.trans_le ((le x).trans_eq h.symm)

theorem expect_le (q : Q) {v : C(X,ℝ)} {r : ℝ} (h : ∀ x, v x ≤ r) : expect q v ≤ r :=
  (expect_mono q (v := ContinuousMap.const X r) h).trans_eq (expect_const q r)

theorem le_expect (q : Q) {v : C(X,ℝ)} {r : ℝ} (h : ∀ x, r ≤ v x) : r ≤ expect q v :=
  (expect_const q r).symm.trans_le (expect_mono q (u := ContinuousMap.const X r) h)

/-- Nonnegative symmetric cost, defined without a finiteness convention
on the seminorm of a general continuous function. -/
def dual (γ : ℝ) (q r : Q) :=
  ⨆ v : {v : C(X,ℝ) // HolderBound γ 1 v}, |expect q v.val - expect r v.val|

private theorem bound_one (hp : 0 < γ) (q r : Q) {v : C(X,ℝ)}
    (h : HolderBound γ 1 v) :
    expect q v - expect r v ≤ Metric.diam (Set.univ : Set X) ^ γ := by
  rw [sub_le_iff_le_add]
  apply expect_le
  intro x
  rw [← sub_le_iff_le_add']
  apply le_expect
  intro y
  rw [sub_le_comm]
  have cap := (le_abs_self _).trans (h x y)
  rw [one_mul] at cap
  exact cap.trans (Real.rpow_le_rpow dist_nonneg
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)) hp.le)

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
private theorem test_nonempty (X : Type*) [MetricSpace X] (γ : ℝ) :
    Nonempty {v : C(X,ℝ) // HolderBound γ 1 v} :=
  ⟨⟨0,fun x y => by simpa using Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) γ⟩⟩

theorem dual_le (hp : 0 < γ) (q r : Q) :
    dual γ q r ≤ Metric.diam (Set.univ : Set X) ^ γ := by
  have := test_nonempty X γ
  exact ciSup_le fun v => abs_sub_le_iff.mpr
    ⟨bound_one hp q r v.property,bound_one hp r q v.property⟩

theorem test_le (hp : 0 < γ) (q r : Q) {v : C(X,ℝ)} (h : HolderBound γ 1 v) :
    |expect q v - expect r v| ≤ dual γ q r := by
  apply le_ciSup (f := fun z : {z : C(X,ℝ) // HolderBound γ 1 z} =>
    |expect q z.val - expect r z.val|) _ (⟨v,h⟩ : {z : C(X,ℝ) // HolderBound γ 1 z})
  refine ⟨Metric.diam (Set.univ : Set X) ^ γ,?_⟩
  rintro _ ⟨z,rfl⟩
  exact abs_sub_le_iff.mpr ⟨bound_one hp q r z.property,bound_one hp r q z.property⟩

theorem dual_nonneg (hp : 0 < γ) (q r : Q) : 0 ≤ dual γ q r := by
  obtain ⟨v⟩ := test_nonempty X γ
  exact (abs_nonneg _).trans (test_le hp q r v.property)

theorem dual_comm (γ : ℝ) (q r : Q) : dual γ q r = dual γ r q := by
  exact iSup_congr fun _ => abs_sub_comm _ _

theorem dual_triangle (hp : 0 < γ) (q r w : Q) :
    dual γ q w ≤ dual γ q r + dual γ r w := by
  have := test_nonempty X γ
  exact ciSup_le fun v => (abs_sub_le _ (expect r v.val) _).trans
    (add_le_add (test_le hp q r v.property) (test_le hp r w v.property))

theorem holder_to_dual (hp : 0 < γ) (hk : 0 ≤ K) {u : C(X,ℝ)} (h : HolderBound γ K u)
    (q r : Q) : |expect q u - expect r u| ≤ K * dual γ q r := by
  rcases hk.eq_or_lt with z|pos
  · subst K
    rw [zero_mul]
    have e (s : Q) (x : X) : expect s u = u x :=
      le_antisymm (expect_le s fun y => sub_nonpos.mp
        ((le_abs_self _).trans ((h y x).trans_eq (zero_mul _))))
        (le_expect s fun y => sub_nonpos.mp
          ((le_abs_self _).trans ((h x y).trans_eq (zero_mul _))))
    obtain ⟨x⟩ := (MeasureTheory.nonempty_of_isProbabilityMeasure μ)
    rw [e q x,e r x,sub_self,abs_zero]
  · have cap : HolderBound γ 1 ⇑(K⁻¹ • u) := by
      intro x y
      change |K⁻¹ * u x - K⁻¹ * u y| ≤ _
      rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr pos),one_mul]
      exact (inv_mul_le_iff₀ pos).mpr (h x y)
    have le := test_le hp q r cap
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,
      abs_of_pos (inv_pos.mpr pos)] at le
    exact (inv_mul_le_iff₀ pos).mp le

/-- The mean snowflaked distance to a point, with no Dirac masses
included in the original test space. -/
def radius (x : X) (hp : 0 < γ) : C(X,ℝ) :=
  ⟨fun y => dist x y ^ γ,
   (continuous_const.dist continuous_id).rpow_const (fun _ => .inr hp.le)⟩

omit [MeasurableSpace X] [CompactSpace X] [BorelSpace X] in
theorem radius_triangle (x y z : X) (hp : 0 < γ) (hl : γ ≤ 1) :
    radius x hp z ≤ dist x y ^ γ + radius y hp z :=
  (Real.rpow_le_rpow dist_nonneg (dist_triangle x y z) hp.le).trans
    (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg hp.le hl)

theorem radius_mean (x y : X) (hp : 0 < γ) (hl : γ ≤ 1) (q : Q) :
    expect q (radius x hp) ≤ dist x y ^ γ + expect q (radius y hp) := by
  rw [← expect_const q (dist x y ^ γ),← map_add]
  exact expect_mono q (fun z => radius_triangle x y z hp hl)

private theorem around (x : X) (hp : 0 < γ) (q : Q) {v : C(X,ℝ)}
    (h : HolderBound γ 1 v) : |expect q v - v x| ≤ expect q (radius x hp) := by
  rw [abs_sub_comm, abs_sub_le_iff]
  have h' (y : X) := abs_sub_le_iff.mp ((h x y).trans_eq (one_mul _))
  rw [← expect_const q (v x),← map_sub,← map_sub]
  exact ⟨expect_mono q fun y => (h' y).1,expect_mono q fun y => (h' y).2⟩

theorem dual_radius (x : X) (hp : 0 < γ) (q r : Q) :
    dual γ q r ≤ expect q (radius x hp) + expect r (radius x hp) := by
  have := test_nonempty X γ
  apply ciSup_le
  intro v
  refine (abs_sub_le _ (v.val x) _).trans (add_le_add (around x hp q v.property) ?_)
  rw [abs_sub_comm]
  exact around x hp r v.property

end Probe
end LCMA
