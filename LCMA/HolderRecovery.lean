module

public import LCMA.HolderDual
public import LCMA.Trace
import Mathlib.Tactic.Linarith

/-! # Recovering a sharp Hölder representative from averages

For each x, extend the values on smooth probabilities by an infimum
of upper bounds at x. Duality with the positive L² cone identifies this
extension with the given function almost everywhere. Only a countable
dense set of x is used in the last measure-theoretic step.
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

private theorem compare (x : X) (hp : 0 < γ) (hk : 0 ≤ K) {u : H}
    (h : ∀ q r : Q, |q.avg u - r.avg u| ≤ K * dual γ q r) (q r : Q) :
    q.avg u - K * expect q (radius x hp) ≤ r.avg u + K * expect r (radius x hp) := by
  have bound := (le_abs_self _).trans ((h q r).trans
    (mul_le_mul_of_nonneg_left (dual_radius x hp q r) hk))
  rw [mul_add] at bound
  linarith only [bound]

/-- Infimum extension to the Dirac masses. -/
def extend (a : ComplexCover ι κ X) (hp : 0 < γ) (K : ℝ) (u : H) (x : X) :=
  ⨅ q : SmoothProbability a μ, q.avg u + K * expect q (radius x hp)

private theorem bounds (x : X) (hp : 0 < γ) (hk : 0 ≤ K) {u : H}
    (h : ∀ q r : Q, |q.avg u - r.avg u| ≤ K * dual γ q r) (q : Q) :
    q.avg u - K * expect q (radius x hp) ≤ extend a hp K u x ∧
    extend a hp K u x ≤ q.avg u + K * expect q (radius x hp) := by
  have : Nonempty (SmoothProbability a μ) := ⟨q⟩
  refine ⟨le_ciInf (compare x hp hk h q),ciInf_le ?_ q⟩
  refine ⟨q.avg u - K * expect q (radius x hp),?_⟩
  rintro _ ⟨r,rfl⟩
  exact compare x hp hk h q r

theorem extend_holder (hp : 0 < γ) (hl : γ ≤ 1) (hk : 0 ≤ K) {u : H}
    (h : ∀ q r : Q, |q.avg u - r.avg u| ≤ K * dual γ q r) :
    HolderBound γ K (extend a hp K u) := by
  have : Nonempty (SmoothProbability a μ) := ⟨SmoothProbability.unit a μ⟩
  have one (x y : X) : extend a hp K u x - extend a hp K u y ≤ K * dist x y ^ γ := by
    rw [sub_le_comm]
    apply le_ciInf
    intro q
    have lo := (bounds x hp hk h q).2
    have hi := mul_le_mul_of_nonneg_left (radius_mean x y hp hl q) hk
    rw [mul_add] at hi
    linarith only [lo,hi]
  intro x y
  exact abs_sub_le_iff.mpr ⟨one x y,by rw [dist_comm]; exact one y x⟩

theorem extend_ae_at (x : X) (hp : 0 < γ) (hk : 0 ≤ K) {u : H}
    (h : ∀ q r : Q, |q.avg u - r.avg u| ≤ K * dual γ q r) :
    ∀ᵐ y ∂μ, |extend a hp K u x - u y| ≤ K * dist x y ^ γ := by
  let v := ContinuousMap.const X (extend a hp K u x)
  let d := K • radius x hp
  have lo : J (v - d) ≤ u := by
    refine (SmoothProbability.order_iff a).mpr fun q => ?_
    change expect q (v-d) ≤ q.avg u
    unfold v d
    rw [map_sub,map_smul,expect_const,smul_eq_mul]
    exact sub_le_iff_le_add.mpr (bounds x hp hk h q).2
  have hi : u ≤ J (v + d) := by
    refine (SmoothProbability.order_iff a).mpr fun q => ?_
    change q.avg u ≤ expect q (v+d)
    unfold v d
    rw [map_add,map_smul,expect_const,smul_eq_mul]
    exact sub_le_iff_le_add.mp (bounds x hp hk h q).1
  filter_upwards [(Lp.coeFn_le _ _).mpr lo,(Lp.coeFn_le _ _).mpr hi,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (v-d),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (v+d)] with y low high e f
  have l : extend a hp K u x - K * dist x y ^ γ ≤ u y := e.symm.trans_le low
  have r : u y ≤ extend a hp K u x + K * dist x y ^ γ := high.trans_eq f
  exact abs_sub_le_iff.mpr ⟨sub_le_comm.mp l,sub_le_iff_le_add'.mpr r⟩

theorem extend_ae (hp : 0 < γ) (hl : γ ≤ 1) (hk : 0 ≤ K) {u : H}
    (h : ∀ q r : Q, |q.avg u - r.avg u| ≤ K * dual γ q r) :
    extend a hp K u =ᵐ[μ] u := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let x := TopologicalSpace.denseSeq X
  have ae : ∀ᵐ y ∂μ, ∀ n : ℕ, |extend a hp K u (x n) - u y| ≤ K * dist (x n) y ^ γ :=
    ae_all_iff.mpr fun n => extend_ae_at (x n) hp hk h
  have cont := (extend_holder hp hl hk h).continuous hp
  filter_upwards [ae] with y hy
  have cap : |extend a hp K u y - u y| ≤ K * dist y y ^ γ :=
    (TopologicalSpace.denseRange_denseSeq X).induction_on (p := fun z =>
      |extend a hp K u z - u y| ≤ K * dist z y ^ γ) y
      (isClosed_le (cont.sub continuous_const).abs (continuous_const.mul
        ((continuous_id.dist continuous_const).rpow_const (fun _ => .inr hp.le)))) hy
  simpa only [dist_self,Real.zero_rpow hp.ne',mul_zero,abs_nonpos_iff,sub_eq_zero] using cap

/-- Every nonnegative bound is preserved in both directions, including zero. -/
theorem holder_iff_dual (hp : 0 < γ) (hl : γ ≤ 1) (hk : 0 ≤ K) (u : H) :
    (∃ v : C(X,ℝ), ⇑v =ᵐ[μ] u ∧ HolderBound γ K v) ↔
    ∀ q r : Q, |q.avg u - r.avg u| ≤ K * dual γ q r := by
  constructor
  · rintro ⟨v,hv,cap⟩
    have e : J v = u := Lp.ext ((ContinuousMap.coeFn_toLp μ v).trans hv)
    rw [← e]
    exact holder_to_dual hp hk cap
  · intro h
    have cap := extend_holder hp hl hk h
    exact ⟨⟨_,cap.continuous hp⟩,extend_ae hp hl hk h,cap⟩

end Probe
end LCMA
