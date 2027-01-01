module

public import LCMA.HeatShift
public import LCMA.Surface
public import Kahler.Heat.HeatTestPath
public import Kahler.CurveHeatBound
import Kahler.Heat.HeatOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The logarithmic estimate on curves

Tian–Zheng (5.43b)–(5.44). All heat tests are on the fixed background
and use the background probability. The factor two in the constant
comes from running the real heat equation at half the complex time.
-/
@[expose] public section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "μ" => b.probability ν
local notation "J" => ContinuousMap.toLp 2 μ ℝ

include w in
theorem curve_heat_test (one : Fintype.card ι = 1) {u : ℝ → C(X, ℝ)}
    (heat : b.HeatPath u) (nn : ∀ x, 0 ≤ u 0 x) :
    HeatTest (b.testL2 ν) (b.lcmaL2 g.val ν) (J (u 0)) 1 (fun s : ℝ => J (u (s/2))) := by
  refine ⟨by simp, (heat.toLp_half_cont μ).mono Icc_subset_Ici_self,?_,?_,?_⟩
  · intro s hs
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (u (s/2))] with x hx
    exact (heat.nonneg nn (div_nonneg hs.1 zero_le_two) x).trans_eq hx.symm
  · intro s hs
    rcases hs.1.eq_or_lt with h | h
    · simp [← h]
    rw [integral_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (u (s/2))),
      integral_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (u 0))]
    exact heat.mass w ν (half_pos h)
  · intro s hs
    obtain ⟨ξ,eq,d⟩ := heat.toLp_half_deriv ν s hs.1
    refine ⟨ξ,?_,d.congr_deriv ?_⟩
    · rw [b.testL2_apply]
      exact congrArg J (ContinuousMap.ext (fun x => congrFun eq x))
    · apply Lp.ext
      filter_upwards [b.lcmaL2_ae b ν ξ,b.lcmaL2_ae g.val ν ξ] with x hx hy
      rw [hx,hy,TraceOne.laplacian b b one ξ.property,TraceOne.laplacian b g.val one ξ.property]

/-- This estimate retains the L¹ mass of each bounded source, even
at the critical logarithmic exponent. -/
def CurveShift (k : a.Potential) (C : ℝ) : Prop :=
  ∀ g : k.SameClass, ∀ {h v : Lp ℝ 2 (k.probability ν)} {t ε M : ℝ}, WeakApprox ν g t h v →
    0 < t → t ≤ 1 → 0 < ε → ε ≤ 1 → 0 ≤ h → 0 ≤ M → (∀ᵐ x ∂k.probability ν, |h x| ≤ M) →
      ∃ Z : ℝ, 0 ≤ Z ∧ eLpNorm (⇑(t • v)) ∞ (k.probability ν) = ENNReal.ofReal Z ∧
        (1 - Real.exp (-1)) * Z ≤ ε * M + C * (∫ x, |h x| ∂k.probability ν) * Real.log (1/ε)

include w in
theorem curve_shift [ConnectedSpace X] (hd : b.BackgroundDistance) (hb : b.Smooth)
    (one : Fintype.card ι = 1) (solve : b.HeatSolvable) (ref : b.RealHarnackAt) :
    ∃ C : ℝ, 0 < C ∧ CurveShift ν b C := by
  obtain ⟨C,hC,cap⟩ := Potential.curve_heat_bound w ν hd hb one ref
  have pos : 0 < 2*C := mul_pos two_pos hC
  refine ⟨2*C,pos,?_⟩
  intro g h v t ε M eq ht ht₁ he he₁ hn hm size
  have nn : 0 ≤ ∫ x, |h x| ∂μ := integral_nonneg fun _ => abs_nonneg _
  have lg := Real.log_nonneg ((one_le_div he).mpr he₁)
  apply eq.heat_split (D := 2*C) ht ht₁ he he₁ hn hm size
    (mul_nonneg (mul_nonneg pos.le nn) lg)
  intro φ hφ
  obtain ⟨u,init,heat⟩ := solve (a.test4ToContinuousMap φ)
  have positive : ∀ x, 0 ≤ u 0 x := by rw [init]; exact hφ
  have test := curve_heat_test (g := g) w ν one heat positive
  rw [init] at test
  have upper (s : ℝ) (hs : 0 < s) (le : s ≤ 1) :
      ∀ᵐ x ∂μ, J (u (s/2)) x ≤ 2*C / s * (∫ y, φ.val y ∂μ) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (u (s/2))] with x hx
    have bound := cap u heat positive (s/2) (half_pos hs) (by linarith) x
    rw [init,show C / (s/2) = 2*C/s by rw [div_div_eq_mul_div]; ring] at bound
    exact hx.trans_le bound
  refine ⟨_,test,?_,?_⟩
  · have mass : 0 ≤ ∫ y, φ.val y ∂μ := integral_nonneg hφ
    have bd : ∀ᵐ x ∂μ, ‖J (u (1/2)) x‖ ≤ 2*C * ∫ y, φ.val y ∂μ := by
      filter_upwards [upper 1 one_pos le_rfl,
        (Lp.coeFn_nonneg _).mpr (test.pos 1 (right_mem_Icc.mpr zero_le_one))] with x hx nnx
      rw [Real.norm_of_nonneg nnx]
      simpa only [div_one] using hx
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (mul_nonneg pos.le mass) bd
  · have late := test.late_le_log (D := 2*C) (h := h) he he₁ ?_
    · rw [show J (a.test4ToContinuousMap φ) = a.test4ToLp μ 2 φ from rfl,
        integral_congr_ae (a.coeFn_test4ToLp μ 2 φ)] at late
      exact late
    intro s hs
    rw [show J (a.test4ToContinuousMap φ) = a.test4ToLp μ 2 φ from rfl,
      integral_congr_ae (a.coeFn_test4ToLp μ 2 φ)]
    exact upper s (he.trans_le hs.1) hs.2

end LCMA
