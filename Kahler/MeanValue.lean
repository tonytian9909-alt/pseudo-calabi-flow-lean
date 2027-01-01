module

public import Kahler.Heat.SubharmonicMeanBound
public import Kahler.MeanScale
import Kahler.ExponentialLaplacian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The local logarithmic mean estimate in Tian–Zheng, Claim 3.17

Only the germ on the closed unit ball is extended. Bounds on derivatives
of the extension never enter the constant. The reference measure in this
step is the probability volume of the metric under consideration.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

theorem local_log_mean (ls : a.LiSchoen) (balls : a.RicciBalls) :
    a.LocalLogMean ν := by
  intro conn hn C c hc hp
  let _ := conn
  let α := Real.sqrt (2 * (Fintype.card ι : ℝ) * c)
  obtain ⟨M,hm,mean⟩ := ls.subsolution (ν := ν) balls conn hn hc (show 0 ≤ α from Real.sqrt_nonneg _)
  refine ⟨M,hm,?_⟩
  intro k sm K l hk low hl scale y U op room S v reg upper
  let d x := l * k.chartDistance y x
  have cd : Continuous d := continuous_const.mul (k.continuous_chartDistance k.linked y)
  have ms : MeasurableSet S := (isOpen_lt cd continuous_const).measurableSet
  have base : y ∈ S := by
    change l * Chain.distance k.step y y < 1
    rw [Chain.diag,mul_zero]
    exact zero_lt_one
  let T := {x | d x ≤ 1}
  have sub : S ⊆ T := fun _ hx => (show d _ < 1 from hx).le
  have inc : T ⊆ U := fun x hx => room ((show d x ≤ 1 from hx).trans_lt one_lt_two)
  obtain ⟨g,dg,eq⟩ := a.local_extension op (isClosed_le cd continuous_const) inc reg
  let W x := Real.exp (-g x)
  have wreg : a.Twice W := fun i => (dg i).neg.exp
  have agree : EqOn W (fun x => Real.exp (-v x)) S := fun x hx =>
    congrArg (fun t => Real.exp (-t)) (eq x (sub hx)).eq_of_nhds
  have int : IntegrableOn W S (k.probability ν) :=
    ((a.continuous_test wreg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have cancel : α^2 * l^2 / 2 = (Fintype.card ι : ℝ) * (c*l^2) := by
    unfold α
    rw [Real.sq_sqrt (by positivity)]
    ring
  have lap (x) (hx : x ∈ S) : -(α^2 * l^2 / 2) * W x ≤ k.laplacian W x := by
    rw [cancel]
    exact ((upper x (inc (sub hx))).congr (eq x (sub hx))).exp_neg_of_twice dg
  have result := mean k sm K l hk low hl scale y W wreg (fun _ => (Real.exp_pos _).le) lap
  refine ⟨int.congr_fun agree ms,?_⟩
  rw [← show W y = Real.exp (-v y) from agree base,← setIntegral_congr_fun ms agree]
  exact result

end Kahler.ComplexCover
