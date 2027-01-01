module

public import LCMA.MixedComparison
public import Kahler.WeightedProbability
public import Kahler.Energy.CoverAubinCocycleSegment
import Kahler.CoverShift
import Kahler.TraceKernel
import Kahler.Heat.HeatLinearity
import Kahler.TraceOrder
import LCMA.Surface
import Kahler.CoverPressureTrace
import Kahler.CoverLengthTrace
import Mathlib.Tactic.Linarith

/-! # The smooth-test version of the mixed measure assumption

In Tian–Zheng (5.13a) the mixed measure can be given by its action
on smooth scalars. To use the transposed resolvent it suffices to
approximate each nonnegative C² test together with its Laplacian.
The positive offset used below has Laplacian zero.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {ψ : Lp ℝ 2 (b.probability ν)} {B : ℝ} {r : X → ℝ}

local notation "μ" => g.val.probability ν

include w in
theorem distributionL_moving (ξ : a.Test) :
    distributionL ν g ψ ξ = ∫ x, ψ x * g.val.laplacian ξ.val x ∂μ := by
  rw [distributionL_apply,← b.energy_volume w ν g,MovingSlice.integral_volume]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp only [Potential.energyFamily]; ring

omit [MeasurableSpace X] [BorelSpace X] [Nonempty X] in
private theorem positive_approx (g : b.SameClass) (ξ : a.Test) (pos : ∀ x, 0 ≤ ξ.val x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ φ, a.SmoothScalar φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, |φ x - ξ.val x| ≤ ε) ∧
      ∀ x, |g.val.laplacian φ x - g.val.laplacian ξ.val x| ≤ ε := by
  obtain ⟨f,hf,val,lap⟩ := a.approximate_laplacians_smooth (fun _ : Unit => g.val)
    ξ.property (half_pos he)
  refine ⟨fun x => f x - -(ε/2),fun i => (hf i).sub contDiffOn_const,?_,?_,?_⟩
  · intro x
    linarith only [(abs_le.mp (val x)).1,pos x]
  · intro x
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp (val x)).1,(abs_le.mp (val x)).2,he]
  · rw [g.val.laplacian_sub_const]
    exact fun x => (lap () x).trans (half_le_self he.le)

include w in
/-- C² and smooth nonnegative tests give identical domination orders.
Only L¹ integrability in the moving volume enters the passage to the limit. -/
theorem mixedDominates_iff_smooth (hb : 0 ≤ B) :
    MixedDominates ν g ψ B r ↔ Integrable r μ ∧
      ∀ ξ : X → ℝ, a.SmoothScalar ξ → (∀ x, 0 ≤ ξ x) →
        (∫ x, ξ x * |r x| ∂μ) ≤ B *
          ((∫ x, ξ x * Wedge.trace (b.frame g.val x).w ∂μ) +
            ∫ x, ψ x * g.val.laplacian ξ x ∂μ) := by
  have twice {ξ : X → ℝ} (hξ : a.SmoothScalar ξ) : a.Twice ξ :=
    fun i => (hξ i).of_le (by simp)
  constructor
  · intro h
    refine ⟨h.integrable,fun ξ sm pos => ?_⟩
    have le := h.tests ⟨ξ,twice sm⟩ pos
    rw [distributionL_moving w ν] at le
    exact le
  rintro ⟨hi,test⟩
  refine ⟨hi,fun ξ pos => ?_⟩
  rw [distributionL_moving w ν]
  have int : Integrable (⇑ψ) μ := by
    rw [← b.energy_volume w ν g,MovingSlice.integrable_volume_iff]
    have src := (Lp.memLp ψ).integrable (by norm_num)
    obtain ⟨C,hc⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous
      (b.continuous_ratio g.val).rexp
    exact src.bdd_mul (b.continuous_ratio g.val).rexp.aestronglyMeasurable (ae_of_all _ hc)
  let tr := fun x => Wedge.trace (b.frame g.val x).w
  have it : Integrable tr μ := (b.continuous_trace_frame g.val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  by_contra! bad
  obtain ⟨ε,he,small⟩ := exists_pos_mul_lt (sub_pos.mpr bad)
    ((∫ x, ‖|r x|‖ ∂μ) + B * ((∫ x, ‖tr x‖ ∂μ) + (∫ x, ‖ψ x‖ ∂μ)))
  obtain ⟨φ,sm,nn,val,lap⟩ := positive_approx g ξ pos he
  have cont := a.continuous_test (twice sm)
  have residual := integral_mul_sub_le_of_uniform hi.abs cont (a.continuous_val ξ) val
  have trace := integral_mul_sub_le_of_uniform it cont (a.continuous_val ξ) val
  have weak := integral_mul_sub_le_of_uniform int (g.val.continuous_laplacian (twice sm))
    (g.val.continuous_laplacian ξ.property) lap
  simp only [mul_comm |r _|] at residual
  simp only [tr,mul_comm (Wedge.trace _)] at trace small
  have err := mul_le_mul_of_nonneg_left
    (add_le_add (abs_sub_le_iff.mp trace).1 (abs_sub_le_iff.mp weak).1) hb
  linarith only [small, (abs_sub_le_iff.mp residual).2, test φ sm nn, err]

/-- The measure n ωψ ∧ ω^(n−1) in probability units, specified by (5.13a).
Its normalization is forced by testing against the constant one. -/
def IsMixedMeasure (g : b.SameClass) (ψ : Lp ℝ 2 (b.probability ν)) (m : Measure X) : Prop :=
  ∀ ξ : X → ℝ, a.SmoothScalar ξ → (∀ x, 0 ≤ ξ x) →
    (∫ x, ξ x ∂m) = (∫ x, ξ x * Wedge.trace (b.frame g.val x).w ∂g.val.probability ν) +
      ∫ x, ψ x * g.val.laplacian ξ x ∂g.val.probability ν

include w in
theorem IsMixedMeasure.mass {m : Measure X} (test : IsMixedMeasure ν g ψ m) :
    m.real Set.univ = Fintype.card ι := by
  obtain ⟨_,rep⟩ := g.property
  simpa only [integral_const,smul_eq_mul,mul_one,one_mul,g.val.laplacian_const,
    mul_zero,integral_zero,add_zero,rep.symm.mean_trace w ν] using
    test (fun _ => 1) (fun _ => contDiffOn_const) (fun _ => zero_le_one)

include w in
theorem IsMixedMeasure.finite {m : Measure X} (test : IsMixedMeasure ν g ψ m)
    (hn : 0 < Fintype.card ι) : IsFiniteMeasure m := by
  have pos : 0 < m.real Set.univ := (test.mass w ν).symm ▸ Nat.cast_pos.mpr hn
  exact ⟨(ENNReal.toReal_pos_iff.mp pos).2⟩

include w in
/-- The residual has moving L¹ norm at most nB, even in the absence
of a pointwise trace bound or an upper density bound. -/
theorem MixedDominates.mass_le (h : MixedDominates ν g ψ B r) :
    (∫ x, |r x| ∂μ) ≤ B * Fintype.card ι := by
  obtain ⟨_,rep⟩ := g.property
  simpa only [ComplexCover.constant,distributionL_moving w ν,one_mul,g.val.laplacian_const,
    mul_zero,integral_zero,add_zero,rep.symm.mean_trace w ν] using
    h.tests (a.constant 1) (fun _ => zero_le_one)

include w in
/-- From the actual inequality of finite measures. The measure m is
normalized as n ωψ ∧ ω^(n−1) per unit background volume. Its defining
identity (5.13a) need only hold on smooth nonnegative functions. -/
theorem MixedDominates.of_measure (hb : 0 ≤ B) (m : Measure X) (hn : 0 < Fintype.card ι)
    (test : IsMixedMeasure ν g ψ m)
    (meas : AEMeasurable r μ)
    (dom : weightMeasure μ (fun x => |r x|) ≤ ENNReal.ofReal B • m) :
    MixedDominates ν g ψ B r := by
  let := test.finite w ν hn
  have hi : Integrable r μ := by
    refine ⟨meas.aestronglyMeasurable,(hasFiniteIntegral_iff_norm r).mpr ?_⟩
    have fin := (dom Set.univ).trans_lt (show (ENNReal.ofReal B • m) Set.univ < ∞ by
      rw [smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
    rwa [weightMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at fin
  refine (mixedDominates_iff_smooth w ν hb).mpr ⟨hi,fun ξ sm nn => ?_⟩
  have ct := a.continuous_test (show a.Twice ξ from fun i => (sm i).of_le (by simp))
  have int : Integrable ξ m := ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have bd := int.smul_measure (ENNReal.ofReal_ne_top (r := B))
  have le := integral_mono_measure dom (ae_of_all _ nn) bd
  rw [integral_smul_measure, ENNReal.toReal_ofReal hb, smul_eq_mul, test ξ sm nn] at le
  exact (weightMeasure_transfer (fun x => abs_nonneg (r x)) hi.abs ct.measurable
    (bd.mono_measure dom)).2.trans_le le

variable {k : a.Potential} {φ : X → ℝ}

include w in
/-- If an auxiliary potential represents an actual metric, the
distribution in (5.13a) is the classical trace in the moving volume. -/
theorem mixed_trace_identity (rep : b.Represents k φ) (ξ : a.Test) :
    (∫ x, ξ.val x * Wedge.trace (b.frame g.val x).w ∂μ) +
      distributionL ν g (b.testL2 ν ⟨φ,rep.twice⟩) ξ =
      ∫ x, ξ.val x * Wedge.trace (k.frame g.val x).w ∂μ := by
  have ct := a.continuous_val ξ
  have int {y : X → ℝ} (hy : Continuous y) : Integrable y μ :=
    hy.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  erw [(TestedLaplacian.classical w ν g ⟨φ,rep.twice⟩).distribution w ν,
    ← integral_add (int (ct.mul (b.continuous_trace_frame g.val)))
      (int (ct.mul (g.val.continuous_laplacian rep.twice)))]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only [Pi.mul_apply]
  rw [← mul_add,rep.laplacian_along,k.frame_T_re,b.frame_T_re,add_sub_cancel]

include w in
/-- For a classical Kähler potential the mixed measure is obtained by
multiplying the moving probability by the relative trace. -/
theorem IsMixedMeasure.classical (rep : b.Represents k φ) :
    IsMixedMeasure ν g (b.testL2 ν ⟨φ,rep.twice⟩)
      (weightMeasure μ (fun x => Wedge.trace (k.frame g.val x).w)) := by
  intro ξ sm _
  have ht : a.Twice ξ := fun i => (sm i).of_le (by simp)
  have id := mixed_trace_identity (g := g) w ν rep ⟨ξ,ht⟩
  rw [distributionL_moving w ν] at id
  have pos (x : X) : 0 ≤ Wedge.trace (k.frame g.val x).w :=
    Finset.sum_nonneg fun i _ => (k.frame g.val x).w_nonneg i
  rw [weightMeasure,integral_withDensity_eq_integral_toReal_smul
    (k.continuous_trace_frame g.val).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pos _),smul_eq_mul,mul_comm (Wedge.trace _)]
  exact id.symm

include w in
theorem MixedDominates.of_trace (rep : b.Represents k φ) (meas : AEMeasurable r μ)
    (dom : ∀ᵐ x ∂μ, |r x| ≤ B * Wedge.trace (k.frame g.val x).w) :
    MixedDominates ν g (b.testL2 ν ⟨φ,rep.twice⟩) B r := by
  have int {y : X → ℝ} (hy : Continuous y) : Integrable y μ :=
    hy.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi := ((int (k.continuous_trace_frame g.val)).const_mul B).mono'
    meas.aestronglyMeasurable dom
  refine ⟨hi,fun ξ pos => ?_⟩
  rw [mixed_trace_identity w ν rep,← integral_const_mul]
  have ct := a.continuous_val ξ
  obtain ⟨C,cap⟩ := (HasCompactSupport.of_compactSpace ξ.val).exists_bound_of_continuous ct
  apply integral_mono_ae (hi.abs.bdd_mul ct.aestronglyMeasurable (ae_of_all _ cap))
    ((int (ct.mul (k.continuous_trace_frame g.val))).const_mul B)
  filter_upwards [dom] with x h
  exact (mul_le_mul_of_nonneg_left h (pos x)).trans_eq (mul_left_comm _ _ _)

local notation "n" => Fintype.card ι

omit [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X] in
/-- Pointwise form of (5.17) on the positive definite branch.
AM–GM on the relative eigenvalues supplies the sharp factor 1/n.
No division by B is used, so the zero-source case is included. -/
theorem trace_of_auxiliary {Λ : ℝ} (hn : 0 < n) (hb : 0 ≤ B) {x : X}
    (rho : Real.exp (b.ratio g.val x) ≤ Λ)
    (dom : |r x| ^ n ≤ B ^ n * Real.exp (b.ratio k x)) :
    |r x| ≤ Λ ^ (n : ℝ)⁻¹ * B / n * Wedge.trace (k.frame g.val x).w := by
  have dim : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := (Real.exp_pos _).trans_le rho
  apply le_trans _ (mul_le_mul_of_nonneg_left (k.frame_trace_lower g.val hn x)
    (show 0 ≤ Λ ^ (n : ℝ)⁻¹ * B / n by positivity))
  rw [← mul_assoc,div_mul_cancel₀ _ dim.ne']
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [mul_pow,mul_pow,Real.rpow_inv_natCast_pow hl.le hn.ne',← Real.exp_natCast_mul,
    mul_div_cancel₀ _ dim.ne',mul_right_comm, mul_comm _ (B ^ n)]
  apply dom.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb _)
  apply le_trans _ (mul_le_mul_of_nonneg_right rho (Real.exp_pos _).le)
  rw [← Real.exp_add,b.ratio_add k g.val,add_neg_cancel_right]

include w in
/-- Corollary 1.8(i) for an auxiliary potential representing a Kähler
metric. The input is precisely the inequality of measures (1.9)
in probability units. No smoothness assumption on r is made. -/
theorem MixedDominates.of_auxiliary {Λ : ℝ} (hn : 0 < n) (hb : 0 ≤ B)
    (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ)
    (rep : b.Represents k φ) (meas : AEMeasurable r (b.probability ν))
    (dom : weightMeasure (b.probability ν) (fun x => |r x| ^ n) ≤
      ENNReal.ofReal (B ^ n) • k.probability ν) :
    MixedDominates ν g (b.testL2 ν ⟨φ,rep.twice⟩) (Λ ^ (n : ℝ)⁻¹ * B / n) r := by
  have cap : ∀ᵐ x ∂b.probability ν, |r x| ^ n ≤ B ^ n * Real.exp (b.ratio k x) := by
    rw [weightMeasure,rep.probability_ratio w ν,← withDensity_smul' _ _ ENNReal.ofReal_ne_top] at dom
    have le := ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
      ((meas.norm.pow_const n).ennreal_ofReal)
      (g := ENNReal.ofReal (B ^ n) • (fun x => ENNReal.ofReal (Real.exp (b.ratio k x))))
      (fun s hs _ => by
        rw [← withDensity_apply _ hs, ← withDensity_apply _ hs]
        exact dom s)
    filter_upwards [le] with x h
    rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul (pow_nonneg hb _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  apply MixedDominates.of_trace w ν rep
  · rw [← b.energy_volume w ν g, MovingSlice.volume]
    exact meas.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [← b.energy_volume w ν g,MovingSlice.ae_volume_iff]
  exact cap.mono fun x h => trace_of_auxiliary hn hb (rho x) h

include w in
/-- Conversion of the first inequality in (5.17) to the mixed
measure hypothesis. The input m has normalization n ωψ ∧ ω^(n−1).
For bounded singular potentials in dimension at least two, deriving
the displayed weighted inequality from (1.9) is a separate step. -/
theorem MixedDominates.of_mixed_lower {Λ : ℝ} (hb : 0 ≤ B)
    (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ)
    (m : Measure X) (hn : 0 < Fintype.card ι)
    (test : IsMixedMeasure ν g ψ m)
    (meas : AEMeasurable r (b.probability ν))
    (dom : weightMeasure (b.probability ν)
      (fun x => |r x| * Real.exp ((1 - (n : ℝ)⁻¹) * b.ratio g.val x)) ≤
        ENNReal.ofReal (B / n) • m) :
    MixedDominates ν g ψ (Λ ^ (n : ℝ)⁻¹ * B / n) r := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hl := (Real.exp_pos _).trans_le (rho x₀)
  let d := Λ ^ (n : ℝ)⁻¹
  have hd : 0 ≤ d := Real.rpow_nonneg hl.le _
  apply MixedDominates.of_measure w ν (by positivity) m hn test
  · rw [← b.energy_volume w ν g,MovingSlice.volume]
    exact meas.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [mul_div_assoc, ENNReal.ofReal_mul hd, ← smul_smul]
  let M := weightMeasure (b.probability ν)
    (fun x => |r x| * Real.exp ((1 - (n : ℝ)⁻¹) * b.ratio g.val x))
  apply le_trans (b := ENNReal.ofReal d • M)
  · erw [← b.energy_volume w ν g,MovingSlice.volume,weightMeasure,
      ← withDensity_mul₀ (b.continuous_ratio g.val).rexp.measurable.ennreal_ofReal.aemeasurable
        meas.norm.ennreal_ofReal]
    unfold M weightMeasure
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_mono
    refine ae_of_all _ fun x => ?_
    simp only [Real.norm_eq_abs,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul hd]
    apply ENNReal.ofReal_le_ofReal
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Real.exp_pos _).le
      (rho x) (show 0 ≤ (n : ℝ)⁻¹ by positivity)) (by positivity))
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
      mul_left_comm _ |r x|, ← Real.exp_add,
      show b.ratio g.val x * (n : ℝ)⁻¹ + (1 - (n : ℝ)⁻¹) * b.ratio g.val x =
        b.ratio g.val x by ring, mul_comm]
  · exact Measure.le_iff'.mpr fun s => mul_le_mul_of_nonneg_left (dom s) bot_le

include w in
/-- On a curve the auxiliary measure in (1.9) is already the mixed
measure. The potential needs only an L² representative satisfying
the distributional equation. -/
theorem MixedDominates.of_curve {Λ : ℝ} (one : n = 1) (hb : 0 ≤ B)
    (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ)
    (m : Measure X)
    (test : ∀ ξ : X → ℝ, a.SmoothScalar ξ → (∀ x, 0 ≤ ξ x) →
      (∫ x, ξ x ∂m) = (∫ x, ξ x ∂b.probability ν) +
        ∫ x, ψ x * b.laplacian ξ x ∂b.probability ν)
    (meas : AEMeasurable r (b.probability ν))
    (dom : weightMeasure (b.probability ν) (fun x => |r x|) ≤ ENNReal.ofReal B • m) :
    MixedDominates ν g ψ (Λ * B) r := by
  have eq : Λ ^ (n : ℝ)⁻¹ * B / n = Λ * B := by simp only [one,Nat.cast_one, inv_one,
    Real.rpow_one,div_one]
  rw [← eq]
  apply MixedDominates.of_mixed_lower w ν hb rho m (by rw [one]; exact Nat.one_pos) _ meas
  · simpa only [one,Nat.cast_one,inv_one,sub_self,zero_mul,Real.exp_zero,mul_one,div_one]
      using dom
  intro ξ sm pos
  have ht : a.Twice ξ := fun i => (sm i).of_le (by simp)
  rw [test ξ sm pos, ← b.energy_volume w ν g,
    MovingSlice.integral_volume, MovingSlice.integral_volume]
  congr 1
  · apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change ξ x = Real.exp (b.ratio g.val x) * (ξ x * Wedge.trace (b.frame g.val x).w)
    rw [mul_left_comm,TraceOne.source_eq_one _ _ one,mul_one]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change ψ x * b.laplacian ξ x = Real.exp (b.ratio g.val x) * (ψ x * g.val.laplacian ξ x)
  rw [mul_left_comm _ (ψ x),TraceOne.laplacian _ _ one ht]

end LCMA
