module

public import Kahler.SmoothObstacle
public import Kahler.TestLpDensity
public import Kahler.L2PositiveCone
import Mathlib.Tactic.Linarith

/-! # Testing essential bounds against smooth probability densities

The positive cone in L² is closed. Approximating its elements by squares
of smooth functions avoids pointwise differentiation of integrals and does
not require a choice of representative for the function being tested.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [MetricSpace X] [MeasurableSpace X]
    (a : ComplexCover ι κ X) (μ : Measure X)

@[ext] structure SmoothProbability where
  val : C(X, ℝ)
  smooth : a.SmoothScalar val
  nonneg : ∀ x, 0 ≤ val x
  mass : (∫ x, val x ∂μ) = 1

namespace SmoothProbability
variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]
local notation "H" => Lp ℝ 2 μ
local notation "J" => ContinuousMap.toLp 2 μ ℝ

def unit : SmoothProbability a μ :=
  ⟨ContinuousMap.const X 1, fun _ => contDiffOn_const, fun _ => zero_le_one, by simp⟩

variable {a μ}
def vector (q : SmoothProbability a μ) : H := J q.val

def avg (q : SmoothProbability a μ) (u : H) : ℝ := ⟪q.vector, u⟫

theorem vector_ae (q : SmoothProbability a μ) : ⇑q.vector =ᵐ[μ] q.val :=
  ContinuousMap.coeFn_toLp μ q.val

theorem avg_eq (q : SmoothProbability a μ) (u : H) :
    q.avg u = ∫ x, u x * q.val x ∂μ := by
  rw [avg, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [q.vector_ae] with x e
  rw [Real.inner_apply,e,mul_comm]

theorem avg_const (q : SmoothProbability a μ) (r : ℝ) :
    q.avg (J (ContinuousMap.const X r)) = r := by
  rw [avg_eq]
  refine Eq.trans (integral_congr_ae ?_) (show (∫ x, r * q.val x ∂μ) = r by
    rw [integral_const_mul,q.mass,mul_one])
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (ContinuousMap.const X r)]
    with x e
  rw [e]
  rfl

theorem avg_nonneg (q : SmoothProbability a μ) {u : H} (hu : 0 ≤ u) : 0 ≤ q.avg u := by
  apply (Kahler.l2_nonneg_iff_inner_nonneg u).mp hu
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [q.vector_ae] with x hx
  exact (q.nonneg x).trans_eq hx.symm

variable (a) in
theorem detects {u : H} (h : ∀ q : SmoothProbability a μ, 0 ≤ q.avg u) : 0 ≤ u := by
  have dense : DenseRange (fun v : {f : C(X,ℝ) // a.SmoothScalar f} => v.val) := by
    refine Metric.denseRange_iff.mpr fun f ε he => ?_
    obtain ⟨g,hg,near⟩ := a.approximate_smooth_scalar f.continuous (half_pos he)
    have cont : Continuous g := a.continuous_test fun i => (hg i).of_le (by simp)
    refine ⟨⟨⟨g,cont⟩,hg⟩,lt_of_le_of_lt ?_ (half_lt_self he)⟩
    rw [dist_comm]
    exact (ContinuousMap.dist_le (half_pos he).le).mpr fun x => by
      rw [Real.dist_eq]
      exact (near x).le
  apply (Kahler.l2_nonneg_iff_inner_nonneg u).mpr
  intro z hz
  refine a.induction_nonneg_test4ToLp μ (by simp)
    (P := fun y => 0 ≤ ⟪y,u⟫) (isClosed_le continuous_const
      (continuous_id.inner continuous_const)) ?_ hz
  intro g hg
  let y : C(X,ℝ) := ⟨fun x => Real.sqrt (g.val x), (a.continuous_test4 g).sqrt⟩
  have sq : a.test4ToContinuousMap g = y ^ 2 := by
    ext x
    exact (Real.sq_sqrt (hg x)).symm
  change 0 ≤ ⟪J (a.test4ToContinuousMap g),u⟫
  rw [sq]
  refine dense.induction_on (p := fun v => 0 ≤ ⟪J (v ^ 2),u⟫) y
    (isClosed_le continuous_const (((J).continuous.comp (continuous_id.pow 2)).inner
      continuous_const)) ?_
  rintro ⟨v,hv⟩
  let f := v ^ 2
  have nn : ∀ x, 0 ≤ f x := fun x => sq_nonneg (v x)
  let m := ∫ x, f x ∂μ
  rcases (integral_nonneg nn : 0 ≤ m).eq_or_lt with zero|pos
  · have ae := (integral_eq_zero_iff_of_nonneg nn
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
      zero.symm
    have vanish : J f = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr
      ((ContinuousMap.coeFn_toLp μ f).trans ae)
    change 0 ≤ ⟪J f,u⟫
    rw [vanish,inner_zero_left]
  · let q : SmoothProbability a μ :=
      ⟨m⁻¹ • f,fun i => contDiffOn_const.mul ((hv i).pow 2),
        fun x => mul_nonneg (inv_pos.mpr pos).le (nn x), by
          change (∫ x, m⁻¹ * f x ∂μ) = 1
          rw [integral_const_mul]
          exact inv_mul_cancel₀ pos.ne'⟩
    have le := h q
    change 0 ≤ ⟪J (m⁻¹ • f),u⟫ at le
    rw [map_smul,real_inner_smul_left] at le
    exact nonneg_of_mul_nonneg_right le (inv_pos.mpr pos)

variable (a) in
theorem order_iff {u v : H} :
    u ≤ v ↔ ∀ q : SmoothProbability a μ, q.avg u ≤ q.avg v := by
  rw [← sub_nonneg]
  constructor
  · intro le q
    have nn := q.avg_nonneg le
    rwa [avg,inner_sub_right,sub_nonneg] at nn
  · intro le
    exact detects a fun q => by rw [avg,inner_sub_right,sub_nonneg]; exact le q

theorem abs_avg_le (q : SmoothProbability a μ) {u : H} {r : ℝ}
    (bound : ∀ᵐ x ∂μ, |u x| ≤ r) : |q.avg u| ≤ r := by
  rw [q.avg_eq, ← Real.norm_eq_abs]
  have hi := q.val.continuous.integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  refine le_trans (norm_integral_le_of_norm_le (hi.const_mul r) ?_) ?_
  · filter_upwards [bound] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (q.nonneg x)]
    exact mul_le_mul_of_nonneg_right hx (q.nonneg x)
  · rw [integral_const_mul,q.mass,mul_one]

variable (a) in
theorem ae_bound_of_avg {u : H} {r : ℝ}
    (bound : ∀ q : SmoothProbability a μ, |q.avg u| ≤ r) :
    ∀ᵐ x ∂μ, |u x| ≤ r := by
  have lo : J (ContinuousMap.const X (-r)) ≤ u :=
    (order_iff a).mpr fun q => by rw [avg_const]; exact (abs_le.mp (bound q)).1
  have hi : u ≤ J (ContinuousMap.const X r) :=
    (order_iff a).mpr fun q => by rw [avg_const]; exact (abs_le.mp (bound q)).2
  filter_upwards [(Lp.coeFn_le _ _).mpr lo,(Lp.coeFn_le _ _).mpr hi,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (ContinuousMap.const X (-r)),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (ContinuousMap.const X r)] with x l h e d
  exact abs_le.mpr ⟨e.symm.trans_le l,h.trans_eq d⟩

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem ae_cap (u : H) {r : ℝ} (hr : 0 ≤ r) :
    eLpNorm ⇑u ∞ μ ≤ ENNReal.ofReal r ↔ ∀ᵐ x ∂μ, |u x| ≤ r := by
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine ⟨fun le => ?_,fun h => eLpNormEssSup_le_of_ae_bound (C := r) h⟩
  filter_upwards [ae_le_eLpNormEssSup (f := ⇑u) (μ := μ)] with x hx
  have he := hx.trans le
  rwa [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_le_ofReal_iff hr] at he

variable (a) in
/-- The supremum is taken in the extended reals so the identity also
applies to an unbounded weak solution. -/
theorem envelope (u : H) :
    (⨆ q : SmoothProbability a μ, ENNReal.ofReal |q.avg u|) = eLpNorm ⇑u ∞ μ := by
  apply le_antisymm
  · by_cases h : eLpNorm ⇑u ∞ μ = ∞
    · rw [h]; exact le_top
    rw [← ENNReal.ofReal_toReal h]
    exact iSup_le fun q => ENNReal.ofReal_le_ofReal (q.abs_avg_le
      ((ae_cap u ENNReal.toReal_nonneg).mp (ENNReal.ofReal_toReal h).symm.le))
  · set s := ⨆ q : SmoothProbability a μ, ENNReal.ofReal |q.avg u|
    by_cases h : s = ∞
    · rw [h]; exact le_top
    refine le_trans ((ae_cap u ENNReal.toReal_nonneg).mpr (ae_bound_of_avg a ?_))
      (ENNReal.ofReal_toReal h).le
    intro q
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h]
    exact le_iSup (fun q : SmoothProbability a μ => ENNReal.ofReal |q.avg u|) q

/-- The length of the smallest essential interval, with value ∞ when
no finite interval contains the representative almost everywhere. -/
def essentialOscillation (u : H) : ℝ≥0∞ :=
  ⨅ (l : ℝ) (r : ℝ), ⨅ _ : ∀ᵐ x ∂μ, l ≤ u x ∧ u x ≤ r, ENNReal.ofReal (r-l)

theorem avg_interval {u : H} {l r : ℝ} :
    (∀ᵐ x ∂μ, l ≤ u x ∧ u x ≤ r) ↔ ∀ q : SmoothProbability a μ, l ≤ q.avg u ∧ q.avg u ≤ r := by
  have e (s : ℝ) := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (ContinuousMap.const X s)
  constructor
  · intro h q
    have lo : J (ContinuousMap.const X l) ≤ u := by
      apply (Lp.coeFn_le _ _).mp
      filter_upwards [h,e l] with x hx eq
      exact eq.trans_le hx.1
    have hi : u ≤ J (ContinuousMap.const X r) := by
      apply (Lp.coeFn_le _ _).mp
      filter_upwards [h,e r] with x hx eq
      exact hx.2.trans_eq eq.symm
    simpa only [avg_const] using And.intro ((order_iff a).mp lo q) ((order_iff a).mp hi q)
  · intro h
    have lo : J (ContinuousMap.const X l) ≤ u :=
      (order_iff a).mpr fun q => by rw [avg_const]; exact (h q).1
    have hi : u ≤ J (ContinuousMap.const X r) :=
      (order_iff a).mpr fun q => by rw [avg_const]; exact (h q).2
    filter_upwards [(Lp.coeFn_le _ _).mpr lo,(Lp.coeFn_le _ _).mpr hi,e l,e r] with x lh rh el er
    exact ⟨el.symm.trans_le lh,rh.trans_eq er⟩

variable (a) in
theorem oscillation (u : H) :
    (⨆ (q : SmoothProbability a μ) (r : SmoothProbability a μ), ENNReal.ofReal |q.avg u - r.avg u|) =
      essentialOscillation u := by
  let f := fun q : SmoothProbability a μ => q.avg u
  apply le_antisymm
  · refine le_iInf fun l => le_iInf fun r => le_iInf fun h => iSup_le fun v => iSup_le fun w => ?_
    have V := avg_interval.mp h v
    have W := avg_interval.mp h w
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr
      ⟨sub_le_sub V.2 W.1,sub_le_sub W.2 V.1⟩)
  set s := ⨆ (q : SmoothProbability a μ) (r : SmoothProbability a μ), ENNReal.ofReal |q.avg u - r.avg u|
  by_cases inf : s = ∞
  · rw [inf]; exact le_top
  have bound (q r : SmoothProbability a μ) : f q ≤ f r + s.toReal := by
    have h : ENNReal.ofReal |f q - f r| ≤ s :=
      le_iSup_of_le q (le_iSup (fun r => ENNReal.ofReal |f q - f r|) r)
    rw [← ENNReal.ofReal_toReal inf] at h
    exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans
      ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h)))
  let M := ⨆ q, f q
  have : Nonempty (SmoothProbability a μ) := ⟨unit a μ⟩
  have cap : BddAbove (Set.range f) := ⟨f (unit a μ) + s.toReal,
    by rintro _ ⟨q,rfl⟩; exact bound q _⟩
  have h : ∀ᵐ x ∂μ, M - s.toReal ≤ u x ∧ u x ≤ M :=
    (avg_interval (a := a)).mpr fun q =>
      ⟨sub_le_iff_le_add.mpr (ciSup_le fun r => bound r q),le_ciSup cap q⟩
  refine iInf_le_of_le (M-s.toReal) (iInf_le_of_le M (iInf_le_of_le h ?_))
  rw [sub_sub_cancel,ENNReal.ofReal_toReal inf]

end SmoothProbability
end Kahler.ComplexCover
