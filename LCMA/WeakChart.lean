module

public import LCMA.Variational
public import Kahler.EnergyRange
public import Kahler.DirichletRestriction
import Mathlib.Tactic.Ring

/-! # Local Sobolev representatives of LCMA solutions

The dual test bound uses the Hilbert norm of the Dirichlet completion.
Its converse here concerns transposed solutions with this bound. No
density of smooth tests in the distributional chart space is assumed.
-/
@[expose] public section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
local notation "H" => Lp ℝ 2 (b.probability ν)
local notation "core" => b.dirichletCore w ν g
local notation "V" => EnergyCore.Space (core)
local notation "j" => EnergyCore.inclusion (core)
local notation "T" => EnergyCore.ofTest (core)

/-- Test boundedness for an integrable right hand side. The source is
integrated in the moving measure. -/
def EnergySourceBound (g : b.SameClass) (f : X → ℝ) (C : ℝ) : Prop :=
  ∀ ξ : a.Test, |∫ x, ξ.val x * f x ∂g.val.probability ν| ≤ C * ‖(b.dirichletCore w ν g).ofTest ξ‖

theorem VariationalLaplacian.bound {v : V} {f : X → ℝ}
    (h : VariationalLaplacian w ν v f) :
    EnergySourceBound w ν g f ‖shiftedEnergy j 0 v‖ := by
  intro ξ
  have cap := (shiftedEnergy j 0 v).le_opNorm (T ξ)
  rwa [Real.norm_eq_abs,h.2 ξ,abs_neg] at cap

include w in
theorem TestedLaplacian.distribution {u : H} {f : X → ℝ}
    (h : TestedLaplacian ν g u f) (ξ : a.Test) :
    distributionL ν g u ξ = ∫ x, ξ.val x * f x ∂g.val.probability ν := by
  have eq := h.source w ξ
  rw [← b.energy_volume w ν g, MovingSlice.integral_volume]
  apply neg_injective
  rw [eq, ← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp only [Potential.energyFamily]; ring

/-- Only an upper density bound is needed to transport the test norm. -/
theorem testL2_moving_le {M : ℝ} (hM : 0 ≤ M)
    (upper : ∀ x, Real.exp (b.ratio g.val x) ≤ M) (ξ : a.Test) :
    ‖g.val.testL2 ν ξ‖ ≤ Real.sqrt M * ‖T ξ‖ := by
  have cn := (a.continuous_val ξ).pow 2
  have ci : Integrable (fun x => ξ.val x ^ 2) (b.probability ν) :=
    cn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have wi : Integrable (fun x => Real.exp (b.ratio g.val x) * ξ.val x ^ 2) (b.probability ν) :=
    ((b.continuous_ratio g.val).rexp.mul cn).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [g.val.testL2_norm_sq, ← b.energy_volume w ν g, MovingSlice.integral_volume, mul_pow,
    Real.sq_sqrt hM, b.dirichletCore_norm_sq, b.testL2_norm_sq]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (g.val.dirichlet_nonneg ν ξ.val)) hM)
  rw [← integral_const_mul]
  exact integral_mono wi (ci.const_mul M) fun x => mul_le_mul_of_nonneg_right (upper x) (sq_nonneg _)

/-- The source need only be in the moving L² space. M can be fixed for
a whole family before choosing the source. -/
theorem energySourceBound_of_memLp {M : ℝ} (hM : 0 ≤ M)
    (upper : ∀ x, Real.exp (b.ratio g.val x) ≤ M) {f : X → ℝ}
    (hf : MemLp f 2 (g.val.probability ν)) :
    EnergySourceBound w ν g f (Real.sqrt M * ‖hf.toLp f‖) := by
  intro ξ
  have pair : (∫ x, ξ.val x * f x ∂g.val.probability ν) =
      ⟪g.val.testL2 ν ξ,hf.toLp f⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [g.val.testL2_ae ν ξ,hf.coeFn_toLp] with x hx hy
    rw [Real.inner_apply,hx,hy,mul_comm]
  rw [pair,mul_right_comm (Real.sqrt M)]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (testL2_moving_le w ν hM upper ξ) (norm_nonneg _))

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t)

include p in
/-- Riesz representation at unit shift. The L² norm pays for the mass
term only. No reciprocal of a lower density bound enters this estimate. -/
theorem TestedLaplacian.energy_of_bound {u : H} {f : X → ℝ}
    (h : TestedLaplacian ν g u f) {C : ℝ} (hc : 0 ≤ C) (bound : EnergySourceBound w ν g f C) :
    ∃ v : V, j v = u ∧ ‖v‖ ≤ ‖u‖ + C ∧ VariationalLaplacian w ν v f := by
  have dense : DenseRange (core).D := denseRange_shiftedL2 w ν p zero_lt_one
  suffices ∃ v : V, j v = u ∧ ‖v‖ ≤ ‖u‖ + C by
    obtain ⟨v,rfl,cap⟩ := this
    exact ⟨v,rfl,cap,(variationalLaplacian_iff w ν v f).mpr h⟩
  apply ((core).exists_inclusion_norm_le_iff dense u (add_nonneg (norm_nonneg _) hc)).mpr
  intro ξ
  change |⟪b.shiftedL2 g.val ν 1 ξ,u⟫| ≤ _
  rw [b.shiftedL2_apply,one_smul,inner_sub_left,add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [real_inner_comm u]
    apply (abs_real_inner_le_norm _ _).trans
    exact mul_le_mul_of_nonneg_left (((core).test_bound ξ).trans_eq (one_mul _)) (norm_nonneg _)
  · change |distributionL ν g u ξ| ≤ _
    rw [h.distribution w ν ξ]
    exact bound ξ

include p in
theorem TestedLaplacian.energy_iff {u : H} {f : X → ℝ}
    (h : TestedLaplacian ν g u f) :
    u ∈ Set.range j ↔ ∃ C, 0 ≤ C ∧ EnergySourceBound w ν g f C := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,norm_nonneg _,VariationalLaplacian.bound w ν
      ((variationalLaplacian_iff w ν v f).mpr h)⟩
  · rintro ⟨C,hc,bound⟩
    obtain ⟨v,e,_⟩ := h.energy_of_bound w ν p hc bound
    exact ⟨v,e⟩

include p in
theorem TestedLaplacian.chartW12 {u : H} {f : X → ℝ}
    (h : TestedLaplacian ν g u f) {C : ℝ} (hc : 0 ≤ C) (bound : EnergySourceBound w ν g f C) :
    a.ChartW12 ν u := by
  obtain ⟨v,rfl,_⟩ := h.energy_of_bound w ν p hc bound
  exact b.chartW12_of_energy w ν g v Filter.EventuallyEq.rfl

include w p in
/-- For a single slice, compactness supplies the upper density constant.
The conclusion also holds for any representative of u. -/
theorem TestedLaplacian.chartW12_of_memLp {u : H} {f : X → ℝ}
    (h : TestedLaplacian ν g u f) (hf : MemLp f 2 (g.val.probability ν)) :
    a.ChartW12 ν u := by
  obtain ⟨M,cap⟩ := isCompact_univ.exists_bound_of_continuousOn
    (b.continuous_ratio g.val).rexp.continuousOn
  have nn : 0 ≤ max 0 M := le_max_left _ _
  have upper (x) : Real.exp (b.ratio g.val x) ≤ max 0 M :=
    (le_abs_self _).trans ((cap x (Set.mem_univ x)).trans (le_max_right _ _))
  exact h.chartW12 w ν p (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (energySourceBound_of_memLp w ν nn upper hf)

local notation "R" => l2Resolvent w ν p ht

theorem l2Resolvent_chartW12 (f : H) : a.ChartW12 ν (R f) := by
  obtain ⟨v,⟨_,e⟩,_⟩ := variationalResolvent w ν p ht f
  rw [← e]
  exact b.chartW12_of_energy w ν g v Filter.EventuallyEq.rfl

theorem variationalError_chartW12 (u : V) : a.ChartW12 ν (j u - R (j u) : H) := by
  obtain ⟨v,⟨_,e,_⟩,_⟩ := variationalError w ν p ht u
  rw [← e]
  exact b.chartW12_of_energy w ν g v Filter.EventuallyEq.rfl

end LCMA
