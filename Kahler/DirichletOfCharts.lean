module

public import Kahler.ChartDirichletFlux
public import Kahler.PartitionPairing
public import Kahler.ChartW12Global
public import Kahler.WeakFlux
public import Kahler.EnergyRange
import Kahler.VolumeUnits
import Mathlib.Tactic.Ring

/-! # From distributional chart derivatives to the Dirichlet completion

The test bound is geometric and does not require solving any equation.
Only identification of an ambient L² vector with its energy representative
uses density of the range of the unit shift.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set ComplexCoordinates RealFlux
open scoped RealInnerProductSpace

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M] [Fintype κ]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  {a : ComplexCover ι κ M} (b : a.Potential) (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (g : b.SameClass)
local notation "core" => b.dirichletCore w ν g

variable {f : M → ℝ}

theorem memLp_volume_of_chartW12 (h : a.ChartW12 ν f) : MemLp f 2 (b.volume ν) := by
  rw [← b.inVolumeUnits_probability ν]
  exact (b.memLp_of_chartW12 ν h).smul_measure ENNReal.ofReal_ne_top

/-- One constant per chart, independent of the test. Only the cutoff
is extended by zero, never the function or its differential. -/
theorem chart_laplacian_pairing_bound (h : a.ChartW12 ν f) (i : κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : a.Test,
      |∫ x, f x * w.w i x * g.val.laplacian ξ.val x ∂g.val.volume ν| ≤
        C * ‖(core).ofTest ξ‖ := by
  obtain ⟨U,op,inc,sub,hd⟩ := w.chartWeight_region i
  have inside := subset_closure.trans sub
  obtain ⟨C,hC,cap⟩ := (h i U op hd sub).div_bound op (w.chartWeight_smooth i)
    (w.chartWeight_support i).1 inc (dirs X Y) (g.val.laplaceFlux i)
    (fun ξ => ‖(core).ofTest ξ‖)
    (fun ξ k => (g.val.laplaceFlux_smooth i ξ k).mono inside)
    (b.laplaceFlux_bound w ν g i op hd sub)
  refine ⟨C,hC,fun ξ => ?_⟩
  rw [g.val.integral_chartWeight w i ν inc inside
    (g.val.memLp_volume_of_chartW12 ν h).aestronglyMeasurable
    (g.val.continuous_laplacian ξ.property).aestronglyMeasurable]
  apply le_trans _ (cap ξ)
  refine le_of_eq (congrArg abs (setIntegral_congr_fun op.measurableSet fun y hy => ?_))
  rw [g.val.laplaceFlux_div i ξ (inside hy)]

theorem laplacian_pairing_bound (h : a.ChartW12 ν f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : a.Test,
      |∫ x, f x * g.val.laplacian ξ.val x ∂g.val.volume ν| ≤ C * ‖(core).ofTest ξ‖ := by
  let := g.val.volume_finite ν
  exact w.pairing_bound (g.val.memLp_volume_of_chartW12 ν h)
    (fun ξ : a.Test => g.val.laplacian ξ.val) (fun ξ => ‖(core).ofTest ξ‖)
    (fun ξ => g.val.continuous_laplacian ξ.property) (b.chart_laplacian_pairing_bound w ν g h)

local notation "H" => Lp ℝ 2 (b.probability ν)

include w in
theorem lcmaL2_inner_eq_integral (u : H) (ξ : a.Test) :
    ⟪b.lcmaL2 g.val ν ξ,u⟫ = ∫ x, u x * g.val.laplacian ξ.val x ∂g.val.probability ν := by
  obtain ⟨_,rep⟩ := g.property
  rw [L2.inner_def, rep.probability_ratio w ν, integral_exp_density (b.continuous_ratio g.val)]
  apply integral_congr_ae
  filter_upwards [b.lcmaL2_ae g.val ν ξ] with x hx
  rw [Real.inner_apply,hx]
  ring

theorem dirichlet_pairing_bound (u : H) (h : a.ChartW12 ν u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : a.Test, |⟪(core).D ξ,u⟫| ≤ C * ‖(core).ofTest ξ‖ := by
  obtain ⟨C,hC,cap⟩ := b.laplacian_pairing_bound w ν g h
  let m := ((g.val.volume ν univ)⁻¹).toReal
  have nm : 0 ≤ m := ENNReal.toReal_nonneg
  refine ⟨‖u‖ + m * C,add_nonneg (norm_nonneg _) (mul_nonneg nm hC),fun ξ => ?_⟩
  change |⟪b.shiftedL2 g.val ν 1 ξ,u⟫| ≤ _
  rw [shiftedL2_apply,one_smul,inner_sub_left,add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [real_inner_comm u]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (((core).test_bound ξ).trans_eq (one_mul _)) (norm_nonneg _))
  · rw [b.lcmaL2_inner_eq_integral w ν g u ξ,probability,integral_smul_measure,
      smul_eq_mul,abs_mul,abs_of_nonneg nm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (cap ξ) nm

/-- Density is used here, after the chart estimate. -/
theorem mem_energy_iff_chartW12 (dense : DenseRange (core).D) (u : H) :
    u ∈ range (core).inclusion ↔ a.ChartW12 ν u := by
  constructor
  · rintro ⟨v,rfl⟩
    exact b.chartW12_of_energy w ν g v Filter.EventuallyEq.rfl
  · intro h
    exact ((core).mem_range_iff dense u).mpr (b.dirichlet_pairing_bound w ν g u h)

theorem chartW12_congr {f' : M → ℝ} (h : a.ChartW12 ν f)
    (eq : f =ᵐ[b.probability ν] f') : a.ChartW12 ν f' := by
  intro i U op hd sub
  obtain ⟨mf,G,mg,weak⟩ := h i U op hd sub
  have e := b.chart_ae ν i op hd sub eq
  exact ⟨mf.ae_eq e,G,mg,weak.congr e Filter.EventuallyEq.rfl⟩

/-- A function is locally W¹,² in all charts exactly when it represents
one element of the completion. No global L² or measurability premise. -/
theorem chartW12_iff_energy (dense : DenseRange (core).D) (f : M → ℝ) :
    a.ChartW12 ν f ↔ ∃! v : (core).Space,
      (core).inclusion v =ᵐ[b.probability ν] f := by
  constructor
  · intro h
    have m := b.memLp_of_chartW12 ν h
    have hu := b.chartW12_congr ν h m.coeFn_toLp.symm
    obtain ⟨v,hv⟩ := (b.mem_energy_iff_chartW12 w ν g dense _).mpr hu
    have e : (core).inclusion v =ᵐ[b.probability ν] f := hv ▸ m.coeFn_toLp
    exact ⟨v,e,fun z hz => (core).inclusion_injective (Lp.ext (hz.trans e.symm))⟩
  · rintro ⟨v,hv,_⟩
    exact b.chartW12_of_energy w ν g v hv

end Kahler.ComplexCover.Potential
