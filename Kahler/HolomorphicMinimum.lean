module

public import Kahler.HolomorphicInterior
public import Kahler.HolomorphicCompact
public import Kahler.HolomorphicLimit
public import Kahler.IntegralMinimum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Attainment of weighted holomorphic point minima

The sublevel sets are precompact for locally uniform convergence. This
works below exponent one as well, without a normed space of competitors.
The weight need only be integrable and bounded away from zero.
-/

@[expose] public section
namespace Kahler
open MeasureTheory Metric Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {U : Set E} {w : E → ℝ} {b c : ℝ} {q : E}

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E] [BorelSpace E] in
private theorem unit_volume_pos (ν : Measure E) [ν.IsAddHaarMeasure] :
    0 < ν.real (ball (0 : E) 1) := by
  let := FiniteDimensional.proper ℝ E
  exact ENNReal.toReal_pos (measure_ball_pos ν _ one_pos).ne' measure_ball_lt_top.ne

/-- Compactness of a holomorphic sequence with locally bounded Lᵇ mass.
On each neighborhood the weight and the bound can be chosen anew. -/
theorem holomorphic_subseq_of_mass (ν : Measure E) [ν.IsAddHaarMeasure]
    (op : IsOpen U) (hb : 0 < b) {u : ℕ → E → ℂ}
    (reg : ∀ n x, x ∈ U → ContDiffAt ℂ 2 (u n) x)
    (mass : ∀ x ∈ U, ∃ V ∈ 𝓝 x, V ⊆ U ∧ MeasurableSet V ∧
      ∃ (w : E → ℝ) (c C : ℝ), 0 < c ∧ (∀ y ∈ V, c ≤ w y) ∧ ∀ n,
        IntegrableOn (fun y => ‖u n y‖ ^ b * w y) V ν ∧
        (∫ y in V, ‖u n y‖ ^ b * w y ∂ν) ≤ C) :
    ∃ g : E → ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n => u (φ n)) g atTop U := by
  apply holomorphic_subseq op reg
  intro x hx
  obtain ⟨V,hV,sub,mV,W,a,C,ha,hw,hC⟩ := mass x hx
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp hV
  let d := Module.finrank ℝ E
  let D := ν.real (ball (0 : E) 1) * (a * (r/2)^d)
  have hv := unit_volume_pos ν
  have hD : 0 < D := by unfold D; positivity
  refine ⟨r/2,(interiorFactor d b * C / D) ^ b⁻¹,half_pos hr,?_⟩
  intro n y hy
  have small : closedBall y (r/2) ⊆ V :=
    (closedBall_subset_ball' (by linarith [mem_ball.mp hy] : r/2 + dist y x < r)).trans inc
  have est := holomorphic_interior ν mV hb ha hw (half_pos hr) small
    (fun z hz => (reg n z (sub hz)).differentiableAt (by decide)) (hC n).1
  have bnd : ‖u n y‖ ^ b ≤ interiorFactor d b * C / D := by
    rw [le_div_iff₀ hD,mul_comm]
    refine le_trans ?_ (est.trans (mul_le_mul_of_nonneg_left (hC n).2 (interiorFactor_pos d b).le))
    unfold D d
    simp only [mul_assoc,le_refl]
  exact (Real.rpow_rpow_inv (norm_nonneg _) hb.ne').symm.trans_le
    (Real.rpow_le_rpow (by positivity) bnd (inv_pos.mpr hb).le)

/-- The weighted point minimum on an open domain, including strict
positivity at the minimizer. The mass bound is only for this fixed weight. -/
theorem exists_holomorphic_minimum (ν : Measure E) [ν.IsAddHaarMeasure]
    (op : IsOpen U) (hq : q ∈ U) (hb : 0 < b) (hc : 0 < c) (hw : ∀ y ∈ U, c ≤ w y)
    (hi : IntegrableOn w U ν) :
    ∃ f : E → ℂ, (∀ x ∈ U, ContDiffAt ℂ 2 f x) ∧ f q = 1 ∧
      0 < (∫ x in U, ‖f x‖ ^ b * w x ∂ν) ∧
      ∀ g : E → ℂ, (∀ x ∈ U, ContDiffAt ℂ 2 g x) → g q = 1 →
        IntegrableOn (fun x => ‖g x‖ ^ b * w x) U ν →
        (∫ x in U, ‖f x‖ ^ b * w x ∂ν) ≤ ∫ x in U, ‖g x‖ ^ b * w x ∂ν := by
  let S := {f : E → ℂ | (∀ x ∈ U, ContDiffAt ℂ 2 f x) ∧ f q = 1}
  let F (f : E → ℂ) (x : E) := ‖f x‖ ^ b * w x
  have nn (f) (_ : f ∈ S) : 0 ≤ᵐ[ν.restrict U] F f := by
    filter_upwards [ae_restrict_mem op.measurableSet] with y hy
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hc.le.trans (hw y hy))
  have seed : ∃ f ∈ S, Integrable (F f) (ν.restrict U) := by
    refine ⟨fun _ => 1,⟨fun _ _ => contDiffAt_const,rfl⟩,?_⟩
    simpa [F,IntegrableOn] using hi
  have seq (u : ℕ → E → ℂ) (mem : ∀ n, u n ∈ S)
      (integ : ∀ n, Integrable (F (u n)) (ν.restrict U))
      (bd : ∃ C : ℝ, ∀ n, (∫ x in U, F (u n) x ∂ν) ≤ C) :
      ∃ f ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ x ∂ν.restrict U, Tendsto (fun n => F (u (φ n)) x) atTop (𝓝 (F f x)) := by
    obtain ⟨C,hC⟩ := bd
    obtain ⟨f,φ,mono,conv⟩ := holomorphic_subseq_of_mass ν op hb
      (fun n => (mem n).1) (fun x hx =>
        ⟨U,op.mem_nhds hx,Subset.rfl,op.measurableSet,w,c,C,hc,hw,fun n => ⟨integ n,hC n⟩⟩)
    have val : f q = 1 := tendsto_nhds_unique (conv.tendsto_at hq)
      (tendsto_const_nhds.congr (fun n => (mem (φ n)).2.symm))
    refine ⟨f,⟨holomorphic_limit op (fun n => (mem (φ n)).1) conv,val⟩,φ,mono,?_⟩
    filter_upwards [ae_restrict_mem op.measurableSet] with y hy
    exact ((conv.tendsto_at hy).norm.rpow_const (Or.inr hb.le)).mul_const (w y)
  obtain ⟨f,⟨reg,val⟩,int,least⟩ := exists_integral_minimum (ν.restrict U) F S nn seed seq
  refine ⟨f,reg,val,?_,fun g dg v => least g ⟨dg,v⟩⟩
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hq)
  have est := holomorphic_interior ν op.measurableSet hb hc hw hr sub
    (fun z hz => (reg z hz).differentiableAt (by decide)) int
  rw [val,norm_one,Real.one_rpow,mul_one] at est
  have hv := unit_volume_pos ν
  exact (mul_pos_iff_of_pos_left (interiorFactor_pos _ b)).mp (lt_of_lt_of_le (by positivity) est)

end Kahler
