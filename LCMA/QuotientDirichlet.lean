module

public import LCMA.QuotientGreen
public import LCMA.QuotientWeak
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The radial chart pairing is the global Dirichlet pairing

Both factors on the left are ordinary constant-direction derivatives on
the quotient. The identity holds in every real orthonormal basis.
-/
@[expose] public section
noncomputable section
namespace LCMA.SmallQuotientBall
open MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {Γ : AddSubgroup E} [IsClosed (Γ : Set E)] [MeasurableSpace (E ⧸ Γ)] [BorelSpace (E ⧸ Γ)]
  [CompactSpace (E ⧸ Γ)] (ν : Measure E) [ν.IsAddHaarMeasure]
  {μ : Measure (E ⧸ Γ)} [μ.IsAddHaarMeasure] {R : ℝ}
  {p g : ℝ → ℝ} {ι : Type*} [Fintype ι]

local notation "q" => QuotientAddGroup.mk' Γ
local notation "B" => ball (0 : E ⧸ Γ) R

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
private theorem resolve (b : OrthonormalBasis ι ℝ E) (y : E) (T : E →L[ℝ] ℝ) (c : ℝ) :
    (∑ i, c * (⟪y,b i⟫ / ‖y‖) * T (b i)) = c * T (‖y‖⁻¹ • y) := by
  have eq := congrArg T (b.sum_repr' y)
  simp only [map_sum,map_smul,smul_eq_mul] at eq
  rw [map_smul,smul_eq_mul,← eq,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [real_inner_comm]
  ring

theorem directional_pairing (hc : Chart Γ R) (hr : 0 < R)
    (dp : ∀ s ∈ Ioc 0 R, HasDerivAt p (g s) s) (zero : g R = 0)
    (b : OrthonormalBasis ι ℝ E) (c : ℝ)
    {ξ : E ⧸ Γ → ℝ} (sm : ContDiff ℝ 1 (ξ ∘ q)) :
    let u := fun z : E ⧸ Γ => p (min ‖z‖ R) - c
    (∫ x, ∑ i, directional u (b i) x * directional ξ (b i) x ∂μ) =
      dirichlet Γ ν μ R g ξ := by
  intro u
  let f := fun x => ∑ i, directional u (b i) x * directional ξ (b i) x
  have me : Measurable u := measurable_clipped hr dp c
  have mf : Measurable f := by
    refine Finset.measurable_fun_sum _ ?_
    intro i _
    exact (measurable_directional me (v := b i)
      (fun _ h => (clipped_bound hc hr dp zero (b i) c h).1)).mul
      (directional_continuous sm (b i)).measurable
  have eq : f = (B).indicator f := by
    ext x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx]
    have ne : x ≠ 0 := fun h => hx (by rw [h]; exact mem_ball_self hr)
    refine Finset.sum_eq_zero ?_
    intro i _
    have a := (clipped_bound hc hr dp zero (b i) c ne).2
    rw [indicator_of_notMem hx,zero_mul,norm_zero] at a
    exact mul_eq_zero_of_left (norm_le_zero_iff.mp a) _
  have hq : Measurable q := QuotientAddGroup.continuous_mk.measurable
  change (∫ x, f x ∂μ) = _
  unfold dirichlet
  rw [eq,integral_indicator measurableSet_ball,restrict_eq Γ ν μ hc hr,integral_smul_measure,
    integral_map hq.aemeasurable mf.aestronglyMeasurable,smul_eq_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (ν.ae_ne 0)] with y hy ne
  rw [mem_ball,dist_zero_right] at hy
  refine Eq.trans ?_ (resolve b y (fderiv ℝ (ξ ∘ q) y) (g ‖y‖))
  refine Finset.sum_congr rfl ?_
  intro i _
  exact congrArg₂ (· * ·) (chart_deriv hc dp zero ⟨norm_pos_iff.mpr ne,hy.le⟩ (b i) c).deriv
    (directional_lift sm (b i) y).deriv

end LCMA.SmallQuotientBall
