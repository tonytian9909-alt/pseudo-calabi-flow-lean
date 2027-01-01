module

public import Kahler.Sobolev.SurfaceNorm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # A fourth moment on the fixed background

In complex dimension one the uniform Sobolev exponent at the origin
is exactly two. The second density moment is one. No constant in this
specialization depends on a potential or on an evolving trajectory.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  {a : ComplexCover ι κ M} (b : a.Potential)
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem origin_sobolev_two {n : ℕ} (one : n = 1)
    (h : UniformMovingSobolev n (b.energyFamily w ν)) :
    ∃ C : ℝ, 0 ≤ C ∧ (b.energyFamily w ν b.origin).Sobolev 2 C := by
  obtain ⟨χ,C,_,hc,range,s⟩ := h.bounded 0
  simp only [one,ite_true] at range
  subst χ
  exact ⟨C,hc,s b.origin fun x => (b.origin_log w ν x).le⟩

theorem origin_fourth {C : ℝ} (hc : 0 ≤ C)
    (s : (b.energyFamily w ν b.origin).Sobolev 2 C)
    {f : M → ℝ} (cf : Continuous f)
    (df : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source)
    {A : ℝ} (bound : b.dirichlet ν f + (∫ x, f x ^ 2 ∂b.probability ν) ≤ A) :
    (∫ x, |f x| ^ (4 : ℕ) ∂b.probability ν) ≤ (C * A)^2 := by
  have test : (b.energyFamily w ν b.origin).Admissible f := by
    refine ⟨df,cf,?_⟩
    rw [b.origin_volume]
    exact ((b.continuous_length df).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := s f test
  rw [MovingSlice.energy,b.origin_volume] at h
  change moment (b.probability ν) (2*2) (fun x => |f x|) ^ (2:ℝ)⁻¹ ≤
    C * ((∫ x, b.length f x ^ 2 ∂b.probability ν) + _) at h
  simp_rw [b.length_energy] at h
  have e : Real.sqrt (∫ x, |f x| ^ (4 : ℕ) ∂b.probability ν) ≤ C * A := by
    rw [Real.sqrt_eq_rpow,one_div]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left bound hc)
    simpa only [moment,show (2:ℝ)*2 = ((4:ℕ) : ℝ) by norm_num,Real.rpow_natCast,dirichlet] using h
  exact (Real.sqrt_le_iff.mp e).2

omit [CompactSpace M] [Nonempty M] in
/-- The zero- and first-order terms each lie in the W²,² budget.
The factor two belongs to the real gradient in the norm definition. -/
theorem w22_first_terms {f : M → ℝ} (unit : b.sobolevW22 ν f ≤ 1) :
    b.dirichlet ν f + (∫ x, f x ^ 2 ∂b.probability ν) ≤ 1 ∧
    b.dirichlet ν f + (∫ x, b.normalHessianSq f x ∂b.probability ν) ≤ 1 := by
  have m := pow_le_pow_left₀ (b.sobolevW22_nonneg ν f) unit 2
  rw [b.sobolevW22_sq,one_pow] at m
  have val : 0 ≤ ∫ x, f x ^ 2 ∂b.probability ν := integral_nonneg fun _ => sq_nonneg _
  have second : 0 ≤ ∫ x, b.normalHessianSq f x ∂b.probability ν :=
    integral_nonneg (b.normalHessianSq_nonneg f)
  constructor <;> linarith only [m,val,second,b.dirichlet_nonneg ν f]

end Kahler.ComplexCover.Potential
