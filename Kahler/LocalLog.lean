module

public import Kahler.LogEnergy
public import Kahler.LocalTrace
public import Kahler.LocalDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithmic mean oscillation from local metric estimates

Use the auxiliary metric k for the local Poincaré inequality and both
the energy and the supersolution operator of u for the Caccioppoli test.
No parabolic hypothesis or choice of a center is needed.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] {a : ComplexCover ι κ X}

/-- In the application J and S have radii three and six times that of B.
The two traces are integrated with respect to different probabilities.
All constants here are uniform in the test function. -/
structure LocalGeometry (u k : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (B J S : Set X) (r K : ℝ) : Prop where
  middle : MeasurableSet J
  outer : MeasurableSet S
  cutoff : ∃ ξ, k.ScaledCutoff J S r K ξ
  forward : (∫ x in S, Wedge.trace (k.frame u x).w ∂u.probability ν) ≤
    K * (k.probability ν).real S
  reverse : (∫ x in J, Wedge.trace (u.frame k x).w ∂k.probability ν) ≤
    K * (k.probability ν).real S
  poincare : ∀ g, a.Twice g → ∃ m : ℝ, (∫ x in B, |g x - m| ∂k.probability ν) ≤
    K * (Real.sqrt r * ∫ x in J, k.length g x ∂k.probability ν)

namespace LocalGeometry

/-- The Poincaré and doubling constants are bounded by K. Each
comparison of a metric probability with the reference costs exp F. -/
def logCost (F K : ℝ) : ℝ :=
  Real.exp F * K * (K + Real.exp F * (Real.exp F * (4 * K^2 + 2 * Real.exp F))) *
    K * Real.exp F

theorem logCost_nonneg (F : ℝ) {K : ℝ} (hk : 0 ≤ K) : 0 ≤ logCost F K := by
  unfold logCost
  positivity

variable [CompactSpace X] [Nonempty X] {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {b u k : a.Potential} {B J S : Set X} {r K F : ℝ} {φ ψ v g : X → ℝ}
  (w : a.Partition)

include w in
/-- The first trace bound is used for the cutoff alone. -/
theorem log_square (e : u.LocalGeometry k ν B J S r K)
    (hu : b.Represents u φ) (hk : b.Represents k ψ)
    (fk : ∀ x, |b.ratio k x| ≤ F) (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hv : a.Twice v) (pos : ∀ x ∈ S, 0 < v x)
    (op : ∀ x ∈ S, r * (Real.exp (b.ratio u x) * u.laplacian v x) ≤ v x) :
    ∃ g : X → ℝ, a.Twice g ∧ (∀ x ∈ J, g x = Real.log (v x)) ∧
      r * (∫ x in J, (u.length g x)^2 ∂u.probability ν) ≤
        (4 * K^2 + 2 * Real.exp F) * (k.probability ν).real S := by
  obtain ⟨ξ,c⟩ := e.cutoff
  obtain ⟨g,hg,eq,en⟩ := c.log_energy w ν hu hr e.middle e.outer hv pos op
  have cut := (c.integral_le u e.outer hr).trans (mul_le_mul_of_nonneg_left e.forward hK)
  have mass := measureReal_exp_density_le (b.continuous_ratio k).neg
    (exp_density_inv (b.continuous_ratio k) (hk.probability_ratio w ν))
    (fun x => (neg_le_abs _).trans (fk x)) e.outer
  refine ⟨g,hg,eq,en.trans ?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left cut (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left mass (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)

include w in
/-- The reverse trace and a Young inequality give the L¹ estimate on J.
The factors exp F are for μ_k ≤ exp(F) μ_b and μ_b ≤ exp(F) μ_u. -/
theorem length_bound (e : u.LocalGeometry k ν B J S r K)
    (hu : b.Represents u φ) (hk : b.Represents k ψ)
    (fu : ∀ x, |b.ratio u x| ≤ F) (fk : ∀ x, |b.ratio k x| ≤ F)
    (hr : 0 ≤ r) (hg : a.Twice g) {A : ℝ}
    (en : r * (∫ x in J, (u.length g x)^2 ∂u.probability ν) ≤ A * (k.probability ν).real S) :
    Real.sqrt r * (∫ x in J, k.length g x ∂k.probability ν) ≤
      (K + Real.exp F * (Real.exp F * A)) * (k.probability ν).real S := by
  have cg : Continuous (fun x => (u.length g x)^2) :=
    (u.continuous_length (fun i => (hg i).of_le (by norm_num))).pow 2
  have ku := setIntegral_exp_density_le (b.continuous_ratio k) (hk.probability_ratio w ν)
    e.middle (fun x _ => (abs_le.mp (fk x)).2) cg (fun _ _ => sq_nonneg _)
  have ub := setIntegral_exp_density_le (b.continuous_ratio u).neg
    (exp_density_inv (b.continuous_ratio u) (hu.probability_ratio w ν))
    e.middle (fun x _ => (neg_le_abs _).trans (fu x)) cg (fun _ _ => sq_nonneg _)
  have scale := mul_le_mul_of_nonneg_left
    (ku.trans (mul_le_mul_of_nonneg_left ub (Real.exp_pos F).le)) hr
  rw [mul_left_comm r (Real.exp F), mul_left_comm r (Real.exp F)] at scale
  refine (k.integral_length_le_trace_add u hg hr).trans ?_
  rw [add_mul, mul_assoc (Real.exp F), mul_assoc (Real.exp F)]
  exact add_le_add e.reverse (scale.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left en (Real.exp_pos F).le) (Real.exp_pos F).le))

include w in
/-- Tian–Zheng (4.24). The center may be taken from the local
Poincaré inequality for k. No prescribed mean is needed in (4.25). -/
theorem log_deviation (e : u.LocalGeometry k ν B J S r K)
    (hu : b.Represents u φ) (hk : b.Represents k ψ)
    (fu : ∀ x, |b.ratio u x| ≤ F) (fk : ∀ x, |b.ratio k x| ≤ F)
    (hr : 0 ≤ r) (hK : 0 ≤ K) (hb : MeasurableSet B) (sub : B ⊆ J)
    (doubling : (k.probability ν).real S ≤ K * (k.probability ν).real B)
    (hv : a.Twice v) (pos : ∀ x ∈ S, 0 < v x)
    (op : ∀ x ∈ S, r * (Real.exp (b.ratio u x) * u.laplacian v x) ≤ v x) :
    ∃ m : ℝ, IntegrableOn (fun x => |Real.log (v x) - m|) B (b.probability ν) ∧
      (∫ x in B, |Real.log (v x) - m| ∂b.probability ν) ≤
        logCost F K * (b.probability ν).real B := by
  obtain ⟨g,hg,eq,en⟩ := e.log_square w hu hk fk hr hK hv pos op
  have grad := e.length_bound w hu hk fu fk hr hg en
  obtain ⟨m,mean⟩ := e.poincare g hg
  have ca : Continuous (fun x => |g x - m|) := ((a.continuous_test hg).sub continuous_const).abs
  have same : EqOn (fun x => |g x - m|) (fun x => |Real.log (v x) - m|) B :=
    fun x hx => by simp only [eq x (sub hx)]
  have ia : IntegrableOn (fun x => |g x - m|) B (b.probability ν) :=
    ca.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨m,ia.congr_fun same hb,?_⟩
  rw [← setIntegral_congr_fun hb same]
  have cmp := setIntegral_exp_density_le (b.continuous_ratio k).neg
    (exp_density_inv (b.continuous_ratio k) (hk.probability_ratio w ν))
    hb (fun x _ => (neg_le_abs _).trans (fk x)) ca (fun _ _ => abs_nonneg _)
  have vol := doubling.trans (mul_le_mul_of_nonneg_left
    (measureReal_exp_density_le (b.continuous_ratio k) (hk.probability_ratio w ν)
      (fun x => (abs_le.mp (fk x)).2) hb) hK)
  have total := grad.trans (mul_le_mul_of_nonneg_left vol (by positivity))
  exact (cmp.trans (mul_le_mul_of_nonneg_left
    (mean.trans (mul_le_mul_of_nonneg_left total hK)) (Real.exp_pos F).le)).trans_eq
      (by unfold logCost; ring)

end LocalGeometry
end Kahler.ComplexCover.Potential
