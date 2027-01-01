module

public import Kahler.PathDistance.D1Reference
public import Kahler.UnitIntersection
import Kahler.FormPotentials
public import Mathlib.Basic.Real.Pointwise
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Darvas distance under positive homotheties

Darvas, arXiv:1409.2072v2, pp. 2, 4 and 11, uses unit top power in
the proof of Theorem 5.5. Rescaling the background and both endpoints
by c leaves the probability on each path slice unchanged and multiplies
every length by c. The comparison therefore keeps the same constant.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Set
open scoped ContDiff Manifold Pointwise

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace X]

/-- Lower bound of Theorem 5.5 only at unit top power. -/
def Form.UnitDarvasComparison [TopologicalSpace X] {a : ComplexCover ι κ X}
    (G : a.Form) : Prop :=
  a.wedgeMeasure G.coeff univ univ = 1 → G.DarvasComparison

variable [MetricSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b k : a.Potential} {c : ℝ}
  (hc : 0 < c)
  (scale : ∀ i y, y ∈ (a.e i).source → k.metric i y = (c : ℂ) • b.metric i y)

namespace Potential
local notation "μ" => (MeasureTheory.volume : Measure (ι → ℂ))

include hc scale

/-- The probability removes the dimension-dependent factor cⁿ. -/
theorem tangentL1_scale {f ξ : X → ℝ} {v : a.Potential}
    (rep : b.Represents v f) (reg : Continuous ξ) :
    (Form.metric k).tangentL1 (c • f) (c • ξ) = c * (Form.metric b).tangentL1 f ξ := by
  obtain ⟨u,hu,move⟩ := rep.scale_metric hc scale
  change k.Represents u (c • f) at hu
  rw [hu.tangentL1_eq μ (reg.const_smul c), rep.tangentL1_eq μ reg,
    probability_scale_metric μ hc move]
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, integral_const_mul]

private theorem length_mem_scale {f g : X → ℝ} {r : ℝ}
    (mem : r ∈ (Form.metric b).lengthsL1 f g) :
    c * r ∈ (Form.metric k).lengthsL1 (c • f) (c • g) := by
  obtain ⟨φ,h,rfl,rfl,rfl⟩ := mem
  obtain ⟨u,rep⟩ := h.represents
  have path : (Form.metric k).SmoothPath (c • φ) := by
    let := a.realAtlas
    have reg : ContDiff ℝ ∞ (fun x : ℝ => c * x) := contDiff_const.mul contDiff_id
    refine ⟨reg.contMDiff.comp h.smooth,fun t => ?_⟩
    obtain ⟨v,hv,_⟩ := (rep t).scale_metric hc scale
    exact (k.admissible_iff.mp ⟨v,hv⟩).2
  refine ⟨_,path,rfl,rfl,?_⟩
  rw [Form.lengthL1, Form.lengthL1, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have vel : TimeIntegral.speed (c • φ) t = c • TimeIntegral.speed φ t :=
    funext fun x => (((h.velocity t).2 x).const_mul c).deriv
  dsimp only
  rw [vel]
  exact tangentL1_scale hc scale (rep t) (h.velocity t).1

/-- Equality holds for the whole set of path lengths, including paths
away from any normalized energy slice. -/
theorem lengthsL1_scale (f g : X → ℝ) :
    (Form.metric k).lengthsL1 (c • f) (c • g) = c • (Form.metric b).lengthsL1 f g := by
  ext r
  constructor
  · intro mem
    have back (i) (y) (hy : y ∈ (a.e i).source) :
        b.metric i y = (↑(c⁻¹) : ℂ) • k.metric i y := by
      rw [scale i y hy, Complex.coe_smul, Complex.coe_smul, inv_smul_smul₀ hc.ne']
    have m := length_mem_scale (inv_pos.mpr hc) back mem
    rw [inv_smul_smul₀ hc.ne', inv_smul_smul₀ hc.ne'] at m
    exact ⟨_,m,mul_inv_cancel_left₀ hc.ne' _⟩
  · rintro ⟨r,mem,rfl⟩
    exact length_mem_scale hc scale mem

theorem distanceL1_scale (f g : X → ℝ) :
    (Form.metric k).distanceL1 (c • f) (c • g) = c * (Form.metric b).distanceL1 f g := by
  rw [Form.distanceL1, lengthsL1_scale hc scale, Real.sInf_smul_of_nonneg hc.le]
  rfl

end Potential

open Potential

omit [BorelSpace X] [CompactSpace X] in
include hc scale in
/-- Transfer a comparison on k to b without changing its constant. -/
theorem Form.DarvasComparison.of_scale (hk : k.Smooth) (ref : (Form.metric k).DarvasComparison) :
    (Form.metric b).DarvasComparison := by
  intro _ conn _ _ _ hn _
  let := a.realAtlas
  obtain ⟨C,gt,bound⟩ := ref inferInstance conn inferInstance inferInstance inferInstance hn
    (Form.locallyKahler_metric hk).isKahler
  refine ⟨C,gt,?_⟩
  intro f g sf sg pf pg
  have endpoint {z : X → ℝ} (sz : ContMDiff 𝓘(ℝ,ι → ℂ) 𝓘(ℝ) ∞ z)
      (pz : (Form.metric b).positivePerturbation z) :
      (∃ u, b.Represents u z) ∧ (Form.metric k).positivePerturbation (c • z) := by
    have reg : (Form.metric b).smoothPotential 1 z := ⟨sz,by rwa [inv_one, one_smul]⟩
    obtain ⟨_,u,rep⟩ := Form.smoothPotential_one_iff.mp reg
    obtain ⟨v,hv,_⟩ := rep.scale_metric hc scale
    exact ⟨⟨u,rep⟩,(k.admissible_iff.mp ⟨v,hv⟩).2⟩
  obtain ⟨⟨_,p⟩,fp⟩ := endpoint sf pf
  obtain ⟨⟨_,q⟩,gp⟩ := endpoint sg pg
  have reg : ContDiff ℝ ∞ (fun x : ℝ => c * x) := contDiff_const.mul contDiff_id
  have e := bound (c • f) (c • g) (reg.contMDiff.comp sf) (reg.contMDiff.comp sg) fp gp
  have cont : Continuous (g - f) := sg.continuous.sub sf.continuous
  rw [← smul_sub, tangentL1_scale hc scale p cont, tangentL1_scale hc scale q cont,
    distanceL1_scale hc scale, ← mul_add, mul_left_comm C, mul_le_mul_iff_right₀ hc] at e
  exact e

/-- Discharge the mass-one premise on the normalized background. -/
theorem Form.DarvasComparison.of_unitWedge (hb : b.Smooth)
    (ref : (Form.metric b.unitWedge).UnitDarvasComparison) :
    (Form.metric b).DarvasComparison := by
  intro h₁ h₂ h₃ h₄ h₅ hn
  exact of_scale b.unitScale_pos (b.rescale_metric b.unitScale_pos) (unitWedge_smooth hb)
    (ref (b.unitWedge_mass hn)) h₁ h₂ h₃ h₄ h₅ hn

end Kahler.ComplexCover
