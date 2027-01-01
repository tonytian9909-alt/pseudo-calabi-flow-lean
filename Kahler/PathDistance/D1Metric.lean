module

public import Kahler.AbsoluteLuxemburg
public import Kahler.SmoothKahlerPath
public import Kahler.PathDistance.D1Extension
public import Kahler.PathDistance.D1Join

/-! # Darvas's smooth distance from the Kähler form

In (1) the denominator is the mass of the original top exterior power.
The numerator uses the varying top power. In (2) the speed is the genuine
time derivative. Every chart path has a smooth extension after flattening,
and every globally smooth path restricts to an admissible chart path.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory Set TimeIntegral
open scoped ContDiff

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace X]

namespace Form
variable [TopologicalSpace X] {a : ComplexCover ι κ X} (G : a.Form)

/-- Darvas §1.1 (1) for χ(t) = |t|. No chart Haar unit appears. -/
def tangentL1 (φ ξ : X → ℝ) :=
  absoluteLuxemburg (G.perturbedVolume φ) ((a.wedgeMeasure G.coeff univ).real univ) ξ

/-- Darvas §1.1 (2) on the unit interval. -/
def lengthL1 (φ : ℝ → X → ℝ) :=
  ∫ t in (0:ℝ)..1, G.tangentL1 (φ t) (speed φ t)

def lengthsL1 (f g : X → ℝ) : Set ℝ :=
  {r | ∃ φ, G.SmoothPath φ ∧ φ 0 = f ∧ φ 1 = g ∧ G.lengthL1 φ = r}

def distanceL1 (f g : X → ℝ) := sInf (G.lengthsL1 f g)

end Form

variable [MetricSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b u : a.Potential} {f g ξ : X → ℝ}
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem Potential.Represents.tangentL1_eq (rep : b.Represents u f) (hξ : Continuous ξ) :
    (Form.metric b).tangentL1 f ξ = ∫ x, |ξ x| ∂u.probability ν := by
  have := u.topPower_finite
  have int : Integrable ξ u.topPower :=
    hξ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold Form.tangentL1
  rw [rep.perturbedVolume_eq]
  change absoluteLuxemburg _ ((a.wedgeMeasure b.metric univ).real univ) _ = _
  rw [b.wedgeMeasure_eq_topPower]
  change absoluteLuxemburg _ b.topMass _ = _
  rw [absoluteLuxemburg_eq b.topMass_pos int,
    u.integral_topPower, rep.topMass_eq, u.probability_eq_riemannian ν]
  exact mul_div_cancel_left₀ _ b.topMass_pos.ne'

theorem Form.SmoothPath.lengthL1_eq {φ : ℝ → X → ℝ}
    (h : (Form.metric b).SmoothPath φ) {w : ℝ → a.Potential}
    (rep : ∀ t, b.Represents (w t) (φ t)) :
    (Form.metric b).lengthL1 φ = ∫ t in (0:ℝ)..1, ∫ x, |speed φ t x| ∂(w t).probability ν :=
  intervalIntegral.integral_congr fun t _ => (rep t).tangentL1_eq ν (h.velocity t).1

namespace Potential

/-- The equality holds already for sets of lengths. In particular it
does not use attainment of either infimum or a geodesic. -/
theorem lengthsL1_eq (b : a.Potential) (f g : X → ℝ) :
    (Form.metric b).lengthsL1 f g = {r | b.darvasEdge ν f g r} := by
  ext r
  constructor
  · rintro ⟨φ,h,start,finish,rfl⟩
    obtain ⟨w,rep⟩ := h.represents
    refine (b.darvasEdge_iff ν).mpr ⟨φ,w,start,finish,fun t _ => rep t,
      fun i => (h.charts i).mono (prod_mono (subset_univ _) Subset.rfl),?_⟩
    rw [h.lengthL1_eq ν rep]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    exact integral_congr_ae (ae_of_all _ fun x => congrArg abs
      (((h.velocity t).2 x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)))
  · rintro ⟨p,start,finish,rfl⟩
    let := a.realAtlas
    obtain ⟨φ,w,v,s,e,rep,reg,vel,len⟩ := p.globalize
    have h : (Form.metric b).SmoothPath φ :=
      ⟨reg,fun t => (b.admissible_iff.mp ⟨w t,rep t⟩).2⟩
    have eq : TimeIntegral.speed φ = v := funext fun t => funext fun x => (vel t x).deriv
    refine ⟨φ,h,s.trans start,e.trans finish,?_⟩
    rw [h.lengthL1_eq ν rep, eq, len]

theorem distanceL1_eq_smoothDistance (b : a.Potential) (f g : X → ℝ) :
    (Form.metric b).distanceL1 f g = b.smoothDistance ν f g := by
  rw [Form.distanceL1, lengthsL1_eq ν]
  rfl

theorem distanceL1_eq_darvasDistance (b : a.Potential) (hf : b.DarvasPoint f)
    (hg : b.DarvasPoint g) :
    (Form.metric b).distanceL1 f g = b.darvasDistance ν f g :=
  (b.distanceL1_eq_smoothDistance ν f g).trans (b.smoothDistance_eq ν hf hg)

end Potential
end Kahler.ComplexCover
