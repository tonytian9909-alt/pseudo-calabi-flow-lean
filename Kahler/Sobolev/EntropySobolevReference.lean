module

public import Kahler.HolomorphicAtlas
public import Kahler.ClosedForm
public import Kahler.GradientTrace
public import Kahler.MixedWedge
public import Kahler.Moment
public import Kahler.RealEnergy
public import Kahler.CoverResolvent
public import Kahler.SmoothMetric
public import Kahler.ProbabilityDensity
public import Kahler.UnitIntersection
public import Kahler.ChartW12Test
import Kahler.ChartW12Global
import Kahler.PluriharmonicSmooth

/-! # The entropy Sobolev theorem for varying Kähler metrics

Guo–Song–Sturm, arXiv:2612.34995v1, Theorem 1.1, in complex dimension
at least two. As specified at the start of §2, the squared gradient in
(1.1) is the complex energy density. The mixed volume is computed with
the unit top power normalization of the fixed background.
-/
@[expose] public section
noncomputable section
namespace Kahler

namespace ComplexCover.Potential
open MeasureTheory Set
open scoped Manifold ContDiff

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} (b : a.Potential)

variable [CompactSpace X] [Nonempty X]

/-- Guo–Song–Sturm, Theorem 1.1 on a background of top mass one.
Use only the classical C¹ members of the Sobolev test class, so the
energy uses the ordinary differential of a fixed representative.
There is no uniform positive lower bound on the densities. -/
def NashSobolevAt (s χ : ℝ) : Prop :=
  letI := a.realAtlas
  BorelSpace X → Finite κ → CompactSpace X → ConnectedSpace X → IsManifold 𝓘(ℂ, ι → ℂ) ∞ X →
  (Form.metric b).IsKahler → 2 ≤ Fintype.card ι → a.wedgeMeasure b.metric univ univ = 1 →
  let n : ℝ := Fintype.card ι
  n < s → 1 < χ → χ < n*s / (n*s-s+n) → ∀ K : ℝ, 0 < K →
    ∃ C : ℝ, 0 < C ∧ ∀ u : a.Potential, (Form.metric u).IsKahler →
      let μ := (a.wedgeMeasure u.metric univ univ)⁻¹ • a.wedgeMeasure u.metric univ
      ∀ ρ : X → ℝ, ContMDiff 𝓘(ℝ, (ι → ℂ)) 𝓘(ℝ) ∞ ρ → (∀ x, 0 < ρ x) →
        μ = (a.wedgeMeasure b.metric univ).withDensity (fun x => ENNReal.ofReal (ρ x)) →
        (∫ x, |Real.log (ρ x)| ^ s ∂μ) ≤ K →
        ∀ f : X → ℝ, ContMDiff 𝓘(ℝ, (ι → ℂ)) 𝓘(ℝ) 1 f → a.ChartW12 MeasureTheory.volume f →
          MemLp f 2 μ → Integrable (fun x => (u.chartNormSq f (a.index x) (a.point x)).re) μ →
          (moment μ (2*χ) (fun x => |f x - ∫ y, f y ∂μ|)) ^ χ⁻¹ ≤
            C * b.mixedWedgeIntegral u *
              ∫ x, (u.chartNormSq f (a.index x) (a.point x)).re ∂μ

/-- The whole family is useful for independent applications. The flow
uses one specific pair of exponents only. -/
def NashSobolev : Prop := ∀ s χ : ℝ, b.NashSobolevAt s χ

section
variable [ConnectedSpace X] {s χ : ℝ}

/-- A statement in which only the metric and the test vary. The
logarithm includes the moving mass even though the background has
unit mass. The two implications preserve K and C. -/
theorem nashSobolevAt_iff_integral (hb : b.Smooth) (hn : 2 ≤ Fintype.card ι)
    (unit : a.wedgeMeasure b.metric univ univ = 1) (hs : (Fintype.card ι : ℝ) < s)
    (hχ : 1 < χ)
    (lt : χ < (Fintype.card ι : ℝ)*s / ((Fintype.card ι : ℝ)*s-s+Fintype.card ι)) :
    letI := a.realAtlas
    b.NashSobolevAt s χ ↔
      ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 < C ∧
        ∀ u : a.Potential, (Form.metric u).IsKahler →
          (∫ x, |b.ratio u x - Real.log u.topMass| ^ s ∂u.riemannianProbability) ≤ K →
          ∀ f : X → ℝ, ContMDiff 𝓘(ℝ, (ι → ℂ)) 𝓘(ℝ) 1 f →
            (∫ x, |f x - ∫ y, f y ∂u.riemannianProbability| ^ (2*χ)
              ∂u.riemannianProbability) ^ χ⁻¹ ≤
                C * b.mixedWedgeIntegral u * ∫ x, u.gradEnergy f x ∂u.riemannianProbability := by
  let := a.realAtlas
  constructor
  · intro ref K hK
    obtain ⟨C,hC,est⟩ := ref inferInstance inferInstance inferInstance inferInstance
      a.complexAtlas_smooth (Form.locallyKahler_metric hb).isKahler hn unit hs hχ lt K hK
    refine ⟨C,hC,fun u kah cap f hf => ?_⟩
    have hu := u.smooth_iff_localGram.mpr kah.locallyKahler.primitive
    have bound := est u kah
    rw [u.normalized_wedge] at bound
    have reg : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source :=
      fun i => contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (a.contMDiffOn_param i))
    have weak := chartW12_of_contDiffOn MeasureTheory.volume reg
    have mem := u.memLp_of_chartW12 MeasureTheory.volume weak
    rw [u.probability_eq_riemannian] at mem
    have energy : Integrable (fun x => (u.chartNormSq f (a.index x) (a.point x)).re)
        u.riemannianProbability := by
      simp_rw [← u.gradEnergy_eq_trace, ← u.length_energy]
      exact ((u.continuous_length reg).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    specialize bound _ (contMDiff_of_charts (b.smooth_probabilityDensity u hb hu))
      (b.probabilityDensity_pos u) (b.riemannianProbability_density u)
      (by simpa only [b.log_probabilityDensity u] using cap) f hf weak mem energy
    simp_rw [u.gradEnergy_eq_trace]
    exact bound
  · intro est
    refine fun _borel _finite _compact _connected _atlas _kahler _dim _unit
      _entropy _gain _gap K hK => ?_
    obtain ⟨C,hC,bound⟩ := est K hK
    refine ⟨C,hC,fun u kah => ?_⟩
    dsimp only
    rw [u.normalized_wedge]
    intro ρ smooth pos density cap f hf _ _ _
    have e := (b.riemannianProbability_density_iff u smooth.continuous
      (fun x => (pos x).le)).mp density
    simp_rw [e,b.log_probabilityDensity u] at cap
    have h := bound u kah cap f hf
    simp_rw [u.gradEnergy_eq_trace] at h
    exact h

end

end ComplexCover.Potential
end Kahler
