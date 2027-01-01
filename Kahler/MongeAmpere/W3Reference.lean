module

public import Kahler.MongeAmpere.W3Norm
public import Kahler.HolomorphicAtlas
public import Kahler.LogVolumeEquation
public import Kahler.FormPotentials
public import Kahler.ClosedForm
import Kahler.PluriharmonicSmooth
import Mathlib.Tactic.Positivity

/-! # Chen–He (1.1), (2.1) and the uniform bound (4.2)

Use the original background for the mean, the mass constraint and the
two Sobolev integrals. The right-hand side is already smooth and attained.
The selected solution in the estimate may initially be a different one.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set
open scoped ContDiff Manifold

variable {X κ : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype κ]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {b : a.Potential} {q : ℝ} {F φ : X → ℝ}

/-- The equation in every chart, with the background normalization of (2.1). -/
def NormalizedLogEquation (b : a.Potential) (F φ : X → ℝ) : Prop :=
  (Form.metric b).smoothPotential 1 φ ∧ (∫ x, φ x ∂b.riemannianVolume) = 0 ∧
    ∀ i y, y ∈ (a.e i).source →
      Real.log ((b.metric i y + a.hessian φ i y).det.re / (b.metric i y).det.re) = F (a.e i y)

theorem normalizedLogEquation_iff :
    b.NormalizedLogEquation F φ ↔ b.NormalizedDensitySolution F φ := by
  rw [NormalizedLogEquation, Form.smoothPotential_one_iff]
  constructor
  · rintro ⟨⟨sm,adm⟩,mean,log⟩
    exact ⟨sm,adm,mean,(b.relativeDensity_eq_iff_log
      (fun i => (sm i).of_le (by simp)) (b.admissible_iff.mp adm).2).mpr log⟩
  · intro sol
    exact ⟨⟨sol.smooth,sol.positive⟩, sol.mean, (b.relativeDensity_eq_iff_log
      (fun i => (sol.smooth i).of_le (by simp))
      (b.admissible_iff.mp sol.positive).2).mp sol.density⟩

/-- Chen–He, arXiv:1004.0543v2, p.14, (4.2) for the constant approximation
sequence. This uses the one-root real covariant norm convention. -/
def ChenHeReference (b : a.Potential) (q : ℝ) : Prop :=
  letI := a.realAtlas
  CompactSpace X → ConnectedSpace X → IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X →
  (Form.metric b).IsKahler → 2 ≤ n → 2 * (n : ℝ) < q →
    ∀ K : ℝ, 0 < K → ∃ L : ℝ, 0 ≤ L ∧ ∀ F : X → ℝ, ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞ F →
      (∫ x, Real.exp (F x) ∂b.riemannianVolume) = b.riemannianVolume.real univ →
      (∫ x, b.jetDensity 1 q F x ∂b.riemannianVolume) ^ q⁻¹ ≤ K →
      (∃ φ, b.NormalizedLogEquation F φ) →
        ∃ ψ, b.NormalizedLogEquation F ψ ∧
          (∫ x, b.jetDensity 3 q ψ x ∂b.riemannianVolume) ^ q⁻¹ ≤ L

theorem ChenHeReference.power (ref : b.ChenHeReference q) : b.ChenHePower q := by
  intro compact conn hb hn hq K hk
  have pos : 0 ≤ q := le_trans (by positivity) hq.le
  obtain ⟨L,nn,cap⟩ := ref compact conn a.complexAtlas_smooth
    (Form.locallyKahler_metric hb).isKahler hn hq K hk
  refine ⟨L,nn,?_⟩
  rintro F sm mass size ⟨φ,sol⟩
  rw [b.covariantSobolevPower_eq_integral hb sm 1 pos] at size
  obtain ⟨ψ,hψ,bound⟩ := cap F (contMDiff_of_charts sm) mass size
    ⟨φ,normalizedLogEquation_iff.mpr sol⟩
  have h := normalizedLogEquation_iff.mp hψ
  exact ⟨ψ,h,(b.covariantSobolevPower_eq_integral hb h.smooth 3 pos).trans_le bound⟩

/-- Reversing the translation also preserves K and L. Recover the
regularity of the chosen primitives from the smooth closed metric. -/
theorem ChenHePower.reference (ref : b.ChenHePower q) : b.ChenHeReference q := by
  let := a.realAtlas
  intro compact conn _ kahler hn hq K hk
  have hb := b.smooth_iff_localGram.mpr kahler.locallyKahler.primitive
  have pos : 0 ≤ q := le_trans (by positivity) hq.le
  obtain ⟨L,nn,cap⟩ := ref compact conn hb hn hq K hk
  refine ⟨L,nn,?_⟩
  rintro F sm mass size ⟨φ,sol⟩
  have reg : a.SmoothScalar F :=
    fun i => contMDiffOn_iff_contDiffOn.mp (sm.comp_contMDiffOn (a.contMDiffOn_param_smooth i))
  obtain ⟨ψ,hψ,bound⟩ := cap F reg mass
    ((b.covariantSobolevPower_eq_integral hb reg 1 pos).trans_le size)
    ⟨φ,normalizedLogEquation_iff.mp sol⟩
  rw [b.covariantSobolevPower_eq_integral hb hψ.smooth 3 pos] at bound
  exact ⟨ψ,normalizedLogEquation_iff.mpr hψ,bound⟩

theorem chenHeReference_iff_power : b.ChenHeReference q ↔ b.ChenHePower q :=
  ⟨ChenHeReference.power, ChenHePower.reference⟩

end Kahler.ComplexCover.Potential
