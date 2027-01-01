module

public import Kahler.PathDistance.LocalMabuchiMetric
import Mathlib.Tactic.Positivity

/-! # Mabuchi length for the Riemannian volume form

Chen, arXiv:math/0007057, §2.3, and Calabi–Chen, arXiv:math/0108162,
§2 use ω^n/n! with the same coefficient matrices and scalar potentials.
The conversion to probability volumes is constant over the entire
space of paths. The factorial is independent of the i/2 convention.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Form
open MeasureTheory Set TimeIntegral
open scoped Pointwise

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace M]

section
variable [TopologicalSpace M] {a : ComplexCover ι κ M} (G : a.Form)
local notation "N" => (Nat.factorial (Fintype.card ι) : ℝ)

def riemannianLengthL2 (φ : ℝ → M → ℝ) :=
  ∫ t in (0:ℝ)..1, Real.sqrt ((∫ x, speed φ t x ^ 2 ∂G.perturbedVolume (φ t)) / N)

def riemannianDistanceL2 (f g : M → ℝ) :=
  sInf {r | ∃ φ, G.SmoothPath φ ∧ φ 0 = f ∧ φ 1 = g ∧ G.riemannianLengthL2 φ = r}

omit [Fintype κ] in
theorem riemannianLengthL2_eq (φ : ℝ → M → ℝ) :
    G.riemannianLengthL2 φ = Real.sqrt (N)⁻¹ * G.lengthTopL2 φ := by
  rw [riemannianLengthL2,lengthTopL2,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [div_eq_mul_inv,mul_comm _ (N)⁻¹,Real.sqrt_mul (by positivity)]

omit [Fintype κ] in
theorem riemannianDistanceL2_eq (f g : M → ℝ) :
    G.riemannianDistanceL2 f g = Real.sqrt (N)⁻¹ * G.distanceTopL2 f g := by
  rw [riemannianDistanceL2,distanceTopL2,← smul_eq_mul,
    ← Real.sInf_smul_of_nonneg (Real.sqrt_nonneg _)]
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨φ,p,start,finish,rfl⟩
    exact mem_smul_set.mpr ⟨_,⟨φ,p,start,finish,rfl⟩,(G.riemannianLengthL2_eq φ).symm⟩
  · rintro ⟨_,⟨φ,p,start,finish,rfl⟩,rfl⟩
    exact ⟨φ,p,start,finish,G.riemannianLengthL2_eq φ⟩

end

namespace LocallyKahler
variable [MetricSpace M] [CompactSpace M] [BorelSpace M] [Nonempty M]
  {a : ComplexCover ι κ M} {G : a.Form} (h : G.LocallyKahler)
include h

/-- One positive constant for all path lengths and all endpoint distances. -/
theorem riemannian_comparison :
    ∃ c : ℝ, 0 < c ∧
      (∀ φ, G.SmoothPath φ → G.riemannianLengthL2 φ = c * G.lengthL2 φ) ∧
      ∀ f g, G.riemannianDistanceL2 f g = c * G.distanceL2 f g := by
  have pos : 0 < G.topMass := h.topMass_eq.symm ▸ h.potential.topMass_pos
  refine ⟨Real.sqrt (((Fintype.card ι).factorial : ℝ)⁻¹) * Real.sqrt G.topMass,
    by positivity,fun φ p => ?_,fun f g => ?_⟩
  · rw [G.riemannianLengthL2_eq,h.lengthTopL2_eq_sqrt_mul p,mul_assoc]
  · rw [G.riemannianDistanceL2_eq,h.distanceTopL2_eq_sqrt_mul,mul_assoc]

end LocallyKahler
end Kahler.ComplexCover.Form
