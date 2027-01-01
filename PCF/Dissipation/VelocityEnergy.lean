module

public import PCF.Stability.EquilibriumRestart
public import PCF.Stability.Stability
import Mathlib.Tactic.Linarith

/-! # Applying the velocity-energy calculation to the normalized PCF

The tests are on a common set of regularized representatives. Their
spectral gap is chosen before shrinking the initial ball. The scalar
derivative is taken on the original trajectory, so estimates on the
moving representatives require no derivatives of the automorphisms.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.ParabolicTheory
open Set Filter PCF.ParabolicTheory.Stability
open scoped Topology

variable {V Z G H X : Type*} {a : Rayleigh V Z} {m : Model H X}
  {q : Observables H X} {φ : ℝ → H} {τ : ℝ}

/-- Weak compactness and normalization of the test space for Lemma 8.2.
Tests are pairs of a metric and a function modulo the constant direction. -/
structure Spectrum [TopologicalSpace V] (a : Rayleigh V Z) : Prop where
  compact : IsCompact a.unitSlice
  lsc : LowerSemicontinuousOn a.pure a.unitSlice
  nonneg : ∀ v, 0 ≤ a.grad v ∧ 0 ≤ a.pure v
  normalize : ∀ v, a.admissible v → 0 < a.grad v →
      ∃ u, a.admissible u ∧ a.grad u = 1 ∧ a.pure u * a.grad v = a.pure v
  kernel : a.kernel

def speed (m : Model H X) (h : H) (x : X) :=
  PCF.velocity (m.F h x) (m.P h x) (m.entropy h)

/-- The velocity used for the spatial estimate is exactly the derivative
of the model potential. Only interior derivatives are needed. -/
theorem model_speed (ht : 0 < τ) (sol : m.Solution φ (Ici 0))
    {δ C : ℝ} (hd : 0 < δ) (hc : 0 ≤ C)
    (bound : ∀ t, τ < t → ∀ x, |speed m (φ t) x| ≤ C * Real.exp (-δ * (t-τ))) :
    Speed (m.potential ∘ φ) (speed m ∘ φ) τ δ C := by
  refine ⟨hd, hc, ?_, ?_, bound⟩
  · intro x t h'
    exact (sol.2 t (ht.le.trans h') x).continuousWithinAt.mono (Ici_subset_Ici.mpr ht.le)
  · intro x t h'
    exact (sol.2 t (ht.le.trans h'.le) x).hasDerivAt (Ici_mem_nhds (ht.trans h'))

/-- Analytic inputs only on the regularized part of one path. `b` is
an error bound evaluated on a possibly different representative at each
time. `test` pairs that metric with its pulled-back normalized velocity. -/
structure DirichletData (a : Rayleigh V Z) (D : ℝ → ℝ) (τ : ℝ) (b : ℝ → ℝ) where
  test : ℝ → V
  energy : ∀ t, τ ≤ t → a.grad (test t) = D t
  mean : ∀ t, τ < t → a.mean (test t) = 0
  futaki : ∀ t, τ < t → ∀ z, a.pairing (test t) z = 0
  continuous : ContinuousOn D (Ici τ)
  variation : ∀ t, τ < t → ∃ d, HasDerivAt D d t ∧
    ∃ w : PCF.ParabolicTheory.Stability.Variation d (a.pure (test t)), |w.tensor| + |w.volume| ≤ b t * D t

theorem DirichletData.damped {D b : ℝ → ℝ} (e : DirichletData a D τ b)
    {c : ℝ} (nn : ∀ t, τ ≤ t → 0 ≤ D t)
    (gap : ∀ v, a.admissible v → c * a.grad v ≤ a.pure v)
    (small : ∀ t, τ ≤ t → b t ≤ c) : Damped D τ c :=
  kinetic a nn e.energy gap e.continuous e.mean e.futaki e.variation
    (fun t ht => small t ht.le)

/-- The full moment hierarchy is optional when a static interpolation
inequality on the compact family is available. -/
structure KineticData (a : Rayleigh V Z) (m : Model H X) (q : Observables H X)
    (φ : ℝ → H) (τ : ℝ) (b : ℝ → ℝ) where
  μ : ℕ → ℝ → ℝ
  first : μ 1 = q.diss ∘ φ
  base : DirichletData a (μ 1) τ b
  moments : Moments μ τ
  sobolev : ∃ k : ℕ, ∃ S : ℝ, 0 ≤ S ∧ ∀ t, τ ≤ t → ∀ x,
    (speed m (φ t) x)^2 ≤ S * (μ 0 t + μ k t)

namespace KineticData
variable {b : ℝ → ℝ} (e : KineticData a m q φ τ b)
include e

theorem damped {c : ℝ} (gap : ∀ v, a.admissible v → c * a.grad v ≤ a.pure v)
    (small : ∀ t, τ ≤ t → b t ≤ c) : Damped (e.μ 1) τ c :=
  e.base.damped (e.moments.nonneg 1) gap small

/-- The uniform Sobolev inequality converts decay of the moments
into a speed estimate with a quarter of the spectral rate. -/
theorem decay (ht : 0 < τ) (sol : m.Solution φ (Ici 0))
    {c : ℝ} (hc : 0 < c) (gap : ∀ v, a.admissible v → c * a.grad v ≤ a.pure v)
    (small : ∀ t, τ ≤ t → b t ≤ c) :
    Tendsto (q.diss ∘ φ) atTop (𝓝 0) ∧
      ∃ C : ℝ, Speed (m.potential ∘ φ) (speed m ∘ φ) τ (c/4) C := by
  have h := e.damped gap small
  obtain ⟨k, S, hs, sob⟩ := e.sobolev
  obtain ⟨C, hC, bound⟩ := e.moments.speed hc h (speed m ∘ φ) k hs sob
  exact ⟨e.first ▸ h.tendsto hc (e.moments.nonneg 1),
    C, model_speed ht sol (by positivity) hC (fun t h' => bound t h'.le)⟩

end KineticData
end PCF.Flow.ParabolicTheory
