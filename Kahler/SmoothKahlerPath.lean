module

public import Kahler.PerturbedVolume
public import Kahler.JointAtlas
public import Kahler.CompatibleRegularity

/-! # Jointly smooth paths in the space of Kähler potentials

The time domain is the whole line. Positivity in the original charts is
enough to recover the family of represented metrics. There is no gauge
condition on a path or any of its slices.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form
open Set TimeIntegral
open scoped Manifold ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} {b : a.Potential} {φ : ℝ → M → ℝ}

structure SmoothPath (G : a.Form) (φ : ℝ → M → ℝ) : Prop where
  smooth :
    letI := a.realAtlas
    ContMDiff (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ι → ℂ)) 𝓘(ℝ,ℝ) ∞ (Function.uncurry φ)
  positive : ∀ t, G.positivePerturbation (φ t)

namespace SmoothPath

theorem charts (h : G.SmoothPath φ) (i : κ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (ι → ℂ) => φ z.1 (a.e i z.2))
      (univ ×ˢ (a.e i).source) := by
  let := a.realAtlas
  exact (a.joint_contMDiffOn_iff le_rfl univ (Function.uncurry φ)).mp
    h.smooth.contMDiffOn i

theorem slice (h : G.SmoothPath φ) (t : ℝ) : a.SmoothScalar (φ t) :=
  regular_slice (u := φ) h.charts (mem_univ t)

theorem represents (h : (metric b).SmoothPath φ) :
    ∃ u : ℝ → a.Potential, ∀ t, b.Represents (u t) (φ t) := by
  choose u rep using fun t => (positivePerturbation_iff (h.slice t)).mp (h.positive t)
  exact ⟨u,rep⟩

theorem velocity (h : G.SmoothPath φ) (t : ℝ) :
    Continuous (speed φ t) ∧ ∀ x, HasDerivAt (fun s => φ s x) (speed φ t x) t := by
  have reg := a.time_regular (φ := φ) (I := univ) fun i => by
    rw [interior_univ]
    exact (h.charts i).of_le (by simp)
  have ht : t ∈ interior (univ : Set ℝ) := by simp
  exact ⟨TimeIntegral.slice reg.2.1 ht,fun x => (reg.2.2 t ht x).hasDerivAt⟩

end SmoothPath
end Kahler.ComplexCover.Form
