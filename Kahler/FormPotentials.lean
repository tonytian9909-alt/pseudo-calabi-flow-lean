module

public import Kahler.PerturbedVolume
public import Kahler.AtlasSmooth
import Kahler.RealDifferential

/-! # Smooth positive perturbations of a fixed form

The scalar function in geometric units gives a positive perturbation
exactly when it has a representative on the original atlas. Changing
the potential unit rescales the argument of the test.
-/
@[expose] public section
namespace Kahler.ComplexCover
open scoped ContDiff Manifold

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u : a.Potential} {f : M → ℝ}

namespace Form
variable (G : a.Form)

/-- The smooth Kähler potentials for ddᶜ = i∂∂̄/d. -/
def smoothPotential (d : ℝ) (F : M → ℝ) : Prop :=
  letI := a.realAtlas
  ContMDiff 𝓘(ℝ,ι → ℂ) 𝓘(ℝ) ∞ F ∧ G.positivePerturbation (d⁻¹ • F)

theorem smoothPotential_one_iff :
    (metric b).smoothPotential 1 f ↔ a.SmoothScalar f ∧ b.admissible f := by
  let := a.realAtlas
  rw [smoothPotential, inv_one, one_smul]
  constructor
  · rintro ⟨sm,pos⟩
    have reg : a.SmoothScalar f :=
      fun i => contMDiffOn_iff_contDiffOn.mp (sm.comp_contMDiffOn (a.contMDiffOn_param_smooth i))
    exact ⟨reg,(positivePerturbation_iff reg).mp pos⟩
  · rintro ⟨reg,pos⟩
    exact ⟨contMDiff_of_charts reg,(positivePerturbation_iff reg).mpr pos⟩

end Form

namespace Potential.Represents
variable (p : b.Represents u f) {d : ℝ}
include p

theorem smoothPotential (hf : a.SmoothScalar f) (hd : d ≠ 0) :
    (Form.metric b).smoothPotential d (d • f) := by
  let := a.realAtlas
  refine ⟨contMDiff_of_charts (a := a) (fun i => ?_),?_⟩
  · exact contDiffOn_const.mul (hf i)
  · rw [inv_smul_smul₀ hd]
    exact (Form.positivePerturbation_iff hf).mpr ⟨u,p⟩

end Potential.Represents
end Kahler.ComplexCover
