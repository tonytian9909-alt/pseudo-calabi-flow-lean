module

public import Kahler.LocalRestrictedForm
import Kahler.Energy.CoverAubinRicci

/-! # Positive potentials and paths on the local primitive atlas

The potentials are functions on the same space. Their unit may be changed
before restricting charts. Paths remain jointly smooth in space and time.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form
open Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} {f g : M → ℝ} {φ : ℝ → M → ℝ}

namespace LocallyKahler
variable [CompactSpace M] (h : G.LocallyKahler)
local notation "B" => Form.metric h.potential

theorem positivePerturbation_iff (hf : a.SmoothScalar f) :
    (B).positivePerturbation f ↔ G.positivePerturbation f :=
  h.restricts_metric.positivePerturbation_iff hf

theorem smoothPotential_iff {d : ℝ} : (B).smoothPotential d f ↔ G.smoothPotential d f :=
  h.restricts_metric.smoothPotential_iff

theorem smoothPath_iff : (B).SmoothPath φ ↔ G.SmoothPath φ :=
  h.restricts_metric.smoothPath_iff

include h

theorem smoothPotential_zero : G.smoothPotential 1 0 :=
  h.smoothPotential_iff.mp (smoothPotential_one_iff.mpr
    ⟨fun _ => contDiffOn_const,_,h.potential.represents_self⟩)

/-- Positivity along the whole closed segment, including both endpoints. -/
theorem smoothPotential_between (hf : G.smoothPotential 1 f) (hg : G.smoothPotential 1 g)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : G.smoothPotential 1 ((1 - t) • f + t • g) := by
  obtain ⟨sf,u,p⟩ := smoothPotential_one_iff.mp (h.smoothPotential_iff.mpr hf)
  obtain ⟨sg,v,q⟩ := smoothPotential_one_iff.mp (h.smoothPotential_iff.mpr hg)
  exact h.smoothPotential_iff.mp (smoothPotential_one_iff.mpr
    ⟨fun i => (contDiffOn_const.mul (sf i)).add (contDiffOn_const.mul (sg i)),_,p.between q ht⟩)

theorem smoothPotential_segment (hf : G.smoothPotential 1 f) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : G.smoothPotential 1 (t • f) := by
  simpa only [smul_zero,zero_add] using h.smoothPotential_between h.smoothPotential_zero hf ht

end LocallyKahler
end Kahler.ComplexCover.Form
