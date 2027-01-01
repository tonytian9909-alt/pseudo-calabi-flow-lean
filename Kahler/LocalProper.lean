module

public import Kahler.FormProper
public import Kahler.PathDistance.LocalD1Metric
public import Kahler.LocalFormEnergy
public import Kahler.LocalOrbitPull

/-! # Properness on the prescribed background form

The same normalized functions, group elements and sequences witness
both formulations. The lower bound and the diverging distances agree
exactly, with no rescaling or choice of minimizing automorphisms.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form.LocallyKahler
open MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [TopologicalSpace M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} (h : G.LocallyKahler) {f g : M → ℝ}
local notation "B" => Form.metric h.potential

theorem orbitSlice_eq (hf : a.SmoothScalar f) :
    (B).orbitSlice f = G.orbitSlice f := by
  ext v
  simp only [orbitSlice,mem_ofPred_eq,h.energySlice_eq,h.biholomorphicMaps_eq]
  exact and_congr_right fun hv => exists_congr fun _ => and_congr_right fun hσ =>
    h.pullsPerturbation_iff hf hv.1.charts hσ

theorem orbitDistance_eq (hf : a.SmoothScalar f) :
    (B).orbitDistance f = G.orbitDistance f := by
  have d : (B).distanceL1 0 = G.distanceL1 0 := funext (h.distanceL1_eq 0)
  rw [orbitDistance,orbitDistance,d,h.orbitSlice_eq hf]

/-- Tian–Zheng Definition 6.1 on the original atlas is equivalent to
the condition on the finite atlas of local Kähler potentials. -/
theorem properModulo_iff : (B).ProperModulo ↔ G.ProperModulo := by
  rw [ProperModulo,ProperModulo,h.energySlice_eq]
  refine and_congr (exists_congr fun _ => forall_congr' fun _ => forall_congr' fun hf => ?_)
    (forall_congr' fun u => forall_congr' fun hu => ?_)
  · rw [h.kEnergy_eq hf.1]
  · have d : (fun j => (B).orbitDistance (u j)) = fun j => G.orbitDistance (u j) :=
      funext fun j => h.orbitDistance_eq (hu j).1.charts
    have e : (fun j => (B).kEnergy (u j)) = fun j => G.kEnergy (u j) :=
      funext fun j => h.kEnergy_eq (hu j).1
    rw [d,e]

end Kahler.ComplexCover.Form.LocallyKahler
