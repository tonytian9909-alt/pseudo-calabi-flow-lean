module

public import Kahler.PathDistance.OrbitRetraction
public import Kahler.Energy.MabuchiOrbitEnergy
public import Kahler.PathDistance.OrbitRecenter

/-! # Lifting the projected potential to the identity component

A lift is selected only after projection. The choice may be ambiguous
when the stabilizer of the reference metric is nontrivial.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Form.OrbitProjection

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι]

section
variable [TopologicalSpace M] [CompactSpace M] [T2Space M] [MeasurableSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} (P : G.OrbitProjection)

theorem exists_lift (u : ↥G.energySlice) :
    ∃ σ : a.Aut₀, G.pullsPerturbation (P.point u) 0 σ.val.val.toContinuousMap := by
  obtain ⟨σ,hσ,pull⟩ := (P.mem u).2
  rw [← a.aut₀_biholomorphic] at hσ
  obtain ⟨s,rfl⟩ := hσ
  exact ⟨s,pull⟩

def lift (u : ↥G.energySlice) : a.Aut₀ := (P.exists_lift u).choose

theorem pull (u : ↥G.energySlice) :
    G.pullsPerturbation (P.point u) 0 (P.lift u).val.val.toContinuousMap :=
  (P.exists_lift u).choose_spec

def recenter (u : ↥G.energySlice) : M → ℝ :=
  (u.val - P.point u) ∘ (fun x => (P.lift u)⁻¹ • x)

theorem recenter_fixed (u : ↥G.energySlice) (hu : P.point u = u.val) :
    P.recenter u = 0 := by
  funext x
  simp [recenter, hu]

end

variable [Fintype κ] [MetricSpace M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {a : ComplexCover ι κ M} {G : a.Form} (P : G.OrbitProjection)
  (h : G.LocallyKahler)
include h

/-- The inverse pullback moves the foot to zero and preserves the
distance to the orbit. This holds before using a K-energy comparison. -/
theorem centered (u : ↥G.energySlice) :
    ∃ hw : P.recenter u ∈ G.energySlice, P.point ⟨P.recenter u,hw⟩ = 0 ∧
      G.distanceL2 (P.recenter u) 0 = G.distanceL2 u.val (P.point u) := by
  obtain ⟨hw,near,dist⟩ := h.recenter_nearest u.property (P.mem u) (P.lift u) (P.pull u)
    (P.nearest u)
  exact ⟨hw, (P.eq_iff _ _).mpr ⟨h.self_mem_orbitSlice h.zero_mem_energySlice,near⟩, dist⟩

theorem energy (hn : 0 < Fintype.card ι) (crit : G.ConstantScalar)
    (minimum : G.BermanMinimum) (u : ↥G.energySlice) :
    G.kEnergy (P.recenter u) = G.kEnergy u.val :=
  (h.recenter_of_cscK hn crit minimum u.property (P.mem u).1 (P.lift u) (P.pull u)).2

end Kahler.ComplexCover.Form.OrbitProjection
