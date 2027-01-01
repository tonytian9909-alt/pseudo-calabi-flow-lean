module

public import Kahler.FormSlice
public import Kahler.HermitianPullEquiv
public import Kahler.PathDistance.D1Metric

/-! # Properness modulo automorphisms on smooth Kähler potentials

The domain, energy, distance and action are expressed using a single
background form. The automorphism in the pairing is the inverse of
the element acting on potentials. Inversion permutes the component.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory Set Filter

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace X]

namespace Form
variable [TopologicalSpace X] {a : ComplexCover ι κ X} (G : a.Form)

/-- All normalized endpoints of inverse pullbacks, using equality of
Hermitian pairings on the original coordinate domains. -/
def orbitSlice (f : X → ℝ) : Set (X → ℝ) :=
  {g | g ∈ G.energySlice ∧
    ∃ σ ∈ connectedComponentIn a.biholomorphicMaps (ContinuousMap.id X),
      G.pullsPerturbation g f σ}

/-- Only the two endpoints are normalized, as in Tian–Zheng §6.1. -/
def orbitDistance (f : X → ℝ) := sInf (G.distanceL1 0 '' G.orbitSlice f)

/-- Tian–Zheng Definition 6.1, including the global lower bound. -/
def ProperModulo : Prop :=
  (∃ L : ℝ, ∀ f ∈ G.energySlice, L ≤ G.kEnergy f) ∧
    ∀ f : ℕ → X → ℝ, (∀ j, f j ∈ G.energySlice) →
      Tendsto (fun j => G.orbitDistance (f j)) atTop atTop →
      Tendsto (fun j => G.kEnergy (f j)) atTop atTop

end Form

variable [MetricSpace X] [CompactSpace X] {a : ComplexCover ι κ X}
  {b u v : a.Potential} {f g : X → ℝ}

omit [Fintype κ] in
/-- Pass from maps in the identity component to the group indexing
the left action. No solution of a Poisson equation is needed here. -/
theorem Potential.Represents.mem_orbitSlice_iff (p : b.Represents u f)
    (q : b.Represents v g) :
    g ∈ (Form.metric b).orbitSlice f ↔ g ∈ (Form.metric b).energySlice ∧
      ∃ e : a.Aut₀, u.MetricPull v (fun x => e⁻¹ • x) := by
  change (_ ∧ ∃ σ ∈ connectedComponentIn a.biholomorphicMaps (ContinuousMap.id X),
    (Form.metric b).pullsPerturbation g f σ) ↔ _
  rw [← a.aut₀_biholomorphic]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨σ,⟨e,rfl⟩,h⟩
    refine ⟨e⁻¹,?_⟩
    rw [inv_inv]
    exact (p.metricPull_iff_pair q (a.aut₀_complex e)).mpr h
  · rintro ⟨e,h⟩
    exact ⟨_,⟨e⁻¹,rfl⟩,(p.metricPull_iff_pair q (a.aut₀_complex e⁻¹)).mp h⟩

end Kahler.ComplexCover
