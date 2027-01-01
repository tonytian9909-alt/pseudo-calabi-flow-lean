module

public import Kahler.OriginalEnergySlice
public import PCF.Flow.ManifoldTheorems
import PCF.C0Estimate.MomentPath

/-! # The energy slice of the tangent flow

The evolving potential and its limit are the unique representatives
in the original energy slice. Both statements include the additive
constant even though the equality of matrices alone cannot detect it.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
  {g g₀ : HermitianField (Fin n) X} {h : g.IsKahler}
  {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure] {U : ℝ → X → ℝ}
  {m : ℝ → HermitianField (Fin n) X}

local notation "H" => h.toForm.locallyKahler
variable {gLim : HermitianField (Fin n) X} {ψ φ : X → ℝ}

theorem TangentFlow.curvaturePath (flow : TangentFlow h ν g₀ m U) :
    letI := (H).potential.chartMetric
    CurvaturePath (H).potential ν U (Ici 0) := by
  let := (H).potential.chartMetric
  refine ⟨(H).compatible.symm.joint (u := U) le_rfl
    ((ComplexCover.manifold_joint_iff le_rfl (Ici 0) U).mp flow.potential),fun t ht => ?_⟩
  obtain ⟨u,v,eq,_⟩ := ScalarFlowAt.iff_curvature.mp
    (ScalarFlowAt.iff_pressure.mpr (flow.pressure t ht).exists)
  exact ⟨u,v,eq⟩

theorem TangentFlow.mem_energySlice (flow : TangentFlow h ν g₀ m U) {t : ℝ} (ht : 0 ≤ t) :
    U t ∈ g.toForm.energySlice := by
  let := (H).potential.chartMetric
  rw [← (H).energySlice_eq,NormalizedChart.energySlice_eq _ ν]
  exact NormalizedChart.mem_potentials flow.curvaturePath flow.normalized ht

theorem TangentLimit.mem_energySlice (lim : TangentLimit h ν m U gLim ψ) :
    ψ ∈ g.toForm.energySlice := by
  let := (H).potential.chartMetric
  rw [← (H).energySlice_eq,ComplexCover.Form.mem_energySlice_iff ν]
  exact ⟨(H).compatible.smoothScalar_iff.mpr
    (ComplexCover.smoothScalar_of_contMDiff lim.smooth),lim.normalized⟩

local notation "W" => Fin n → ℂ
local notation "D" => ComplexCover.fullAtlas (Fin n) X

include h in
private theorem normalized_iff {k : HermitianField (Fin n) X} (mem : ψ ∈ g.toForm.energySlice)
    (eq : ∀ i y, y ∈ (chartAt (W) i).target →
      k.matrix i y = g.matrix i y + (D).hessian ψ i y) :
    φ = ψ ↔ φ ∈ g.toForm.energySlice ∧ ∀ i y, y ∈ (chartAt (W) i).target →
      k.matrix i y = g.matrix i y + (D).hessian φ i y := by
  refine ⟨fun e => e.symm ▸ And.intro mem eq,fun ⟨hf,same⟩ => ?_⟩
  exact (H).eq_of_testForm_eq hf.1 mem.1
    (fun i y hy => (same i.val y hy).symm.trans (eq i.val y hy)) (hf.2.trans mem.2.symm)

theorem TangentFlow.potential_iff (flow : TangentFlow h ν g₀ m U) {t : ℝ} (ht : 0 ≤ t) :
    φ = U t ↔ φ ∈ g.toForm.energySlice ∧ ∀ i y, y ∈ (chartAt (W) i).target →
      (m t).matrix i y = g.matrix i y + (D).hessian φ i y :=
  normalized_iff (h := h) (flow.mem_energySlice ht) (flow.matrix t ht)

theorem TangentLimit.potential_iff (lim : TangentLimit h ν m U gLim ψ) :
    φ = ψ ↔ φ ∈ g.toForm.energySlice ∧ ∀ i y, y ∈ (chartAt (W) i).target →
      gLim.matrix i y = g.matrix i y + (D).hessian φ i y :=
  normalized_iff (h := h) lim.mem_energySlice lim.matrix

end PCF.Flow
