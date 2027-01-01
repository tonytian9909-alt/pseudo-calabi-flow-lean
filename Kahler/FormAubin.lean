module

public import Kahler.FormSlice
public import Kahler.Energy.CoverAubin

/-! # Aubin's I and J on smooth Kähler potentials

Both endpoint means are in units of the original class volume. The
comparison and the gradient bound hold before imposing an energy gauge.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace M]

namespace Form
variable [TopologicalSpace M] {a : ComplexCover ι κ M} (G : a.Form)

def aubinI (φ : M → ℝ) := G.meanAt 0 φ - G.meanAt φ φ

def aubinJ (φ : M → ℝ) := G.meanAt 0 φ - G.aubinEnergy φ

omit [Fintype κ] in
theorem aubin_gap (φ : M → ℝ) :
    G.aubinI φ - G.aubinJ φ = G.aubinEnergy φ - G.meanAt φ φ :=
  sub_sub_sub_cancel_left _ _ _

end Form

variable [MetricSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  {a : ComplexCover ι κ M} {b u : a.Potential} {φ : M → ℝ}
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

namespace Potential.Represents
variable (p : b.Represents u φ)
include p

theorem aubinJ_eq :
    (Form.metric b).aubinJ φ = (∫ x, φ x ∂b.probability ν) - b.aubinMabuchi ν u φ := by
  rw [Form.aubinJ, b.represents_self.meanAt_eq ν, p.aubinEnergy_eq ν]

theorem aubin_gap_eq :
    (Form.metric b).aubinI φ - (Form.metric b).aubinJ φ =
      b.aubinMabuchi ν u φ - (∫ x, φ x ∂u.probability ν) := by
  rw [Form.aubin_gap, p.meanAt_eq ν, p.aubinEnergy_eq ν]

/-- Tian–Zheng (6.9)–(6.10), including the two endpoint signs. -/
theorem aubin_comparison (hn : 0 < Fintype.card ι) :
    let G := Form.metric b
    let n := (Fintype.card ι : ℝ)
    0 ≤ G.aubinJ φ ∧ G.aubinJ φ ≤ n * (G.aubinI φ - G.aubinJ φ) ∧
    0 ≤ G.aubinI φ - G.aubinJ φ ∧ G.aubinI φ - G.aubinJ φ ≤ n * G.aubinJ φ ∧
    u.dirichlet ν φ ≤ (n+1) * (G.aubinI φ - G.aubinJ φ) := by
  dsimp only
  rw [p.aubin_gap_eq ν, p.aubinJ_eq ν]
  obtain ⟨lo,hi⟩ := p.energy_bounds a.cutoffs ν
  obtain ⟨left,right,grad⟩ := p.aubin_bounds a.cutoffs ν hn
  exact ⟨sub_nonneg.mpr hi,left,sub_nonneg.mpr lo,right,grad⟩

theorem aubinJ_le_sup (z : b.aubinMabuchi ν u φ = 0) :
    0 ≤ (Form.metric b).aubinJ φ ∧ (Form.metric b).aubinJ φ ≤ ⨆ x, φ x := by
  rw [p.aubinJ_eq ν, z, sub_zero]
  have reg := a.continuous_test p.twice
  have int := reg.integrable_of_hasCompactSupport (μ := b.probability ν)
    (HasCompactSupport.of_compactSpace _)
  refine ⟨z.symm.le.trans (p.energy_bounds a.cutoffs ν).2,?_⟩
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono int (integrable_const (⨆ x, φ x))
      (fun x => le_ciSup (isCompact_range reg).bddAbove x)

end Potential.Represents
end Kahler.ComplexCover
