module

public import Kahler.FormPotential
public import Kahler.TestForm
public import Kahler.UnitTopPower
public import Kahler.RechartDescent
import Kahler.CoverPartition
import Mathlib.Tactic.Finiteness

/-! # Top exterior powers in a fixed smooth Kähler class

The positive perturbation is tested on the original coefficient matrices.
Its measure is the full top exterior power, before normalization. The
reference mass does not change when passing to a represented potential.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory Set
open scoped ComplexOrder

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]

namespace Form
variable [TopologicalSpace X] {a : ComplexCover ι κ X} {b : a.Potential} {f : X → ℝ}

def positivePerturbation (G : a.Form) (φ : X → ℝ) : Prop :=
  ∀ i y, y ∈ (a.e i).source → (a.testForm G.coeff φ i y).PosDef

theorem positivePerturbation_iff (reg : a.SmoothScalar f) :
    (metric b).positivePerturbation f ↔ b.admissible f := by
  rw [Potential.admissible_iff]
  exact ⟨fun h => ⟨fun i => (reg i).of_le (by simp),h⟩,fun h => h.2⟩

variable [Fintype κ] [MeasurableSpace X]

/-- The full top power of ω + i∂∂̄φ for a positive perturbation. -/
def perturbedVolume (G : a.Form) (φ : X → ℝ) : Measure X :=
  a.wedgeMeasure (a.testForm G.coeff φ) univ

end Form

namespace Potential
variable [MetricSpace X] [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {a : ComplexCover ι κ X} {b u : a.Potential} {f : X → ℝ}

theorem topPower_finite (u : a.Potential) : IsFiniteMeasure u.topPower := by
  have := u.volume_finite MeasureTheory.volume
  rw [topPower, riemannianVolume_eq]
  constructor
  simp only [_root_.smul_apply, smul_eq_mul]
  finiteness

theorem Represents.topMass_eq (rep : b.Represents u f) : u.topMass = b.topMass := by
  rw [topMass, topMass, topPower, topPower, riemannianVolume_eq, riemannianVolume_eq]
  simp only [measureReal_def, _root_.smul_apply,
    rep.mass a.cutoffs MeasureTheory.volume]

variable [Nonempty X]

theorem topPower_of_coeff (u : a.Potential) {θ : κ → (ι → ℂ) → Matrix ι ι ℂ}
    (eq : ∀ i y, y ∈ (a.e i).source → u.metric i y = θ i y) :
    a.wedgeMeasure θ univ = u.topPower := by
  obtain ⟨c,_,_,scale⟩ := a.exists_wedgeScale MeasureTheory.volume
  have pos (i) (y) (hy : y ∈ (a.e i).source) (_ : a.e i y ∈ univ) :
      (θ i y).PosSemidef := by
    rw [← eq i y hy]
    exact (u.positive i y hy).posSemidef
  rw [scale u θ MeasurableSet.univ pos,
    ← u.volume_eq_inVolumeUnits_formVolume MeasureTheory.volume u eq,
    ← scale.metric u, u.wedgeMeasure_eq_topPower]

theorem Represents.perturbedVolume_eq (rep : b.Represents u f) :
    (Form.metric b).perturbedVolume f = u.topPower := by
  refine u.topPower_of_coeff fun i y hy => ?_
  change u.metric i y = b.metric i y + a.hessian f i y
  rw [hessian, rep.gram hy, add_sub_cancel]

end Potential
end Kahler.ComplexCover
