module

public import Kahler.WedgeEnergy
public import Kahler.FormConstantScalar
public import Kahler.HolomorphicAtlas
public import Kahler.ClosedForm
public import Kahler.RechartRigidity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Kahler.FormPotentials
import Mathlib.Tactic.Positivity

/-! # Berman–Berndtsson, smooth cscK minimum in a fixed class

Use ddᶜ = i∂∂̄/(2π), as in arXiv:1405.0401, pp. 1–2 and §3, (3.1).
The citation is Corollary 1.2 on two smooth endpoints, with the
two energies evaluated from the same origin by (1.1)–(1.2).
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory Set
open scoped ContDiff Manifold

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι]

namespace Form
variable [TopologicalSpace M] {a : ComplexCover ι κ M} (G : a.Form)

/-- The Ricci form scales inversely with the potential unit. -/
def wedgeConstantScalar (d : ℝ) (F : M → ℝ) : Prop :=
  ∃ s : ℝ, ∀ x, G.wedgeScalar d (d⁻¹ • F) x = s

variable [MeasurableSpace M]

def BermanMinimum : Prop :=
  letI := a.realAtlas
  CompactSpace M → ConnectedSpace M → T2Space M → BorelSpace M → Finite κ →
  IsManifold 𝓘(ℂ,ι → ℂ) ∞ M → 0 < Fintype.card ι → G.IsKahler →
  let d := 2 * Real.pi
  ∀ F H : M → ℝ, G.smoothPotential d F → G.smoothPotential d H →
    G.wedgeConstantScalar d F → G.wedgeEnergy d F ≤ G.wedgeEnergy d H

end Form

namespace Potential.Represents
variable [MetricSpace M] {a : ComplexCover ι κ M} {b u : a.Potential} {f : M → ℝ}
  (p : b.Represents u f) {d : ℝ}
include p

/-- The curvature hypothesis in the variational convention is precisely
the all-chart condition used for uniqueness and for the limiting metric. -/
theorem wedgeConstantScalar_iff (hd : d ≠ 0) :
    (Form.metric b).wedgeConstantScalar d (d • f) ↔ (Form.metric u).ConstantScalar := by
  rw [Form.constantScalar_metric_iff, Form.wedgeConstantScalar, inv_smul_smul₀ hd]
  have eq (x : M) : (Form.metric b).wedgeScalar d f x = u.scalarCurvature x / d :=
    (p.wedgeScalar_eq d x).trans (congrArg (· / d) (p.scalarOf_testForm x))
  constructor
  · rintro ⟨s,cs⟩
    exact ⟨s*d,fun x => (div_eq_iff hd).mp ((eq x).symm.trans (cs x))⟩
  · rintro ⟨s,cs⟩
    exact ⟨s / d,fun x => (eq x).trans (congrArg (· / d) (cs x))⟩

end Potential.Represents

/-- Convert the full-volume inequality to the relative Mabuchi energy
used on every energy slice. The same positive mass works for every pair. -/
theorem Form.BermanMinimum.inClass [MetricSpace M] [CompactSpace M] [Fintype κ]
    [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M} {b : a.Potential}
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (ref : (Form.metric b).BermanMinimum) (hn : 0 < Fintype.card ι) :
    External.ChenTianMinimumIn b ν := by
  intro conn hb u v f g p q sf sg cu
  have hd : 2 * Real.pi ≠ 0 := by positivity
  let := a.realAtlas
  have minimum := ref inferInstance conn inferInstance inferInstance inferInstance
    a.complexAtlas_smooth hn
    (Form.locallyKahler_metric hb).isKahler
    _ _ (p.smoothPotential sf hd) (q.smoothPotential sg hd)
      ((p.wedgeConstantScalar_iff hd).mpr ((Form.constantScalar_metric_iff u).mpr cu))
  have reg := b.regularLogVolume_of_six (fun i => (hb i).of_le (by simp))
  have diff := sub_nonneg.mpr minimum
  rw [p.wedgeEnergy_sub ν q reg hd] at diff
  exact nonneg_of_mul_nonneg_right diff b.topMass_pos

end Kahler.ComplexCover
