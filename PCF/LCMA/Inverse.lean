module
public import PCF.LCMA.HeatSupport
public import Kahler.SegmentComparison
import Kahler.CoverAubinCocycleSegment
import Mathlib.Tactic.Positivity

/-! # Uniform comparison for the implicit metrics

Only scalar Poisson problems on the actual segments are needed. Their
solution bounds need not be uniform as the underlying slice varies.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler ComplexCover MeasureTheory Set

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {B : ℝ} {d : Family H X} {p : H → b.SameClass}

def AuxiliaryPoisson (p : H → b.SameClass) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] : Prop :=
  ∀ h, ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ k : a.Potential,
    k.Represents (p h).val (fun x => -s * b.ratio k x) →
      ∀ t ∈ Icc (0 : ℝ) 1, b.PoissonTests (k.segment (p h).val t) ν

theorem AuxiliaryPoisson.green (sol : AuxiliaryPoisson p ν) (w : a.Partition)
    (pi : UniformMovingPoincare (b.energyFamily w ν))
    (density : ∀ h, b.ratio (p h).val = d.F h) (hb : 0 ≤ B) : UniformGreen d p ν B := by
  refine ⟨2*Real.exp B*B,by positivity,?_⟩
  intro h hf s hs hi k step
  obtain ⟨_,rep⟩ := (p h).property
  have key := rep.symm.diff step.symm
  have fu : ∀ x, |b.ratio (p h).val x| ≤ B := by rw [density]; exact hf
  have fk := step.implicit_density hs fu
  rw [mul_assoc (2 * Real.exp B) B s]
  exact key.green_comparison w step pi (sol h s hs hi k step)
    (fun x => (abs_le.mp (fk x)).1) (fun x => (abs_le.mp (fu x)).1)
    (fun x => by
      rw [abs_mul,abs_neg,abs_of_pos hs,mul_comm B s]
      exact mul_le_mul_of_nonneg_left (fk x) hs.le) (mul_nonneg hb hs.le)

end PCF.LCMA
