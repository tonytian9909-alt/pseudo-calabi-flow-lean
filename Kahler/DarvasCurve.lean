module

public import Kahler.ChainDistance
public import Kahler.SmoothPotential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Smooth curves and their Darvas length

The ambient paths run through the full space of represented smooth potentials.
No normalization of the Aubin–Mabuchi energy is imposed on the interior of a
path. Integrability of the moving speed is required explicitly. The chain
distance allows finite concatenations and reversal of these smooth curves.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set
open scoped ContDiff

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace X]
  {a : ComplexCover I κ X} (b : a.Potential)

def DarvasPoint (f : X → ℝ) : Prop := a.SmoothScalar f ∧ ∃ u, b.Represents u f

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  (ν : Measure (I → ℂ)) [ν.IsAddHaarMeasure]

structure DarvasPath where
  φ : ℝ → X → ℝ
  u : ℝ → a.Potential
  velocity : ℝ → X → ℝ
  rep : ∀ t ∈ Icc (0 : ℝ) 1, b.Represents (u t) (φ t)
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (I → ℂ) => φ z.1 (a.e i z.2))
    (Icc (0 : ℝ) 1 ×ˢ (a.e i).source)
  deriv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, HasDerivWithinAt (fun s => φ s x) (velocity t x) (Icc 0 1) t
  continuous : ContinuousOn (Function.uncurry velocity) (Icc (0 : ℝ) 1 ×ˢ univ)
  integrable : IntervalIntegrable (fun t => ∫ x, |velocity t x| ∂(u t).probability ν) MeasureTheory.volume 0 1

namespace DarvasPath
variable {b ν} (p : b.DarvasPath ν)

def length := ∫ t in (0 : ℝ)..1, ∫ x, |p.velocity t x| ∂(p.u t).probability ν

theorem nonneg : 0 ≤ p.length :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
    integral_nonneg fun _ => abs_nonneg _

theorem point {t : ℝ} (ht : t ∈ Icc 0 1) : b.DarvasPoint (p.φ t) := by
  refine ⟨fun i => ?_, p.u t, p.rep t ht⟩
  exact (p.smooth i).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => ⟨ht,hz⟩

theorem continuous_velocity {t : ℝ} (ht : t ∈ Icc 0 1) : Continuous (p.velocity t) :=
  p.continuous.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ht,mem_univ _⟩

end DarvasPath

def darvasEdge (f g : X → ℝ) (r : ℝ) : Prop :=
  ∃ p : b.DarvasPath ν, p.φ 0 = f ∧ p.φ 1 = g ∧ p.length = r

def darvasDistance := Chain.distance (b.darvasEdge ν)

theorem darvas_nonneg (f g : X → ℝ) : 0 ≤ b.darvasDistance ν f g :=
  Chain.distance_nonneg _ _ _

@[simp] theorem darvas_diag (f : X → ℝ) : b.darvasDistance ν f f = 0 :=
  Chain.diag _ _

theorem darvas_symm (f g : X → ℝ) : b.darvasDistance ν f g = b.darvasDistance ν g f :=
  Chain.symm _ _ _

end Kahler.ComplexCover.Potential
