module

public import Kahler.PathDistance.D1Curve
public import Kahler.JointBoundary
public import Kahler.CoverPartition

/-! # Intrinsic description of admissible smooth curves

Joint smoothness of the potentials and positivity at each time suffice.
The one-sided time derivatives vary continuously up to both endpoints,
and continuity of the moving volume density gives genuine integrability
of the absolute speed.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set
open scoped ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M] [Fintype κ]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  {a : ComplexCover ι κ M} (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- A family of integrands can depend jointly on time and position. -/
theorem continuous_integral_of_joint {D : Set ℝ} {u : ℝ → a.Potential} {φ : ℝ → M → ℝ}
    (rep : ∀ t ∈ D, b.Represents (u t) (φ t))
    (reg : ∀ i, ContDiffOn ℝ 2 (fun z : ℝ × (ι → ℂ) => φ z.1 (a.e i z.2))
      (D ×ˢ (a.e i).source))
    {f : ℝ → M → ℝ} (hf : ContinuousOn (Function.uncurry f) (D ×ˢ univ)) :
    ContinuousOn (fun t => ∫ x, f t x ∂(u t).probability ν) D := by
  have c : ContinuousOn (Function.uncurry fun t x => Real.exp (b.ratio (u t) x) * f t x)
      (D ×ˢ univ) := (joint_density rep reg).mul hf
  refine (continuousOn_integral_of_compact_support (μ := b.probability ν) isCompact_univ c
    (fun _ _ _ hx => absurd (mem_univ _) hx)).congr fun t ht => ?_
  rw [(rep t ht).probability_ratio a.cutoffs ν]
  exact integral_exp_density (b.continuous_ratio _) (f t)

/-- The derivative and integrability fields of a Darvas path carry no
additional restriction on a jointly smooth family. -/
def DarvasPath.of_smooth (φ : ℝ → M → ℝ) (u : ℝ → a.Potential)
    (rep : ∀ t ∈ Icc (0:ℝ) 1, b.Represents (u t) (φ t))
    (reg : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (ι → ℂ) => φ z.1 (a.e i z.2))
      (Icc (0:ℝ) 1 ×ˢ (a.e i).source)) : b.DarvasPath ν := by
  have vel := a.time_regular_within (φ := φ) (uniqueDiffOn_Icc zero_lt_one)
    (fun i => (reg i).of_le (by simp))
  let v (t : ℝ) (x : M) := derivWithin (fun s => φ s x) (Icc 0 1) t
  refine ⟨φ,u,v,rep,reg,vel.2,vel.1,?_⟩
  have ct := b.continuous_integral_of_joint ν rep (fun i => (reg i).of_le (by simp))
    (f := fun t x => |v t x|) vel.1.abs
  rw [← uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] at ct
  exact ct.intervalIntegrable

theorem darvasEdge_iff {f g : M → ℝ} {r : ℝ} :
    b.darvasEdge ν f g r ↔ ∃ (φ : ℝ → M → ℝ) (u : ℝ → a.Potential),
      φ 0 = f ∧ φ 1 = g ∧
      (∀ t ∈ Icc (0:ℝ) 1, b.Represents (u t) (φ t)) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (ι → ℂ) => φ z.1 (a.e i z.2))
        (Icc (0:ℝ) 1 ×ˢ (a.e i).source)) ∧
      (∫ t in (0:ℝ)..1, ∫ x, |derivWithin (fun s => φ s x) (Icc 0 1) t|
        ∂(u t).probability ν) = r := by
  constructor
  · rintro ⟨p,start,finish,rfl⟩
    refine ⟨p.φ,p.u,start,finish,p.rep,p.smooth,intervalIntegral.integral_congr ?_⟩
    rw [uIcc_of_le zero_le_one]
    intro t ht
    apply integral_congr_ae
    exact ae_of_all _ fun x => congrArg abs
      ((p.deriv t ht x).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht))
  · rintro ⟨φ,u,start,finish,rep,reg,len⟩
    exact ⟨DarvasPath.of_smooth b ν φ u rep reg,start,finish,len⟩

end Kahler.ComplexCover.Potential
