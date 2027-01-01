module

public import PCF.Equation.PointwiseFlow
public import PCF.Equation.Pressure
import Kahler.Heat.HeatLinearity
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Moving-mean pressure in Tian–Zheng (6.1)–(6.2)

On a fixed slice, write `F` for the log volume ratio and `c` for its
integral against the moving probability. The involution `p ↦ c - p`
reverses the Poisson source and exchanges the two normalizations.
The scalar path and its time domain stay fixed, including at time zero.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] {a : ComplexCover ι κ X}
  {b u : a.Potential} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {P Q : X → ℝ}

/-- The elliptic part of `ScalarFlowAt`, independent of any trajectory. -/
structure EnergyPressure (b u : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (Q : X → ℝ) : Prop where
  twice : a.Twice Q
  poisson : ∀ x, u.laplacian Q x = (b.frame u x).traceRicci - b.meanScalar ν
  gauge : (∫ x, Q x - b.ratio u x ∂u.probability ν) = 0

/-- Tian–Zheng (6.1) with zero mean in the moving metric. -/
structure MovingPressure (b u : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (P : X → ℝ) : Prop where
  twice : a.Twice P
  poisson : ∀ x, u.laplacian P x = b.meanScalar ν - (b.frame u x).traceRicci
  mean : (∫ x, P x ∂u.probability ν) = 0

section Slice

omit [Fintype κ] [MeasurableSpace X] [BorelSpace X] in
private theorem laplacian_const_sub (u : a.Potential) (c : ℝ) (hq : a.Twice Q) (x : X) :
    u.laplacian (fun y => c - Q y) x = -u.laplacian Q x := by
  have hc : a.Twice (fun _ => c) := fun _ => contDiffOn_const
  simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg, u.laplacian_const, zero_sub] using
    u.laplacian_linear hc hq 1 (-1) x

variable [CompactSpace X] [Nonempty X]

private theorem integrable_moving {f : X → ℝ} (hf : Continuous f) :
    Integrable f (u.probability ν) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem EnergyPressure.mean_eq (h : EnergyPressure b u ν Q) :
    (∫ x, Q x ∂u.probability ν) = ∫ x, b.ratio u x ∂u.probability ν := by
  have zero := h.gauge
  rw [integral_sub (integrable_moving (a.continuous_test h.twice))
    (integrable_moving (b.continuous_ratio u))] at zero
  exact sub_eq_zero.mp zero

theorem EnergyPressure.toMoving (h : EnergyPressure b u ν Q) :
    MovingPressure b u ν (fun x => (∫ y, b.ratio u y ∂u.probability ν) - Q x) where
  twice i := contDiffOn_const.sub (h.twice i)
  poisson x := by rw [laplacian_const_sub u _ h.twice, h.poisson, neg_sub]
  mean := by
    rw [integral_sub (integrable_const _) (integrable_moving (a.continuous_test h.twice)),
      integral_const, probReal_univ, one_smul, h.mean_eq, sub_self]

theorem MovingPressure.toEnergy (h : MovingPressure b u ν P) :
    EnergyPressure b u ν (fun x => (∫ y, b.ratio u y ∂u.probability ν) - P x) where
  twice i := contDiffOn_const.sub (h.twice i)
  poisson x := by rw [laplacian_const_sub u _ h.twice, h.poisson, neg_sub]
  gauge := by
    have hp : Integrable P (u.probability ν) := integrable_moving (a.continuous_test h.twice)
    have hq : Integrable (fun x => (∫ y, b.ratio u y ∂u.probability ν) - P x) (u.probability ν) :=
      (integrable_const _).sub hp
    rw [integral_sub hq (integrable_moving (b.continuous_ratio u)),
      integral_sub (integrable_const _) hp, integral_const, probReal_univ, one_smul, h.mean,
      sub_zero, sub_self]

end Slice

/-- The same potential has velocity `F - Q = F + P - c` for `P = c - Q`. -/
theorem velocity_of_energy_pressure (F c Q : ℝ) : PCF.velocity F (c - Q) c = F - Q := by
  rw [PCF.velocity, ← add_sub_assoc, sub_right_comm, add_sub_cancel_right]

/-- A specified pressure for a given path at one time. The representative
of the moving metric can be chosen independently at each time. -/
def PressureFlowWith (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (φ : ℝ → X → ℝ) (t : ℝ) (I : Set ℝ) (P : X → ℝ) : Prop :=
  ∃ u : a.Potential, b.Represents u (φ t) ∧ MovingPressure b u ν P ∧
    ∀ x, HasDerivWithinAt (fun s => φ s x)
      (PCF.velocity (b.ratio u x) (P x) (∫ y, b.ratio u y ∂u.probability ν)) I t

/-- The pointwise system (6.1)–(6.2) in the moving-mean convention. -/
def PressureFlowAt (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (φ : ℝ → X → ℝ) (t : ℝ) (I : Set ℝ) : Prop :=
  ∃ P, PressureFlowWith b ν φ t I P

variable {φ : ℝ → X → ℝ} {t : ℝ} {I : Set ℝ}

theorem ScalarFlowAt.iff_pressure [CompactSpace X] [Nonempty X] :
    ScalarFlowAt b ν φ t I ↔ PressureFlowAt b ν φ t I := by
  constructor
  · rintro ⟨u,rep,Q,tw,poisson,mean,vel⟩
    have h : EnergyPressure b u ν Q := ⟨tw,poisson,mean⟩
    refine ⟨_,u,rep,h.toMoving,fun x => ?_⟩
    rw [velocity_of_energy_pressure]
    exact vel x
  · rintro ⟨P,u,rep,h,vel⟩
    have q := h.toEnergy
    refine ⟨u,rep,_,q.twice,q.poisson,q.gauge,fun x => ?_⟩
    rw [← velocity_of_energy_pressure, sub_sub_cancel]
    exact vel x

/-- The derivative fixes the pressure even for different representatives
of the same slice. No connectedness or Poisson uniqueness is needed. -/
theorem PressureFlowWith.unique (h : PressureFlowWith b ν φ t I P)
    (k : PressureFlowWith b ν φ t I Q) (ht : UniqueDiffWithinAt ℝ I t) : P = Q := by
  obtain ⟨u,hu,_,du⟩ := h
  obtain ⟨v,hv,_,dv⟩ := k
  have z := hu.zero_of_same hv
  funext x
  have e := ht.eq_deriv _ (du x) (dv x)
  rw [z.ratio_eq_of_zero b, z.probability_eq_of_zero ν, PCF.velocity, PCF.velocity] at e
  exact add_left_cancel (sub_left_inj.mp e)

theorem PressureFlowAt.existsUnique (h : PressureFlowAt b ν φ t (Ici 0)) (ht : t ∈ Ici 0) :
    ∃! P, PressureFlowWith b ν φ t (Ici 0) P := by
  obtain ⟨P,hP⟩ := h
  exact ⟨P,hP,fun _ hQ => hQ.unique hP (uniqueDiffOn_Ici _ t ht)⟩

end PCF.Flow
