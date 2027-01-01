module

public import PCF.ShortTime.ClassicalSolution
public import PCF.Equation.CurvatureEquation
public import PCF.Equation.PressureGauge
public import Kahler.ClosedAubinVariation
public import Kahler.RepresentedOperators
import Mathlib.Tactic.Choose

/-! # Smooth pseudo-Calabi paths and energy levels

Equation (6.4) by itself leaves the time-dependent additive constant
free. On a fixed energy level the first variation removes that freedom,
also at the initial endpoint. The velocity, moving pressure and local
representatives need no a priori continuity in time.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set
open scoped ContDiff

variable {X κ : Type*} [MetricSpace X] [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {b : a.Potential}
  {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure] {U : ℝ → X → ℝ} {E : ℝ} {I : Set ℝ}

structure CurvaturePath (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (U : ℝ → X → ℝ) (I : Set ℝ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => U z.1 (a.e i z.2))
    (I ×ˢ (a.e i).source)
  equation : ∀ t ∈ I, ∃ u v, CurvatureAt b ν U t I u v

/-- The value is independent of how local potentials are extended off chart sources. -/
def EnergyLevel (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (U : ℝ → X → ℝ) (I : Set ℝ) (E : ℝ) : Prop :=
  ∀ t ∈ I, ∀ u, b.Represents u (U t) → b.aubinMabuchi ν u (U t) = E

theorem CurvaturePath.representatives (h : CurvaturePath b ν U I) :
    ∃ (u : ℝ → a.Potential) (v : ℝ → X → ℝ),
      ∀ t ∈ I, CurvatureAt b ν U t I (u t) (v t) := by
  let : Nonempty a.Potential := ⟨b⟩
  choose! u v eq using h.equation
  exact ⟨u,v,eq⟩

theorem ClassicalSolution.curvature {φ : X → ℝ} (h : ClassicalSolution b ν φ U) :
    CurvaturePath b ν U (Ici 0) := by
  refine ⟨h.smooth,fun t ht => ?_⟩
  obtain ⟨u,v,e,_⟩ := ScalarFlowAt.iff_curvature.mp (h.equation t ht)
  exact ⟨u,v,e⟩

variable [CompactSpace X] [Nonempty X]

theorem CurvaturePath.scalar (h : CurvaturePath b ν U I)
    (cv : Convex ℝ I) (unique : UniqueDiffOn ℝ I) (energy : EnergyLevel b ν U I E) :
    ∀ t ∈ I, ScalarFlowAt b ν U t I := by
  obtain ⟨u,v,eq⟩ := h.representatives
  have rep := fun t ht => (eq t ht).represented
  intro t ht
  apply (eq t ht).scalar
  have d := b.aubinMabuchi_derivWithin_of_joint ν cv unique rep
    (fun i => (h.smooth i).of_le (by simp)) ht (eq t ht).velocity
  exact (unique t ht).eq_deriv _ d ((hasDerivWithinAt_const t I E).congr_of_mem
    (fun s hs => energy s hs _ (rep s hs)) ht)

theorem CurvaturePath.classical (h : CurvaturePath b ν U (Ici 0))
    (energy : EnergyLevel b ν U (Ici 0) E) : ClassicalSolution b ν (U 0) U :=
  ⟨rfl,h.smooth,h.scalar (convex_Ici _) (uniqueDiffOn_Ici _) energy⟩

/-- Pointwise pressure solutions preserve energy even without a
pre-existing strong lift or a time regularity hypothesis for Q. -/
theorem ClassicalSolution.energyLevel {φ : X → ℝ} (h : ClassicalSolution b ν φ U)
    {u₀ : a.Potential} (p : b.Represents u₀ (U 0)) :
    EnergyLevel b ν U (Ici 0) (b.aubinMabuchi ν u₀ (U 0)) := by
  let : Nonempty a.Potential := ⟨b⟩
  choose! u v eq zero using fun t ht => ScalarFlowAt.iff_curvature.mp (h.equation t ht)
  have rep := fun t ht => (eq t ht).represented
  let f := fun t => b.aubinMabuchi ν (u t) (U t)
  have d (t) (ht : t ∈ Ici (0:ℝ)) : HasDerivWithinAt f 0 (Ici 0) t := by
    have dh := b.aubinMabuchi_deriv_Ici ν rep h.smooth ht (eq t ht).velocity
    rw [zero t ht] at dh
    exact dh
  intro t ht z q
  have e := constant_of_has_deriv_right_zero (f := f) (a := 0) (b := t)
    (fun r hr => (d r hr.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun r hr => (d r hr.1).mono (Ici_subset_Ici.mpr hr.1)) t (right_mem_Icc.mpr ht)
  exact ((q.zero_of_same (rep t ht)).aubinMabuchi_eq_of_zero b ν _).trans
    (e.trans (((rep 0 self_mem_Ici).zero_of_same p).aubinMabuchi_eq_of_zero b ν _))

theorem curvature_iff_classical :
    (CurvaturePath b ν U (Ici 0) ∧ EnergyLevel b ν U (Ici 0) E) ↔
      ClassicalSolution b ν (U 0) U ∧
        ∃ u₀, b.Represents u₀ (U 0) ∧ b.aubinMabuchi ν u₀ (U 0) = E := by
  constructor
  · rintro ⟨h,level⟩
    obtain ⟨u,_,eq⟩ := h.equation 0 self_mem_Ici
    exact ⟨h.classical level,u,eq.represented,level 0 self_mem_Ici u eq.represented⟩
  · rintro ⟨h,u,p,rfl⟩
    exact ⟨h.curvature,h.energyLevel p⟩

theorem CurvaturePath.pressure (h : CurvaturePath b ν U (Ici 0)) (level : EnergyLevel b ν U (Ici 0) E)
    (t : ℝ) (ht : t ∈ Ici 0) :
    ∃! P, PressureFlowWith b ν U t (Ici 0) P :=
  (ScalarFlowAt.iff_pressure.mp ((h.classical level).equation t ht)).existsUnique ht

/-- Formulas (6.1)–(6.2) and (6.4) give exactly the same smooth
normalized paths. In the pressure formulation only the initial energy
is prescribed. Existence suffices there, and the pressure is unique. -/
theorem curvature_iff_pressure :
    (CurvaturePath b ν U (Ici 0) ∧ EnergyLevel b ν U (Ici 0) E) ↔
      (∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => U z.1 (a.e i z.2))
        (Ici 0 ×ˢ (a.e i).source)) ∧
      (∃ u₀, b.Represents u₀ (U 0) ∧ b.aubinMabuchi ν u₀ (U 0) = E) ∧
      ∀ t ∈ Ici 0, PressureFlowAt b ν U t (Ici 0) := by
  rw [curvature_iff_classical]
  constructor
  · rintro ⟨h,init⟩
    exact ⟨h.smooth,init,fun t ht => ScalarFlowAt.iff_pressure.mp (h.equation t ht)⟩
  · rintro ⟨smooth,init,eq⟩
    exact ⟨⟨rfl,smooth,fun t ht => ScalarFlowAt.iff_pressure.mpr (eq t ht)⟩,init⟩

end PCF.Flow
