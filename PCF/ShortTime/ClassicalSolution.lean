module

public import PCF.Equation.GeometricSolution
public import PCF.ShortTime.GeometricUniqueness
public import PCF.ShortTime.InitialRegularity

/-! # The smooth initial value problem

Compare scalar solutions directly in the energy gauge. Competitors are
required to solve the pointwise system and be smooth up to time zero.
They need not come with a strong lift or an energy identity.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set
open scoped ContDiff

variable {X κ : Type*} [MetricSpace X] [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {b : a.Potential}
  {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure] {φ : X → ℝ} {U : ℝ → X → ℝ}

structure ClassicalSolution (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (φ : X → ℝ) (U : ℝ → X → ℝ) : Prop where
  initial : U 0 = φ
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => U z.1 (a.e i z.2))
    (Ici 0 ×ˢ (a.e i).source)
  equation : ∀ t ∈ Ici 0, ScalarFlowAt b ν U t (Ici 0)

def UniqueClassical (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (φ : X → ℝ) (U : ℝ → X → ℝ) : Prop :=
  ClassicalSolution b ν φ U ∧ ∀ V, ClassicalSolution b ν φ V → EqOn U V (Ici 0)

theorem ClassicalSolution.rechart_iff {J : Type*} [Fintype J] (r : a.Rechart J) :
    ClassicalSolution (r.pull b) ν φ U ↔ ClassicalSolution b ν φ U :=
  ⟨fun h => ⟨h.initial,(r.joint_iff le_rfl _ U).mp h.smooth,
    fun t ht => (ScalarFlowAt.rechart_iff r b ν U t _).mp (h.equation t ht)⟩,
   fun h => ⟨h.initial,(r.joint_iff le_rfl _ U).mpr h.smooth,
    fun t ht => (ScalarFlowAt.rechart_iff r b ν U t _).mpr (h.equation t ht)⟩⟩

theorem UniqueClassical.of_rechart {J : Type*} [Fintype J] (r : a.Rechart J)
    (h : UniqueClassical (r.pull b) ν φ U) : UniqueClassical b ν φ U :=
  ⟨(ClassicalSolution.rechart_iff r).mp h.1,
    fun V s => h.2 V ((ClassicalSolution.rechart_iff r).mpr s)⟩

variable {H E F : Type*} [CompactSpace X] [Nonempty X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : E →L[ℝ] F} {c : CoverChart H a ι} {u : ℝ → E} {z : E}

/-- The comparison class and conclusion do not mention the strong or
weak spaces, the heat operator or any normalization of the initial energy. -/
theorem CoverChart.GlobalSolution.classical (sol : c.GlobalSolution ν z u)
    (smooth : c.SmoothGeometry) (heat : c.FrozenHeat)
    (geo : GeometricSolution c.family.b ν φ (fun t x => c.ev x (ι (u t))))
    (init : a.SmoothScalar φ) :
    UniqueClassical c.family.b ν φ (fun t x => c.ev x (ι (u t))) := by
  have val : (fun x => c.ev x (ι (u 0))) = φ := geo.initial
  have start : (fun x => c.ev x (ι z)) = φ := by rw [← sol.1,val]
  exact ⟨⟨geo.initial,sol.2.1.smooth_global smooth heat (val.symm ▸ init),geo.equation⟩,
    fun _ h => sol.unique_geometric smooth.background start h.initial h.smooth h.equation⟩

end PCF.Flow
