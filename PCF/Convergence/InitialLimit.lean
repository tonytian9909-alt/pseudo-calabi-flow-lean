module

public import PCF.Convergence.GeometricLimit
public import Kahler.SpatialPath
public import Kahler.InitialRate

/-! # Initial regularity and the time range of convergence

The limiting representative is selected only once. A positive starting
time is always available. At time zero we use spatial smoothness on the
first closed interval, with no condition on temporal derivatives.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set

variable {X κ : Type*} [MetricSpace X] [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {b : a.Potential}
  {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure] {U : ℝ → X → ℝ}
  {φ : X → ℝ} {E₀ : ℝ}

def startTimes (a : ComplexCover (Fin n) κ X) (φ : X → ℝ) : Set ℝ :=
  {s | 0 < s ∨ s = 0 ∧ a.SmoothScalar φ}

omit [Fintype κ] [MeasurableSpace X] [BorelSpace X] in
theorem startTimes_smooth (h : a.SmoothScalar φ) : startTimes a φ = Ici 0 := by
  ext s
  simp [startTimes, h, le_iff_lt_or_eq, eq_comm]

theorem CscKLimitOn.mono {S D : Set ℝ} (h : CscKLimitOn b ν U E₀ S) (sub : D ⊆ S) :
    CscKLimitOn b ν U E₀ D := by
  obtain ⟨ψ,v,p,g,r,c,e,δ,d,rate⟩ := h
  exact ⟨ψ,v,p,g,r,c,e,δ,d,fun t ht => rate t (sub ht)⟩

theorem CscKLimit.with_initial [CompactSpace X] (limit : CscKLimit b ν U E₀)
    (flow : GeometricSolution b ν φ U)
    (initial : a.SmoothScalar φ → a.SpatiallySmoothOn U (Icc 0 1)) :
    CscKLimitOn b ν U E₀ (startTimes a φ) := by
  obtain ⟨ψ,v,rep,sm,reg,csc,energy,δ,hd,rate⟩ := limit
  refine ⟨ψ,v,rep,sm,reg,csc,energy,δ,hd,?_⟩
  rintro s (hs | ⟨rfl,smooth⟩)
  · exact rate s hs
  have h := (initial smooth).sub (.const sm)
  exact (rate 1 one_pos).from_zero hd (fun _ ht => h.slice ht)
    ((flow.continuous.mono (prod_mono Icc_subset_Ici_self Subset.rfl)).sub
      ((a.continuous_test rep.twice).comp continuous_snd).continuousOn) h.derivatives

end PCF.Flow
