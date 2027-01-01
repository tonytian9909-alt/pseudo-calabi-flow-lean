module

public import Kahler.DirichletWeak
public import Kahler.WeakDifferentialUnique

/-! # Compatibility and uniqueness of energy differentials -/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set
open scoped ENNReal
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} (b : a.Potential) (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (g : b.SameClass)
  (i : κ) {U D : Set (ι → ℂ)} (op : IsOpen U) (hd : IsCompact (closure U))
  (sub : closure U ⊆ (a.e i).source)
local notation "W" => (ι → ℂ)
local notation "core" => b.dirichletCore w ν g
local notation "V" => EnergyCore.Space (core)

theorem chartDifferential_unique (u : V) {f : X → ℝ}
    (hf : (core).inclusion u =ᵐ[b.probability ν] f)
    {G : W → W →L[ℝ] ℝ} (m : MemLp G 2 (ν.restrict U))
    (h : HasWeakDifferentialOn ν U (f ∘ a.e i) G) :
    b.chartDifferential w ν g i op hd sub u =ᵐ[ν.restrict U] G := by
  have val := b.chart_ae ν i op hd sub hf
  exact ((b.weak_chartDifferential w ν g i op hd sub u).congr val
    Filter.EventuallyEq.rfl).ae_eq op h (Lp.memLp _) m

/-- Restricting to a smaller open region yields the same L² differential. -/
theorem chartDifferential_restrict
    (openD : IsOpen D) (compact : IsCompact (closure D)) (inside : closure D ⊆ (a.e i).source)
    (inc : U ⊆ D) (u : V) :
    b.chartDifferential w ν g i op hd sub u =ᵐ[ν.restrict U]
      b.chartDifferential w ν g i openD compact inside u := by
  have dom : ν.restrict U ≤ ν.restrict D := Measure.restrict_mono inc le_rfl
  have le : ν.restrict U ≤ (1 : ℝ≥0∞) • ν.restrict D := by simpa using dom
  let R : Lp (W →L[ℝ] ℝ) 2 (ν.restrict D) →L[ℝ] Lp (W →L[ℝ] ℝ) 2 (ν.restrict U) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top le
  have eq (f : Lp (W →L[ℝ] ℝ) 2 (ν.restrict D)) :
      R f =ᵐ[ν.restrict U] f := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top le f
  have e : b.chartDifferential w ν g i op hd sub u =
      R (b.chartDifferential w ν g i openD compact inside u) := by
    refine isClosed_property (core).denseRange_ofTest
      (isClosed_eq (b.chartDifferential w ν g i op hd sub).continuous
        (R.continuous.comp (b.chartDifferential w ν g i openD compact inside).continuous)) ?_ u
    intro ξ
    simp only [Function.comp_apply,chartDifferential_ofTest]
    exact Lp.ext ((testDifferential_ae ν i op hd sub ξ).trans
      ((eq _).trans ((testDifferential_ae ν i openD compact inside ξ).filter_mono
        (ae_mono dom))).symm)
  rw [e]
  exact eq _

end Kahler.ComplexCover.Potential
