module

public import Kahler.FundamentalVolume
public import Kahler.CoverVolume
import Mathlib.Tactic.Positivity

/-! # The positive part of a top wedge on a finite complex cover

Use the same choice of chart as for pointwise tests. This choice depends
only on which chart domains contain a point, so its fibers are measurable.
No regularity or agreement on overlaps is needed to define the measure.
-/
@[expose] public section
noncomputable section
namespace Kahler
open ComplexCoordinates
open scoped ComplexOrder

/-- Coefficient of the full exterior power, before taking a positive part. -/
def topWedgeDensity {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  evaluateForm (wedgePower (Fintype.card ι) (fundamentalExterior A))
    (complexOrientationBasis (Fintype.equivFin ι))

theorem topWedgeDensity_eq_factorial {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    topWedgeDensity A = ((Fintype.card ι).factorial : ℝ) * fundamentalDensity A := by
  rw [fundamentalDensity, mul_div_cancel₀ _ (by positivity)]
  rfl

theorem topWedgeDensity_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (h : A.PosSemidef) :
    topWedgeDensity A = ((Fintype.card ι).factorial : ℝ) * 2 ^ Fintype.card ι * A.det.re := by
  rw [topWedgeDensity_eq_factorial, fundamentalDensity_eq h, mul_assoc]

namespace ComplexCover
open MeasureTheory Set Function

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] (a : ComplexCover ι κ M)

/-- The disjoint piece on which chart i is used to evaluate a field. -/
def chartPiece (i : κ) : Set M := {x | a.index x = i}

theorem chartPiece_subset (i : κ) : a.chartPiece i ⊆ (a.e i).target := by
  rintro x (rfl : a.index x = i)
  exact a.mem x

theorem chartPiece_disjoint : Pairwise (Disjoint on a.chartPiece) := by
  intro i j ne
  exact Set.disjoint_left.mpr fun x hi hj => ne ((show a.index x = i from hi).symm.trans hj)

theorem iUnion_chartPiece : (⋃ i, a.chartPiece i) = univ :=
  eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr ⟨a.index x,rfl⟩

variable [Fintype κ] [MeasurableSpace M]

theorem measurableSet_chartPiece [BorelSpace M] (i : κ) : MeasurableSet (a.chartPiece i) := by
  classical
  let pattern (x : M) := {j | x ∈ (a.e j).target}
  have same {x y : M} (h : pattern x = pattern y) : a.index x = a.index y := by
    have choose {P Q : κ → Prop} (hp : ∃ j, P j) (hq : ∃ j, Q j) (e : P = Q) :
        hp.choose = hq.choose := by subst Q; rfl
    exact choose (a.covers x) (a.covers y) (funext fun j => propext (Set.ext_iff.mp h j))
  have meas (s : Set κ) : MeasurableSet {x | pattern x = s} := by
    rw [show {x | pattern x = s} = ⋂ j, {x | x ∈ (a.e j).target ↔ j ∈ s} from
      Set.ext fun _ => by simp only [mem_ofPred_eq, mem_iInter, Set.ext_iff, pattern]]
    refine MeasurableSet.iInter fun j => ?_
    by_cases h : j ∈ s
    · simp only [h, iff_true]; exact (a.e j).open_target.measurableSet
    · simp only [h, iff_false]; exact (a.e j).open_target.measurableSet.compl
  have eq : a.chartPiece i = ⋃ s ∈ pattern '' a.chartPiece i, {x | pattern x = s} := by
    ext x
    constructor
    · exact fun hx => mem_iUnion₂.mpr ⟨pattern x,⟨x,hx,rfl⟩,rfl⟩
    · intro hx
      obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := mem_iUnion₂.mp hx
      exact (same h).trans hy
  rw [eq]
  exact MeasurableSet.biUnion (Set.to_countable _) (fun s _ => meas s)

/-- The chart density of θⁿ itself, with the complex orientation.
The positive part is taken by `chartMeasure`. -/
def wedgeMeasure [DecidableEq ι] (θ : κ → (ι → ℂ) → Matrix ι ι ℂ) (D : Set M) : Measure M :=
  Measure.sum fun i => (chartMeasure volume (a.e i)
    (fun y => topWedgeDensity (θ i y))).restrict
      (a.chartPiece i ∩ D)

end ComplexCover
end Kahler
