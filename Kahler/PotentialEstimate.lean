module

public import Kahler.Sobolev.Sobolev
public import Kahler.HolderSpaces.JetShift
public import Kahler.Energy.AubinShiftBound
public import Kahler.CoverShift
public import Kahler.SmoothPotential

/-! # Static two-jet bounds in the energy gauge

A background-mean estimate transfers to the zero-energy slice with
factor two. This argument only uses invariance of the log density under
addition of a constant. It does not depend on the elliptic estimate
used to obtain the original two-jet bound.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory
open scoped ContDiff

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential}
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {q α : ℝ} (lip : ∀ i, ChartBiLip (a.e i)) (w : a.Partition)

/-- The constants are fixed before either the potential or its representative. -/
def PotentialEstimate (b : a.Potential) (q α : ℝ)
    (lip : ∀ i, ChartBiLip (a.e i)) (w : a.Partition) : Prop :=
  ∀ C : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ u φ, b.Represents u φ → a.SmoothScalar φ →
    b.aubinMabuchi ν u φ = 0 →
    sobolev (b.volume ν) q (b.ratio u) (b.length (b.ratio u)) ≤ C →
    ∀ hf : ∀ i, ContDiffOn ℝ 3 (φ ∘ a.e i) (a.e i).source,
      Partition.holderNorm lip hf w α ≤ L

variable [Nonempty X]

/-- In the background mean gauge it suffices to work on one fixed
partition. The conversion introduces no choice of a new exponent. -/
theorem energy_bound_of_mean (ha : 0 < α) (lt : α < 1) {C L : ℝ}
    (bound : ∀ v ψ, b.Represents v ψ → a.SmoothScalar ψ →
      (∫ x, ψ x ∂b.probability ν) = 0 →
      sobolev (b.volume ν) q (b.ratio v) (b.length (b.ratio v)) ≤ C →
      ∀ hf : ∀ i, ContDiffOn ℝ 3 (ψ ∘ a.e i) (a.e i).source,
        Partition.holderNorm lip hf w α ≤ L)
    (u : a.Potential) (φ : X → ℝ) (p : b.Represents u φ) (sm : a.SmoothScalar φ)
    (zero : b.aubinMabuchi ν u φ = 0)
    (h : sobolev (b.volume ν) q (b.ratio u) (b.length (b.ratio u)) ≤ C)
    (hf : ∀ i, ContDiffOn ℝ 3 (φ ∘ a.e i) (a.e i).source) :
    Partition.holderNorm lip hf w α ≤ 2 * L := by
  let m := ∫ x, φ x ∂b.probability ν
  let ψ := fun x => φ x - m
  have mean : (∫ x, ψ x ∂b.probability ν) = 0 := by
    have int : Integrable φ (b.probability ν) :=
      (a.continuous_test p.twice).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold ψ
    rw [integral_sub int (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have reg : ∀ i, ContDiffOn ℝ 3 (ψ ∘ a.e i) (a.e i).source :=
    fun i => (hf i).sub contDiffOn_const
  have size := bound (u.shift m) ψ (p.shift m) (fun i => (sm i).sub contDiffOn_const)
    mean (by rwa [shift_ratio]) reg
  have shift : |m| ≤ L := p.aubinMabuchi_shift_bound w ν zero
    (fun x => (Partition.abs_le_holderNorm lip reg w ha lt x).trans size)
  have add := Partition.holderNorm_sub_const lip reg w α (-m)
  have restore : (fun x => ψ x - -m) = φ := by funext x; simp [ψ]
  rw [Partition.holderNorm_congr _ _ _ hf restore, abs_neg] at add
  rw [two_mul]
  exact add.trans (add_le_add size shift)

end Kahler.ComplexCover.Potential
