module

public import Kahler.ChartWedgeMeasure
public import Kahler.Pluripotential.ContactDensityUnits
import Kahler.ChartMeasureDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The top wedge and the contact volume

The ratio formula first holds on each disjoint piece of the chosen
cover. For a tensor field it then holds on every chart, so the volume
is independent of the choice on overlaps. Positivity is used only on D.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set ComplexCoordinates MatrixCalculus
open scoped ComplexOrder Matrix

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}
  (b : a.Potential) (θ : κ → (ι → ℂ) → Matrix ι ι ℂ)

local notation "λ₀" => (MeasureTheory.volume : Measure (ι → ℂ))
local notation "n" => Fintype.card ι

private theorem wedge_on {i : κ} {S : Set M} (hs : MeasurableSet S)
    (sub : S ⊆ (a.e i).target)
    (pos : ∀ y ∈ (a.e i).source, a.e i y ∈ S → (θ i y).PosSemidef)
    (ratio : ∀ y ∈ (a.e i).source, a.e i y ∈ S →
      (θ i y).det.re = b.density i y * b.detRatio θ (a.e i y)) :
    (chartMeasure λ₀ (a.e i) (fun y => topWedgeDensity (θ i y))).restrict S =
      ENNReal.ofReal ((Nat.factorial n : ℝ) * 2^n) •
        ((b.volume λ₀).restrict S).withDensity (fun x => ENNReal.ofReal (b.detRatio θ x)) := by
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    ← Measure.restrict_restrict_of_subset (μ := b.volume λ₀) sub, b.volume_chart]
  refine chartMeasure_weight_on _ _ _ (b.continuous_density i) hs fun y hy mem => ?_
  simp only [Pi.smul_apply, smul_eq_mul, topWedgeDensity_eq (pos y hy mem), ratio y hy mem]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (Nat.factorial n : ℝ) * 2^n),
    ← ENNReal.ofReal_mul (b.density_pos i y hy).le]
  congr 1
  ring

/-- The raw wedge power has the factor n! 2ⁿ, before any normalization
by the mass of the reference volume. The fields need only be semipositive
on the set whose mass is being computed. -/
theorem wedgeMeasure_density {D : Set M} (hD : MeasurableSet D)
    (pos : ∀ i y, y ∈ (a.e i).source → a.e i y ∈ D → (θ i y).PosSemidef) :
    a.wedgeMeasure θ D =
      ENNReal.ofReal ((Nat.factorial n : ℝ) * 2^n) •
        ((b.volume λ₀).restrict D).withDensity (fun x => ENNReal.ofReal (b.detRatio θ x)) := by
  let μ := ENNReal.ofReal ((Nat.factorial n : ℝ) * 2^n) •
    ((b.volume λ₀).restrict D).withDensity (fun x => ENNReal.ofReal (b.detRatio θ x))
  have split : μ = Measure.sum fun i => μ.restrict (a.chartPiece i) := by
    rw [← Measure.restrict_iUnion a.chartPiece_disjoint a.measurableSet_chartPiece,
      a.iUnion_chartPiece, Measure.restrict_univ]
  refine Eq.trans ?_ split.symm
  unfold wedgeMeasure
  congr 1
  funext i
  have piece := a.measurableSet_chartPiece i
  dsimp only [μ]
  rw [Measure.restrict_smul, restrict_withDensity piece, Measure.restrict_restrict piece]
  refine b.wedge_on θ (piece.inter hD) (inter_subset_left.trans (a.chartPiece_subset i))
    (fun y hy mem => pos i y hy mem.2) ?_
  intro y hy mem
  have h : a.index (a.e i y) = i := mem.1
  rw [detRatio, point, h, (a.e i).left_inv hy]
  exact (mul_div_cancel₀ _ (b.density_pos i y hy).ne').symm

/-- Restore the mass of the reference volume before multiplying by n! 2ⁿ. -/
theorem wedgeMeasure_eq [CompactSpace M] [Nonempty M] {D : Set M} (hD : MeasurableSet D)
    (pos : ∀ i y, y ∈ (a.e i).source → a.e i y ∈ D → (θ i y).PosSemidef) :
    a.wedgeMeasure θ D =
      ENNReal.ofReal ((Nat.factorial n : ℝ) * 2^n) • b.inVolumeUnits λ₀ (b.formVolume λ₀ θ D) := by
  rw [b.inVolumeUnits_formVolume_on, b.wedgeMeasure_density θ hD pos]

include b in
/-- On a genuine tensor field the selected chart can be replaced by
any chart at the point. The reference potential cancels from the result. -/
theorem wedgeMeasure_chart {D : Set M} (hD : MeasurableSet D)
    (pos : ∀ i y, y ∈ (a.e i).source → a.e i y ∈ D → (θ i y).PosSemidef)
    (congr : ∀ i j y, y ∈ (a.e i).source → a.e i y ∈ (a.e j).target →
      θ i y = jac (a.tr i j) y * θ j (a.tr i j y) * (jac (a.tr i j) y)ᴴ) (i : κ) :
    (a.wedgeMeasure θ D).restrict (a.e i).target =
      (chartMeasure λ₀ (a.e i)
        (fun y => topWedgeDensity (θ i y))).restrict D := by
  have target := (a.e i).open_target.measurableSet
  rw [b.wedgeMeasure_density θ hD pos, Measure.restrict_smul,
    restrict_withDensity target, Measure.restrict_restrict target, inter_comm]
  have trim := chartMeasure_restrict_target λ₀ (a.e i)
    (fun y => topWedgeDensity (θ i y))
  rw [← trim, Measure.restrict_restrict hD]
  symm
  refine b.wedge_on θ (hD.inter target) inter_subset_right
    (fun y hy mem => pos i y hy mem.1) ?_
  intro y hy _
  have hj := a.mem (a.e i y)
  rw [congr i _ _ hy hj, det_congruence, Complex.re_ofReal_mul, b.density_change hy hj,
    mul_assoc]
  exact congrArg (_ * ·) (mul_div_cancel₀ _ (b.density_pos _ _ (a.point_mem (a.e i y))).ne').symm

end Kahler.ComplexCover.Potential
