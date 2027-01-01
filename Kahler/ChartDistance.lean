module

public import Kahler.ChainDistance
public import Kahler.ChartStep

/-! # Comparison of distances by chartwise comparison of Hermitian forms

Each edge is a straight chart segment with a uniform upper bound on
its real speed. We use infima over all finite concatenations. The
identification with a pre-existing background distance is explicit.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open scoped ComplexOrder
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {b k : a.Potential} {l L : ℝ}

def BackgroundDistance (b : a.Potential) : Prop :=
  ∀ x y, IsGLB {r | Chain b.step x y r} (dist x y)

def chartDistance (k : a.Potential) : X → X → ℝ := Chain.distance k.step

theorem distance_le_of_form (linked : Chain.Linked b.step) (hl : 0 ≤ L)
    (up : ∀ i y, y ∈ (a.e i).source →
      (((L : ℂ) • b.metric i y) - k.metric i y).PosSemidef) :
    Chain.Linked k.step ∧ ∀ x y, k.chartDistance x y ≤ Real.sqrt L * b.chartDistance x y := by
  refine Chain.compare linked (Real.sqrt_nonneg L) (fun _ _ _ _ edge => step_mono ?_ edge)
  rw [Real.sq_sqrt hl]
  exact up

theorem BackgroundDistance.compare (base : b.BackgroundDistance) (hl : 0 < l) (hL : 0 ≤ L)
    (low : ∀ i y, y ∈ (a.e i).source → (k.metric i y - (l : ℂ) • b.metric i y).PosSemidef)
    (up : ∀ i y, y ∈ (a.e i).source → ((L : ℂ) • b.metric i y - k.metric i y).PosSemidef) :
    Chain.Linked k.step ∧ ∀ x y,
      dist x y ≤ (Real.sqrt l)⁻¹ * k.chartDistance x y ∧
      k.chartDistance x y ≤ Real.sqrt L * dist x y := by
  obtain ⟨link,upper⟩ := distance_le_of_form (Chain.Linked.of_isGLB base) hL up
  have other : ∀ i y, y ∈ (a.e i).source →
      (↑(l⁻¹) • k.metric i y - b.metric i y).PosSemidef := by
    intro i y hy
    have ge : (0 : ℂ) ≤ ↑(l⁻¹) := Complex.nonneg_iff.mpr ⟨(inv_pos.mpr hl).le, rfl⟩
    have cmp := (low i y hy).smul ge
    rwa [smul_sub,smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hl.ne',
      Complex.ofReal_one,one_smul] at cmp
  obtain ⟨_,lower⟩ := distance_le_of_form link (inv_nonneg.mpr hl.le) other
  refine ⟨link,fun x y => ?_⟩
  rw [← show b.chartDistance x y = dist x y from Chain.distance_eq (base x y),← Real.sqrt_inv]
  exact ⟨lower x y,upper x y⟩

end Kahler.ComplexCover.Potential
