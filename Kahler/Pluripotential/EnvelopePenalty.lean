module

public import Kahler.MongeAmpere.AffineMA
public import Kahler.Pluripotential.EnvelopeSup
public import Kahler.SmoothObstacle
public import Kahler.Pluripotential.PenaltyBounds
import Kahler.CoverShift
import Mathlib.Tactic.Linarith

/-! # Uniform approximation of envelopes by penalized potentials

Choose the smooth obstacle and the fraction of the background metric
before fixing the penalty. The comparison with the supremum costs no
regularity of the envelope itself.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [CompactSpace M] {a : ComplexCover ι κ M} {b : a.Potential}

/-- The lower comparison uses only the upper bound on a competitor.
In particular the competitors need no common lower bound. -/
theorem penalty_envelope_bounds {v : a.Potential} {ψ f g : M → ℝ} {β t δ : ℝ}
    (rep : b.Represents v ψ) (hβ : 0 < β) (eq : ∀ x, b.ratio v x = β * (ψ x - g x))
    (ht : 0 < t) (lt : t < 1) (small : ∀ x, |t * f x| ≤ δ)
    (near : ∀ x, |g x - f x| ≤ δ) (up : ∀ x, ψ x ≤ g x + δ)
    (cost : -Real.log (t ^ Fintype.card ι) / β ≤ δ) (x : M) :
    ψ x - 2 * δ ≤ b.envelope f x ∧ b.envelope f x ≤ ψ x + 4 * δ := by
  have p := (rep.shift (2 * δ)).continuousPSH
  have sub : (fun z => ψ z - 2 * δ) ≤ f := by
    intro z
    change ψ z - 2 * δ ≤ f z
    linarith only [up z,(abs_le.mp (near z)).2]
  refine ⟨p.le_envelope sub x,?_⟩
  suffices b.envelope f ≤ (fun z => ψ z + 4 * δ) from this x
  apply b.envelope_le_of_minorant p sub
  intro u pu hu z
  have bound (y : M) : (1-t) * u y ≤ g y + 2 * δ := by
    refine (mul_le_mul_of_nonneg_left (hu y) (sub_nonneg.mpr lt.le)).trans ?_
    linarith only [(abs_le.mp (near y)).1,(abs_le.mp (small y)).1]
  have low := b.penalty_lower pu.continuous pu.upperTest rep hβ eq ht lt bound z
  have loss := (mul_le_mul_of_nonneg_left (hu z) ht.le).trans (abs_le.mp (small z)).2
  rw [neg_div] at cost
  change u z ≤ ψ z + 4 * δ
  linarith only [low,loss,cost]

variable [T2Space M]

/-- The penalty can exceed any prescribed threshold even as the obstacle
and the solution approximate their respective targets. -/
theorem AffineMA.approximate_envelope
    (solve : b.AffineMA) {f : M → ℝ} (cf : Continuous f)
    {ε : ℝ} (he : 0 < ε) (R : ℝ) :
    ∃ (g : M → ℝ) (β : ℝ) (v : a.Potential) (ψ : M → ℝ),
      R < β ∧ a.SmoothScalar g ∧ a.SmoothScalar ψ ∧ b.Represents v ψ ∧
      (∀ x, b.ratio v x = β * (ψ x - g x)) ∧ (∀ x, |g x - f x| < ε) ∧
      (∀ x, |ψ x - b.envelope f x| < ε) := by
  let δ := ε / 5
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨g,sg,near⟩ := a.approximate_smooth_scalar cf hδ
  obtain ⟨B,_,upper⟩ := b.penalty_upper sg
  obtain ⟨C,cap⟩ := isCompact_univ.bddAbove_image cf.abs.continuousOn
  obtain ⟨t,ht,small⟩ := exists_pos_mul_lt hδ (max C δ)
  have lt : t < 1 := by
    apply (mul_lt_mul_iff_right₀ hδ).mp
    rw [mul_one]
    exact (mul_le_mul_of_nonneg_right (le_max_right C δ) ht.le).trans_lt small
  have size (x : M) : |t * f x| ≤ δ := by
    rw [abs_mul,abs_of_pos ht,mul_comm]
    have h : |f x| ≤ C := cap (mem_image_of_mem _ (mem_univ x))
    exact (mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _)) ht.le).trans small.le
  let L := -Real.log (t ^ Fintype.card ι)
  obtain ⟨β,h⟩ := exists_gt (max (max R 0) (max B L / δ))
  obtain ⟨rβ,hβ⟩ := max_lt_iff.mp (max_lt_iff.mp h).1
  have price : max B L / β ≤ δ := by
    rw [div_le_iff₀ hβ,mul_comm]
    exact ((div_lt_iff₀ hδ).mp (max_lt_iff.mp h).2).le
  have left := (div_le_div_of_nonneg_right (le_max_left B L) hβ.le).trans price
  have right := (div_le_div_of_nonneg_right (le_max_right B L) hβ.le).trans price
  obtain ⟨v,ψ,sψ,rep,eq⟩ := solve g sg β hβ
  refine ⟨g,β,v,ψ,rβ,sg,sψ,rep,eq,fun x => (near x).trans ?_,fun x => ?_⟩
  · unfold δ
    linarith
  · obtain ⟨low,high⟩ := penalty_envelope_bounds rep hβ eq ht lt size
      (fun y => (near y).le) (fun y => (upper rep hβ eq y).trans (add_le_add le_rfl left))
      right x
    unfold δ at low high
    exact abs_lt.mpr ⟨by linarith only [high,he],by linarith only [low,he]⟩

end Kahler.ComplexCover.Potential
