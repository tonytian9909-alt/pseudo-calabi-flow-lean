module

public import Kahler.Pluripotential.EnvelopePenalty
public import Kahler.AffineComparison
import Kahler.CoverRicciChange
import Mathlib.Tactic.Linarith

/-! # Approximating an envelope with a different reference density

The target volume v need not lie in the class of b. First choose a
penalty solving the unweighted approximation problem. At this same
slope centre the equation anew. Nonexpansiveness transfers uniform
convergence without any derivative bound on the new centre.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M] [CompactSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential} {f : M → ℝ}

omit [DecidableEq ι] in
/-- Given a continuous log weight, perturb the centre by at most δ
while approximating the desired log weight to within δ after scaling. -/
theorem weighted_centre (a : ComplexCover ι κ M) {f z : M → ℝ}
    (cf : Continuous f) (cz : Continuous z) {δ : ℝ} (hd : 0 < δ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ β : ℝ, R < β →
      ∃ g : M → ℝ, a.SmoothScalar g ∧
        (∀ x, |g x - f x| ≤ δ) ∧ (∀ x, |β * (f x - g x) - z x| ≤ δ) := by
  obtain ⟨K,hK⟩ := isCompact_univ.bddAbove_image cz.abs.continuousOn
  refine ⟨max 0 ((K + δ) / δ), le_max_left _ _, fun β large => ?_⟩
  obtain ⟨hβ,price⟩ := max_lt_iff.mp large
  obtain ⟨g,sg,near⟩ := a.approximate_smooth_scalar (cf.sub (cz.div_const β)) (div_pos hd hβ)
  have err (x) : |β * (f x - g x) - z x| ≤ δ := by
    have h := (lt_div_iff₀ hβ).mp (near x)
    change |g x - (f x - z x / β)| * β < δ at h
    rw [← abs_of_pos hβ, ← abs_mul, abs_of_pos hβ] at h
    refine le_trans ?_ h.le
    apply le_of_eq
    rw [← abs_neg, sub_mul, sub_mul, div_mul_cancel₀ _ hβ.ne']
    ring_nf
  refine ⟨g,sg,fun x => ?_,err⟩
  have hx : |z x| ≤ K := hK (mem_image_of_mem _ (mem_univ x))
  rw [abs_sub_comm]
  apply le_of_mul_le_mul_left _ hβ
  rw [← abs_of_pos hβ, ← abs_mul, abs_of_pos hβ]
  have bd := abs_sub_le (β * (f x - g x)) (z x) 0
  rw [sub_zero, sub_zero] at bd
  exact bd.trans ((add_le_add (err x) hx).trans (by
    linarith only [(div_lt_iff₀ hd).mp price]))

/-- Simultaneous C⁰ approximation of the envelope and of the residual
with respect to the target density. The error on the residual is
absolute, independent of the size of the selected slope. -/
theorem AffineMA.approximate_weighted (solve : b.AffineMA) (v : a.Potential)
    (cf : Continuous f) {ε : ℝ} (he : 0 < ε) (R : ℝ) :
    ∃ (β : ℝ) (u : a.Potential) (ψ : M → ℝ), 0 < β ∧ R < β ∧ b.Represents u ψ ∧
      (∀ x, |ψ x - b.envelope f x| < ε) ∧
      (∀ x, |v.ratio u x - β * (ψ x - f x)| ≤ ε) := by
  let δ := ε / 4
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨B,hB,centre⟩ := weighted_centre a cf (b.continuous_ratio v) hd
  obtain ⟨g,β,w,φ,large,_,_,p,eq,close,env⟩ := solve.approximate_envelope cf hd (max R B)
  obtain ⟨hr,hb⟩ := max_lt_iff.mp large
  have hβ := hB.trans_lt hb
  obtain ⟨k,sk,near,err⟩ := centre β hb
  obtain ⟨u,ψ,_,q,eq'⟩ := solve k sk β hβ
  refine ⟨β,u,ψ,hβ,hr,q,fun x => ?_,fun x => ?_⟩
  · have cmp := q.affine_nonexpansive p hβ eq' eq (D := δ + δ) (fun y =>
      (abs_sub_le _ (f y) _).trans (add_le_add (near y)
        ((abs_sub_comm _ _).le.trans (close y).le))) x
    exact (abs_sub_le _ (φ x) _).trans_lt ((add_lt_add_of_le_of_lt cmp (env x)).trans
      (by unfold δ; linarith))
  · have sum := b.ratio_add v u x
    rw [eq'] at sum
    rw [show v.ratio u x - β * (ψ x - f x) = β * (f x - k x) - b.ratio v x by
      linarith only [sum]]
    exact (err x).trans (by unfold δ; linarith)

end Kahler.ComplexCover.Potential
