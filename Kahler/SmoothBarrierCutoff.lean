module

public import Kahler.HessianTangent
public import Kahler.OrbitSmooth
public import Kahler.SmoothPotential
import Kahler.LocalExtension
import Kahler.SmoothPositivePart
import Mathlib.Tactic.Linarith

/-! # Smooth cutoffs from an upper Hessian barrier

Only the barrier is differentiated. The continuous distance function
identifies the region of smoothness and the collar on which the cutoff
vanishes. All powers retain the same Hessian constant before the scalar
derivative of the power is applied.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set Filter
open scoped Topology ContDiff

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {u : a.Potential} {v d : X → ℝ} {L A R : ℝ}

/-- A barrier above the distance produces a smooth cutoff supported
inside the outer ball. The loss in value is at most one. -/
theorem barrier_cutoff (hd : Continuous d) (ha : 0 < A) (gap : A < R) (hl : 0 ≤ L)
    (tv : a.Twice v) (reg : ∀ x, d x < R → a.SmoothAt v x)
    (upper : ∀ x, d x < R → 0 ≤ v x ∧ d x ≤ v x ∧ u.HessianUpperAt v L x) :
    ∃ χ : X → ℝ, a.SmoothScalar χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) A) ∧
      tsupport χ ⊆ {x | d x ≤ A} ∧ (∀ x, d x < R → A - v x - 1 ≤ χ x) ∧
      ∀ (x : X) (k : ℕ),
        u.HessianUpperAt (fun y => -(χ y ^ k)) ((k : ℝ) * χ x ^ (k-1) * L) x := by
  obtain ⟨θ,smooth,zero,bounds,line⟩ := smooth_positive_part
  let χ (x : X) := if d x < R then θ (A - v x) else 0
  have inside {x : X} (hx : d x < R) : χ x = θ (A - v x) := ite_eq_left hx
  have outside {x : X} (hx : A ≤ d x) : χ x = 0 := by
    by_cases hr : d x < R
    · exact (inside hr).trans (zero _ (sub_nonpos.mpr (hx.trans (upper x hr).2.1)))
    exact ite_eq_right hr
  have collar {x : X} (hx : R ≤ d x) : χ =ᶠ[𝓝 x] fun _ => 0 :=
    (hd.continuousAt.eventually (lt_mem_nhds (gap.trans_le hx))).mono fun _ h => outside h.le
  have sm : a.SmoothScalar χ := by
    intro i y hy
    have ct := (a.e i).continuousAt hy
    rcases lt_or_ge (d (a.e i y)) R with h | h
    · have dv := reg _ h i y hy rfl
      have sub : ContDiffAt ℝ ∞ (fun z => A - v (a.e i z)) y := contDiffAt_const.sub dv
      refine ((smooth.contDiffAt.comp y sub).congr_of_eventuallyEq ?_).contDiffWithinAt
      exact (ct.eventually (hd.continuousAt.eventually (gt_mem_nhds h))).mono fun _ hz => inside hz
    exact (contDiffAt_const.congr_of_eventuallyEq
      ((collar h).comp_tendsto ct.tendsto)).contDiffWithinAt
  have range (x : X) : χ x ∈ Icc (0 : ℝ) A := by
    rcases lt_or_ge (d x) R with h | h
    · rw [inside h]
      obtain ⟨nn,le,_⟩ := bounds (A - v x)
      exact ⟨nn,le.trans (max_le (sub_le_self _ (upper x h).1) ha.le)⟩
    rw [outside (gap.le.trans h)]
    exact ⟨le_rfl,ha.le⟩
  refine ⟨χ,sm,range,closure_minimal ?_ (isClosed_le hd continuous_const),
    fun x hx => (bounds _).2.2.trans_eq (inside hx).symm,?_⟩
  · exact fun _ hx => le_of_not_ge fun h => hx (outside h)
  have twice : a.Twice χ := fun i => (sm i).of_le (by simp)
  intro x k
  refine HessianUpperAt.neg_pow ?_ twice (fun y => (range y).1) k
  rcases lt_or_ge (d x) R with h | h
  · obtain ⟨c,hc,tangent⟩ := line (A - v x)
    refine HessianUpperAt.mono ?_ (mul_le_of_le_one_left hl hc.2)
    refine (upper x h).2.2.tangent tv (fun i => (twice i).neg) hc.1 ?_
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds h)] with y hy
    rw [inside h, inside hy]
    linarith only [tangent (A - v y)]
  refine ((HessianUpperAt.const u 0 x).mono hl).congr ?_
  exact (collar h).mono fun _ hy => (congrArg Neg.neg hy).trans neg_zero

end Kahler.ComplexCover.Potential
