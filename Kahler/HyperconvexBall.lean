module

public import Kahler.Hyperconvex
public import Kahler.LocalMASmooth
public import Kahler.MixedGradient
import Kahler.Dbar.FlatDbar
import Kahler.LocalMAAffine
import Kahler.Pluripotential.PSHSubmean
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Complex.MeanValue

/-! # Hyperconvex balls and positivity of relative capacity

The complex mean value formula applies to vector-valued affine maps,
so the norm gives a continuous PSH exhaustion even when the unit sphere
is not smooth.
-/
@[expose] public section
namespace Kahler
open Metric Set Real

section Ball
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The norm of an affine displacement is PSH on any set. -/
theorem ContinuousPSHOn.norm_sub [CompleteSpace E] (U : Set E) (z : E) :
    ContinuousPSHOn U (fun x => ‖x - z‖) := by
  refine CircleSubmeanOn.psh ?_ (continuous_id.sub continuous_const).norm.continuousOn
  intro x v r _ _
  let a (t : ℂ) := x + t • v - z
  have d : Differentiable ℂ a :=
    (differentiable_const _).add (differentiable_id.smul (differentiable_const _))
      |>.sub (differentiable_const _)
  have mean : circleAverage a 0 r = x - z := by
    simpa only [a,zero_smul,add_zero] using
      (d.diffContOnCl (s := ball (0:ℂ) |r|)).circleAverage (R := r)
  exact (congrArg norm mean.symm).trans_le norm_circleAverage_le_circleAverage_norm

/-- In particular, this includes the sup norm on finite polydiscs. -/
theorem hyperconvex_ball [FiniteDimensional ℂ E] (z : E) {r : ℝ} (hr : 0 < r) :
    Hyperconvex (ball z r) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  refine ⟨isOpen_ball,(convex_ball z r).isConnected ⟨z,mem_ball_self hr⟩,isBounded_ball,
    fun x => ‖x - z‖ - r,(ContinuousPSHOn.norm_sub _ z).sub_const r,?_,?_⟩
  · exact fun _ hx => sub_neg.mpr (mem_ball_iff_norm.mp hx)
  · intro c hc
    have eq : {x | x ∈ ball z r ∧ ‖x - z‖ - r ≤ c} = closedBall z (c+r) := by
      ext x
      simp only [mem_ofPred_eq,mem_ball_iff_norm,mem_closedBall_iff_norm,sub_le_iff_le_add]
      exact and_iff_right_of_imp fun h => h.trans_lt (add_lt_of_neg_left r hc)
    rw [eq]
    exact isCompact_closedBall _ _

end Ball

namespace InverseCapacity
open LocalMixed MixedGradient MeasureTheory
open scoped ContDiff ComplexOrder

variable {m : ℕ} {Ω : Set (Fin m → ℂ)} {MA : (Ω → ℝ) → Measure Ω}
  {s : ℝ} {H : Set Ω}

/-- A positive multiple of the coordinate square sum is PSH. -/
theorem quadratic_psh (Ω : Set (Fin m → ℂ)) (hs : 0 < s) :
    ContinuousPSHOn Ω (fun x => s * mass x) := by
  have p : ContinuousPSHOn univ (mass (ι := Fin m)) := by
    rw [continuousPSHOn_iff_gram isOpen_univ (mass_smooth.of_le (by simp)).contDiffOn]
    intro x _
    rw [gram_mass]
    exact Matrix.PosSemidef.one
  simpa only [add_zero] using (p.mono (subset_univ Ω)).const_mul_add hs 0

/-- The scaled Euclidean quadratic gives a constant multiple of real
coordinate volume. The full exterior power includes m! and 2^m. -/
theorem IsLocalMA.quadratic {μ : Measure Ω}
    (ma : IsLocalMA (fun x : Ω => s * mass x.val) μ) (op : IsOpen Ω) (hs : 0 < s) :
    μ = ENNReal.ofReal (s^m * ((m.factorial : ℝ) * 2^m)) •
      volume.comap (Subtype.val : Ω → (Fin m → ℂ)) := by
  have eq (x : Ω) : topWedgeDensity (form (fun y => s * mass y) x.val) =
      s^m * ((m.factorial : ℝ) * 2^m) := by
    have h := form_const_mul_add (f := mass) (x := x.val)
      (mass_smooth.of_le (by simp)).contDiffAt s 0
    simp only [add_zero] at h
    rw [h,topWedgeDensity_smul,form,gram_mass,topWedgeDensity_eq Matrix.PosSemidef.one]
    simp
  rw [ma.smooth_density (f := fun y => s * mass y) op (contDiff_const.mul mass_smooth)
    (quadratic_psh Ω hs)]
  simp_rw [eq]
  exact withDensity_const _

/-- A single bounded quadratic test gives a volume lower bound on every
subset, without a measurability assumption on that subset. -/
theorem LocalOperator.volume_le_capacity (ma : LocalOperator Ω MA) (op : IsOpen Ω)
    (hs : 0 < s) (bd : ∀ x ∈ Ω, s * mass x ≤ 1) (H : Set Ω) :
    ENNReal.ofReal (s^m * ((m.factorial : ℝ) * 2^m)) * volume (Subtype.val '' H) ≤
      relativeCapacity (psh Ω) MA H := by
  have ps := quadratic_psh Ω hs
  have test : CapacityTest (psh Ω) (fun x : Ω => s * mass x.val) :=
    ⟨psh_domRestrict_iff.mpr ⟨ps.cont.upperSemicontinuousOn,ps.circleSubmean⟩,
      fun x => ⟨mul_nonneg hs.le (mass_nonneg _), bd x x.property⟩⟩
  have le := test.mass_le MA H
  rw [(ma.test _ test).quadratic op hs,smul_apply,smul_eq_mul,
    (MeasurableEmbedding.subtypeVal op.measurableSet).comap_apply] at le
  exact le

/-- Positive ambient volume suffices for positive capacity in a bounded
open domain, even if the set has empty relative interior. -/
theorem LocalOperator.capacity_pos_of_volume (ma : LocalOperator Ω MA) (op : IsOpen Ω)
    (bd : Bornology.IsBounded Ω) (pos : 0 < volume (Subtype.val '' H)) :
    0 < relativeCapacity (psh Ω) MA H := by
  obtain ⟨R,rad⟩ := bd.exists_norm_le
  let C := (m:ℝ) * R^2 + 1
  have hc : 0 < C := by unfold C; positivity
  have cap (x) (hx : x ∈ Ω) : C⁻¹ * mass x ≤ 1 := by
    rw [inv_mul_le_iff₀ hc,mul_one]
    refine (mass_le x).trans ?_
    rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (rad x hx) 2)
      (Nat.cast_nonneg m)).trans (le_add_of_nonneg_right zero_le_one)
  refine lt_of_lt_of_le ?_ (ma.volume_le_capacity op (inv_pos.mpr hc) cap H)
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' pos.ne'

/-- A set with a nonempty relative interior has positive capacity. -/
theorem LocalOperator.capacity_pos (ma : LocalOperator Ω MA) (op : IsOpen Ω)
    (bd : Bornology.IsBounded Ω) (ne : (interior H).Nonempty) :
    0 < relativeCapacity (psh Ω) MA H :=
  ma.capacity_pos_of_volume op bd
    (((op.isOpenMap_subtypeVal _ isOpen_interior).measure_pos volume (ne.image Subtype.val)).trans_le
      (measure_mono (image_mono interior_subset)))

end InverseCapacity
end Kahler
