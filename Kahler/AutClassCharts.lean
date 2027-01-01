module

public import Kahler.AutClassUniform
public import Kahler.RechartPull

/-! # A criterion on the overlap of a chart with its own inverse image

A pullback can be checked in one pair of charts per point. Positivity
of a represented perturbation is a consequence of this identity. Near
the identity the same chart can be used for source and target.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Metric Set Matrix ComplexCoordinates
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι]

section Local
variable [TopologicalSpace M] [DecidableEq ι]
  {a : ComplexCover ι κ M} {b : a.Potential} {σ : M → M} {φ : M → ℝ}

/-- No positivity or auxiliary chart representatives need be supplied. -/
theorem Potential.preservesClass_of_local (hol : a.MapsHolomorphically σ)
    (smooth : a.SmoothScalar φ)
    (check : ∀ x, ∃ i j, x ∈ (a.e i).target ∧ σ x ∈ (a.e j).target ∧
      b.metric i ((a.e i).symm x) + a.hessian φ i ((a.e i).symm x) =
        jac (a.inCharts σ i j) ((a.e i).symm x) * b.metric j ((a.e j).symm (σ x)) *
          (jac (a.inCharts σ i j) ((a.e i).symm x))ᴴ) :
    b.PreservesClass σ := by
  have adm : b.admissible φ := by
    apply (b.admissible_iff).mpr
    refine ⟨fun i => (smooth i).of_le (by simp),?_⟩
    intro k y hy
    obtain ⟨i,j,hi,hj,eq⟩ := check (a.e k y)
    have m := (a.e i).map_target hi
    have p : σ (a.e i ((a.e i).symm (a.e k y))) ∈ (a.e j).target := by
      rw [(a.e i).right_inv hi]
      exact hj
    have unit := hol.unit m p
    have ht : a.Twice φ := fun l => (smooth l).of_le (by simp)
    rw [b.metric_add_hessian_transition ht hy hi, tr, Function.comp_apply, eq]
    exact PosDef.mul_mul_conjTranspose_same
      (PosDef.mul_mul_conjTranspose_same (b.positive _ _ ((a.e j).map_target hj))
        (vecMul_injective_of_isUnit ((jac _ _).isUnit_iff_isUnit_det.mpr unit)))
      (vecMul_injective_of_isUnit ((jac _ _).isUnit_iff_isUnit_det.mpr (a.tr_unit hy hi)))
  obtain ⟨v,rep⟩ := adm
  refine ⟨v,φ,smooth,rep,Potential.metricPull_of_local hol fun x => ?_⟩
  obtain ⟨i,j,hi,hj,eq⟩ := check x
  refine ⟨i,j,hi,hj,?_⟩
  rw [hessian,rep.gram ((a.e i).map_target hi),add_sub_cancel] at eq
  exact eq

theorem Potential.preservesClass_of_diagonal (hol : a.MapsHolomorphically σ)
    (cover : ∀ x, ∃ i, x ∈ (a.e i).target ∧ σ x ∈ (a.e i).target)
    (smooth : a.SmoothScalar φ)
    (check : ∀ i y, y ∈ (a.e i).source → σ (a.e i y) ∈ (a.e i).target →
      b.metric i y + a.hessian φ i y =
        jac (a.inCharts σ i i) y * b.metric i (a.inCharts σ i i y) *
          (jac (a.inCharts σ i i) y)ᴴ) :
    b.PreservesClass σ := by
  apply preservesClass_of_local hol smooth
  intro x
  obtain ⟨i,hi,hj⟩ := cover x
  have p : σ (a.e i ((a.e i).symm x)) ∈ (a.e i).target := by
    rw [(a.e i).right_inv hi]
    exact hj
  have e : a.inCharts σ i i ((a.e i).symm x) = (a.e i).symm (σ x) := by
    rw [inCharts,Function.comp_apply,Function.comp_apply,(a.e i).right_inv hi]
  exact ⟨i,i,hi,hj,(check i _ ((a.e i).map_target hi) p).trans (by rw [e])⟩

end Local

variable [MetricSpace M] [CompactSpace M] (a : ComplexCover ι κ M)

/-- A common coordinate radius, chosen independently of the map or the metric
potential. It does not require finiteness of the original indexing set. -/
theorem common_chart_radius :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : M, dist y x < δ →
      ∃ i, x ∈ (a.e i).target ∧ y ∈ (a.e i).target := by
  obtain ⟨δ,hδ,fit⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (a.e i).open_target) (fun x _ => mem_iUnion.mpr (a.covers x))
  refine ⟨δ,hδ,fun x y h => ?_⟩
  obtain ⟨i,hi⟩ := fit x (mem_univ _)
  exact ⟨i,hi (mem_ball_self hδ),hi (mem_ball.mpr h)⟩

variable {a} [DecidableEq ι] {b : a.Potential}

/-- Work in a single chart per point for sufficiently small displacements.
The radius supplied by the local calculation is shrunk only by the
Lebesgue number of the fixed cover. -/
theorem Potential.aut₀_preserves_of_diagonal {ε : ℝ} (he : 0 < ε)
    (small : ∀ g : a.Aut₀, (∀ x : M, dist (g • x) x < ε) →
      (∀ x, ∃ i, x ∈ (a.e i).target ∧ g • x ∈ (a.e i).target) →
      ∃ φ, a.SmoothScalar φ ∧ ∀ i y, y ∈ (a.e i).source → g • a.e i y ∈ (a.e i).target →
        let F := a.inCharts (fun x => g • x) i i
        b.metric i y + a.hessian φ i y = jac F y * b.metric i (F y) * (jac F y)ᴴ) :
    ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x) := by
  obtain ⟨δ,hd,fit⟩ := a.common_chart_radius
  apply aut₀_preserves_of_small (lt_min he hd)
  intro g close
  have cover := fun x => fit x _ (lt_min_iff.mp (close x)).2
  obtain ⟨φ,s,check⟩ := small g (fun x => (lt_min_iff.mp (close x)).1) cover
  have hol := (a.aut₀_complex g).mapsHolomorphically (e := MulAction.toPerm g)
    (a.aut₀_complex g⁻¹)
  exact preservesClass_of_diagonal hol cover s check

end Kahler.ComplexCover
