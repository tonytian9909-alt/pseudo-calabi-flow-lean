module

public import Kahler.Covariant.CovariantRate

/-! # Pointwise Hilbert–Schmidt norms of scalar covariant derivatives

The chosen chart and frame need not vary continuously. Over a compact
coordinate neighbourhood all orthonormal frames form a compact space,
so a continuous frame-independent value descends to the base.
-/

@[expose] public section
noncomputable section
namespace Kahler
open Module Set
open scoped ContDiff

namespace Covariant

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] {m d : ℕ} {T : X → Tensor E m}

theorem continuous_frameNorm (ct : Continuous T) {e : X → Fin d → E} (ce : Continuous e) :
    Continuous (fun x => frameNorm (T x) (e x)) := by
  apply Real.continuous_sqrt.comp
  refine continuous_finsetSum _ fun p _ => Continuous.pow ?_ 2
  exact ct.eval (continuous_pi fun i => (continuous_apply (p i)).comp ce)

variable [FiniteDimensional ℝ E] [T2Space X]

/-- On a compact base one can descend the norm from the space of all
orthonormal frames without constructing local sections. -/
theorem continuousOn_of_frameNorm {K : Set X} (compact : IsCompact K)
    {B : X → E →L[ℝ] E →L[ℝ] ℝ} (cb : ContinuousOn B K)
    (symm : ∀ x ∈ K, ∀ v w, B x v w = B x w v)
    (pos : ∀ x ∈ K, ∀ v, v ≠ 0 → 0 < B x v v)
    (ct : ContinuousOn T K) {f : X → ℝ}
    (val : ∀ x ∈ K, ∀ e, IsFrame (B x) e → f x = frameNorm (T x) e) :
    ContinuousOn f K := by
  obtain ⟨L, hL, bound⟩ := uniform_unit_bound compact cb pos
  have := isCompact_iff_compactSpace.mp compact
  let F := Fin (finrank ℝ E) → E
  let D : Set (K × F) := {p | IsFrame (B p.1.val) p.2}
  have closed : IsClosed D := by
    have reg := (continuousOn_iff_continuous_domRestrict.mp cb).comp
      (continuous_fst (X := K) (Y := F))
    unfold D IsFrame
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun j => isClosed_eq ?_ continuous_const
    exact (reg.clm_apply ((continuous_apply i).comp continuous_snd)).clm_apply
      ((continuous_apply j).comp continuous_snd)
  have comp : IsCompact D := by
    refine (isCompact_univ.prod (isCompact_closedBall (0 : F) L)).of_isClosed_subset closed ?_
    intro p hp
    refine ⟨mem_univ _, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hL.le).mpr fun i =>
      bound _ p.1.property _ ((hp i i).trans (ite_eq_left rfl))
  have := isCompact_iff_compactSpace.mp comp
  let π : D → K := fun p => p.val.1
  have proj : Continuous π := continuous_fst.comp continuous_subtypeVal
  have onto : Function.Surjective π := by
    intro x
    obtain ⟨e, he⟩ := exists_frame _ (symm _ x.property) (pos _ x.property)
    exact ⟨⟨(x, e), he⟩, rfl⟩
  have q := Topology.IsQuotientMap.of_surjective_continuous onto proj
  refine continuousOn_iff_continuous_domRestrict.mpr (q.continuous_iff.mpr ?_)
  have t := (continuousOn_iff_continuous_domRestrict.mp ct).comp proj
  have c : Continuous (fun p : D => p.val.2) := continuous_snd.comp continuous_subtypeVal
  exact (continuous_frameNorm t c).congr fun p => (val _ p.val.1.property _ p.property).symm

end Covariant

namespace ComplexCover.Potential
open Kahler.Covariant

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {φ : X → ℝ}
local notation "W" => (ι → ℂ)

/-- Norm of the derivative of exactly order j, using the Levi-Civita
connection of the background real metric. -/
def scalarJetNorm (b : a.Potential) (φ : X → ℝ) (j : ℕ) (x : X) : ℝ :=
  normInFrame (b.realChart (a.index x)) (a.scalarField φ (a.index x)) j (a.point x)
    (b.exists_frame (a.point_mem x)).choose

theorem scalarJetNorm_nonneg (b : a.Potential) (φ : X → ℝ) (j : ℕ) (x : X) :
    0 ≤ b.scalarJetNorm φ j x :=
  Real.sqrt_nonneg _

@[simp] theorem scalarJetNorm_zero (b : a.Potential) (φ : X → ℝ) (x : X) :
    b.scalarJetNorm φ 0 x = |φ x| := by
  simp [scalarJetNorm, normInFrame, frameNorm, scalarField,
    Real.sqrt_sq_eq_abs, a.point_eq]

theorem scalarJetNorm_chart (hb : b.Smooth) (sf : a.SmoothScalar φ)
    {i : κ} {y : W} (hi : y ∈ (a.e i).source) {e : Fin (finrank ℝ W) → W}
    (he : IsFrame (b.realChart i y) e) (j : ℕ) :
    b.scalarJetNorm φ j (a.e i y) = normInFrame (b.realChart i) (a.scalarField φ i) j y e :=
  (normInFrame_transition hb (scalarField_smooth sf) (a.scalarField_tensor φ) hi
    (a.mem (a.e i y)) he (b.exists_frame (a.point_mem (a.e i y))).choose_spec j).symm

theorem continuous_scalarJetNorm (hb : b.Smooth) (sf : a.SmoothScalar φ) (j : ℕ) :
    Continuous (b.scalarJetNorm φ j) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let i := a.index x
  have op := (a.e i).open_source
  obtain ⟨K, compact, mem, sub⟩ := exists_compact_subset op (a.point_mem x)
  apply ((a.e i).continuousAt_iff_continuousAt_comp_right (a.mem x)).mpr
  have conn : ContDiffOn ℝ ∞ (christoffel (b.realChart i)) (a.e i).source := fun _ hy =>
    (contDiffAt_christoffel (b.realChart_metric hy).2
      ((hb.realChart_at hy).of_le (by simp))).contDiffWithinAt
  have jet := iterated_smooth op conn (scalarField_smooth sf i) j
  have c : ContinuousOn (b.scalarJetNorm φ j ∘ a.e i) K :=
    continuousOn_of_frameNorm compact (B := b.realChart i)
      (fun _ hy => (hb.realChart_at (sub hy)).continuousAt.continuousWithinAt)
      (fun _ hy => (b.realChart_metric (sub hy)).1)
      (fun _ hy => (b.realChart_metric (sub hy)).2) (jet.continuousOn.mono sub)
      (fun _ hy _ he => scalarJetNorm_chart hb sf (sub hy) he j)
  exact c.continuousAt (mem_interior_iff_mem_nhds.mp mem)

theorem scalarJetNorm_le_scalarNorm [Finite κ] [CompactSpace X] [T2Space X]
    (hb : b.Smooth) (sf : a.SmoothScalar φ) {j k : ℕ} (hj : j ≤ k) (x : X) :
    b.scalarJetNorm φ j x ≤ b.scalarNorm φ k :=
  normInFrame_le_covariantNorm hb (scalarField_smooth sf) (a.scalarField_tensor φ)
    (a.point_mem x) (b.exists_frame (a.point_mem x)).choose_spec hj

end ComplexCover.Potential
end Kahler
