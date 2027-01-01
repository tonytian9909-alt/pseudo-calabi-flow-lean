module

public import Kahler.CoverApproximation
public import Kahler.FrameInChart
public import Kahler.CoverGradient
public import Kahler.ReferencePatch
import Mathlib.Tactic.NormNum

/-! # One spatial comparison cost in two normal frames

The seminorm sees only the original compact coordinate pieces. The
fixed metric gives one lower bound there. In the moving frame, retain
the trace factor in both derivative estimates. In the fixed frame,
duality gives the same first derivative constant without a trace loss.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Filter ComplexCoordinates ComplexHessian MatrixCalculus CompactPatch
open ScalarHessian (grad grad_congr)
open PotentialChart (complexify)
open scoped Matrix Matrix.Norms.Operator ComplexOrder Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u : a.Potential) {i : κ} {y : ι → ℂ}

namespace Potential

/-- The two derivatives of a scalar use the same Jacobian as the metrics. -/
theorem fromNormal_scalar (hy : y ∈ (a.e i).source) (v : M → ℝ)
    (hv : ContDiffAt ℝ 2 (v ∘ a.e i) y) :
    let x := a.e i y
    let A := jac (b.fromNormal u x i) 0
    let V := complexify (v ∘ a.e i)
    grad X Y (b.pull u v x) 0 = A *ᵥ grad X Y V y ∧
    gram X Y (b.pull u v x) 0 = A * gram X Y V y * Aᴴ := by
  intro x A V
  let f := b.fromNormal u x i
  have hx := (a.e i).map_source hy
  have hf : ContDiffAt ℂ 2 f 0 := (b.fromNormal_smooth u hx).of_le (by norm_num)
  have he : b.pull u v x =ᶠ[𝓝 0] V ∘ f :=
    (b.fromNormal_local u hx).mono fun _ hz => congrArg (complexify v) hz.symm
  have hc : f 0 = y := b.fromNormal_at u hy
  have hv' : ContDiffAt ℝ 2 V (f 0) := by
    rw [hc]
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp y hv
  have h₁ := (hol hf).gradient (hv'.differentiableAt (by norm_num))
  have h₂ := (hol hf).hessian hv'
  rw [hc] at h₁ h₂
  exact ⟨(grad_congr X Y he).trans h₁, (gram_congr X Y he).trans h₂⟩

/-- At the centre of a common normal frame. -/
theorem fromNormal_center_metrics (hy : y ∈ (a.e i).source) :
    let x := a.e i y
    let A := jac (b.fromNormal u x i) 0
    weights (b.frame u x).a = A * u.metric i y * Aᴴ ∧ A * b.metric i y * Aᴴ = 1 := by
  obtain ⟨_, hg, hb⟩ := (b.fromNormal_metrics u ((a.e i).map_source hy)).self_of_nhds
  rw [b.fromNormal_at u hy] at hg hb
  exact ⟨(b.frame u _).diag.symm.trans hg, hb.symm.trans (b.frame u _).base⟩

/-- Two pointwise estimates on a static pair of metrics. Neither the
pressure nor the time equation is involved in the comparison. -/
abbrev MovingComparison {T : Type*} (b u : a.Potential) (val : T → M → ℝ) (seminorm : T → ℝ)
    (C₁ C₂ r : ℝ) : Prop :=
  ∀ z, seminorm z < 1/r → seminorm z < 1/r^2 → ∀ x,
    let s := u.frame b x
    let Z := u.pull b (val z) x
    (s.normSq Z 0).re ≤ (C₁/r)^2 * (1 + Wedge.trace s.a) ∧
    |s.normalLap Z| ≤ C₂/r^2 * (1 + Wedge.trace s.a)

end Potential

namespace Partition
variable [Fintype κ] (w : a.Partition) {L r : ℝ} [CompactSpace M]

theorem lower_bound :
    ∃ L : ℝ, 0 < L ∧ ∀ i, ∀ y ∈ w.piece i, (((L^2 : ℝ) : ℂ) • b.metric i y - 1).PosSemidef :=
  uniform_pieces w.piece w.piece_compact b.metric (fun i _ hy =>
    (contDiff_gram X Y (b.smooth_at (w.piece_subset i hy)) (m := 2)
      (by norm_num)).continuousAt.continuousWithinAt)
    (fun i y hy => b.positive i y (w.piece_subset i hy))

variable (low : ∀ i, ∀ y ∈ w.piece i, (((L^2 : ℝ) : ℂ) • b.metric i y - 1).PosSemidef)
  (v : a.Test) (h₁ : w.seminorm v < 1/r)

include low h₁

theorem reference_bound (x : M) :
    ((b.frame u x).normSq (b.pull u (a.val v) x) 0).re ≤
      (comparisonCost (Fintype.card ι) 1 L / r)^2 := by
  obtain ⟨i, y, hy, rfl⟩ := w.piece_cover x
  have hs := w.piece_subset i hy
  have hg := (b.fromNormal_scalar u hs (a.val v)
    ((a.smooth v i).contDiffAt ((a.e i).open_source.mem_nhds hs))).1
  let s := b.frame u (a.e i y)
  change (s.normSq _ s.x).re ≤ _
  rw [s.normSq_re]
  change ∑ j, ‖grad X Y (b.pull u (a.val v) (a.e i y)) 0 j‖^2 ≤ _
  rw [hg]
  exact reference_scaled (low i y hy) (b.fromNormal_center_metrics u hs).2
    (fun j => (w.dz_le v i hy j).trans_eq (mul_one _).symm) (apply_nonneg _ _) h₁

theorem moving_bounds (h₂ : w.seminorm v < 1/r^2) (x : M) :
    let s := u.frame b x
    let Z := u.pull b (a.val v) x
    let C := comparisonCost (Fintype.card ι) 1 L
    (s.normSq Z 0).re ≤ (C/r)^2 * (1 + Wedge.trace s.a) ∧
    |s.normalLap Z| ≤ C^2/r^2 * (1 + Wedge.trace s.a) := by
  obtain ⟨i, y, hy, rfl⟩ := w.piece_cover x
  have hs := w.piece_subset i hy
  obtain ⟨hg, hh⟩ := u.fromNormal_scalar b hs (a.val v)
    ((a.smooth v i).contDiffAt ((a.e i).open_source.mem_nhds hs))
  have row := row_sq_of_reference (low i y hy) (u.fromNormal_center_metrics b hs).1
  have raw := transformed_bounds (s := u.frame b (a.e i y)) (L := 1) (N := w.seminorm v)
    row hg hh (fun j => (w.dz_le v i hy j).trans_eq (mul_one _).symm)
    (by simpa only [mul_one] using w.gram_le v i hy)
  exact scaled_bounds (comparisonCost_nonneg _ _ _) (apply_nonneg _ _) raw h₁ h₂

end Partition
end Kahler.ComplexCover
