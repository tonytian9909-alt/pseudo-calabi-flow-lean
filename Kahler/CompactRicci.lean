module

public import Kahler.CompactForms
public import Kahler.CoverRicci
import Mathlib.Tactic.NormNum

/-! # A uniform Ricci bound on a compact coordinate piece

Bound the Rayleigh quotient in fixed coordinates before choosing an
auxiliary metric. Both form inequalities survive the change of frame.
The argument also covers empty compact pieces and dimension zero.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Filter Set ComplexCoordinates ComplexHessian MatrixCalculus
open scoped ComplexOrder ComplexConjugate Topology Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] {κ M : Type*} [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) {i : κ} {K : Set (ι → ℂ)}

theorem chartRicci_hermitian {y : ι → ℂ} (hy : y ∈ (a.e i).source) :
    (b.chartRicci i y).IsHermitian := by
  have hr : (fun z => conj (logDet (b.metric i) z)) =ᶠ[𝓝 y] logDet (b.metric i) := by
    filter_upwards [(a.e i).open_source.mem_nhds hy] with z hz
    rw [b.logDet_real hz, Complex.conj_ofReal]
  apply Matrix.IsHermitian.neg
  ext j k : 1
  exact conj_dz_dbar _ _ _ _ (b.smooth_logDet hy) (b.smooth_logDet hy) hr

theorem continuous_chartRicci (i : κ) : ContinuousOn (b.chartRicci i) (a.e i).source :=
  fun _ hy => (contDiff_gram X Y (b.smooth_logDet hy) (m := 0)
    (by norm_num)).continuousAt.neg.continuousWithinAt

/-- The bound on a fixed compact piece is independent of the pointwise
choice of simultaneous normal frame and of the other potential. -/
theorem ricci_compact (hc : IsCompact K) (hk : K ⊆ (a.e i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℝ, C ≤ D → ∀ y ∈ K, ∀ u : a.Potential,
      let s := u.frame b (a.e i y)
      (s.ricci s.g + (D : ℂ) • s.g 0).PosSemidef ∧
      ((D : ℂ) • s.g 0 - s.ricci s.g).PosSemidef := by
  have cg : ContinuousOn (b.metric i) K := fun _ hy =>
    (contDiff_gram X Y (b.smooth_at (hk hy)) (m := 2) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C, hC, h⟩ := compact_form_bounds hc cg ((b.continuous_chartRicci i).mono hk)
    (fun y hy => b.positive i y (hk hy)) (fun _ hy => b.chartRicci_hermitian (hk hy))
  refine ⟨C, hC, fun D hd y hy u => ?_⟩
  let x := a.e i y
  have hg := (u.frame_metric_germ b x).self_of_nhds.2.1
  rw [(u.coordinates b x).center] at hg
  have hu := a.tr_unit (hk hy) (a.mem x)
  exact form_bounds_congruence (congruence_via hu hg (b.congruence (hk hy) (a.mem x)))
    (congruence_via hu (u.frame_ricci b x).1 (b.chartRicci_transition (hk hy) (a.mem x)))
    (h D hd y hy)

end Kahler.ComplexCover.Potential
