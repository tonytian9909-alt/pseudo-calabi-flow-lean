module

public import Kahler.RechartGeometry
public import Kahler.RelativeDensity
public import Kahler.TranslationSmooth
import Mathlib.Tactic.NormNum

/-! # Descent of perturbations from refined charts

A refinement can omit entire charts. Regularity and positivity descend
by first undoing a change of variables in a retained chart, then using
an old transition. Positivity and the log density only require C².
A chart representative of the perturbation requires C⁴.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Matrix Filter ComplexCoordinates ComplexHessian MatrixCalculus
open PotentialChart (complexify smooth_complexify)
open scoped Topology ContDiff ComplexOrder

variable {ι κ M J : Type*} [Fintype ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {f : M → ℝ}

namespace Rechart
variable (r : a.Rechart J)

theorem regular_of_pull {k : WithTop ℕ∞} (hk : k ≤ ∞)
    (hf : ∀ i, ContDiffOn ℝ k (f ∘ r.atlas.e i) (r.atlas.e i).source) :
    ∀ i, ContDiffOn ℝ k (f ∘ a.e i) (a.e i).source := by
  intro i y hy
  obtain ⟨j,hj⟩ := r.atlas.covers (a.e i y)
  have ht : a.e i y ∈ (a.e (r.old j)).target := hj
  have d := (hf j).contDiffAt ((r.atlas.e j).open_source.mem_nhds ((r.atlas.e j).map_target hj))
  have c : ContDiffAt ℝ ∞ ((r.atlas.e j).symm ∘ a.e i) y :=
    ((r.inv j).restrict_scalars ℝ).contDiffAt.comp y (tr_smooth hy ht)
  refine ((d.comp y (c.of_le hk)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [((a.e i).continuousAt hy).eventually ((r.atlas.e j).open_target.mem_nhds hj)]
    with z hz
  exact congrArg f ((r.atlas.e j).right_inv hz).symm

theorem smooth_iff : r.atlas.SmoothScalar f ↔ a.SmoothScalar f :=
  ⟨r.regular_of_pull le_rfl,r.smooth⟩

theorem twice_iff : r.atlas.Twice f ↔ a.Twice f :=
  ⟨r.regular_of_pull (by simp),r.twice⟩

variable [DecidableEq ι] (b : a.Potential)

theorem metric_add_hessian (hf : a.Twice f) {i : J} {y : ι → ℂ} (hy : y ∈ (r.atlas.e i).source) :
    (r.pull b).metric i y + r.atlas.hessian f i y =
      jac (r.change i) y *
        (b.metric (r.old i) (r.change i y) + a.hessian f (r.old i) (r.change i y)) *
        (jac (r.change i) y)ᴴ := by
  rw [Matrix.mul_add, Matrix.add_mul, r.metric b hy]
  exact congrArg (_ + ·) (r.hessian hf hy)

theorem positive_iff (hf : a.Twice f) :
    (∀ i y, y ∈ (r.atlas.e i).source →
      ((r.pull b).metric i y + r.atlas.hessian f i y).PosDef) ↔
    (∀ i y, y ∈ (a.e i).source → (b.metric i y + a.hessian f i y).PosDef) := by
  have unit (i : J) (y : ι → ℂ) := (jac (r.change i) y).isUnit_iff_isUnit_det.mpr (r.unit i y)
  constructor
  · intro pos i y hy
    obtain ⟨j,hj⟩ := r.covers (a.e i y)
    rw [b.metric_add_hessian_transition hf hy hj]
    apply PosDef.mul_mul_conjTranspose_same _ (vecMul_injective_of_isUnit
      ((jac (a.tr i (r.old j)) y).isUnit_iff_isUnit_det.mpr (a.tr_unit hy hj)))
    let z := a.tr i (r.old j) y
    have hz : (r.change j).symm z ∈ (r.atlas.e j).source := (r.atlas.e j).map_target hj
    have p := pos _ _ hz
    rw [r.metric_add_hessian b hf hz, (r.change j).apply_symm_apply] at p
    exact (unit _ _).posDef_star_right_conjugate_iff.mp p
  · intro pos i y hy
    rw [r.metric_add_hessian b hf hy]
    exact (unit i y).posDef_star_right_conjugate_iff.mpr (pos _ _ (r.mem hy))

theorem relativeDensity (hf : a.Twice f)
    (pos : ∀ i y, y ∈ (a.e i).source → (b.metric i y + a.hessian f i y).PosDef) :
    (r.pull b).relativeDensity f = b.relativeDensity f := by
  funext x
  have hy := r.atlas.point_mem x
  have p := (r.positive_iff b hf).mpr pos
  rw [← r.atlas.point_eq x, (r.pull b).relativeDensity_eq (r.twice hf) p hy, r.apply,
    b.relativeDensity_eq hf pos (r.mem hy)]
  exact congrArg Complex.re (logDet_sub_congruence (r.metric_add_hessian b hf hy) (r.metric b hy)
    (p _ _ hy).det_pos.ne' ((r.pull b).metric_det_pos hy).ne')

end Rechart

variable [DecidableEq ι] (b : a.Potential)

/-- Characterize existence of a representative without specifying its values
outside the chart domains. -/
theorem Potential.admissible_iff :
    b.admissible f ↔ (∀ i, ContDiffOn ℝ 4 (f ∘ a.e i) (a.e i).source) ∧
      ∀ i y, y ∈ (a.e i).source → (b.metric i y + a.hessian f i y).PosDef := by
  constructor
  · rintro ⟨u,h⟩
    refine ⟨h.smooth,fun i y hy => ?_⟩
    rw [hessian, h.gram hy, add_sub_cancel]
    exact u.positive i y hy
  · rintro ⟨hf,p⟩
    refine ⟨_, b.represents_add f hf fun i y hy => ?_⟩
    have h := (smooth_complexify (hf i)).contDiffAt ((a.e i).open_source.mem_nhds hy)
    have e : gram X Y (complexify (b.v i + f ∘ a.e i)) y =
        b.metric i y + a.hessian f i y := by
      simpa only [one_mul, one_smul] using!
        gram_real_linear X Y 1 1 ((b.smooth_at hy).of_le (by norm_num)) (h.of_le (by norm_num))
    rw [e]
    exact p i y hy

theorem Rechart.admissible_iff (r : a.Rechart J) : (r.pull b).admissible f ↔ b.admissible f := by
  constructor
  · intro h
    obtain ⟨c,p⟩ := (r.pull b).admissible_iff.mp h
    have d := r.regular_of_pull (by simp) c
    exact b.admissible_iff.mpr ⟨d,(r.positive_iff b fun i => (d i).of_le (by norm_num)).mp p⟩
  · rintro ⟨u,h⟩
    exact ⟨_,r.represents h⟩

end Kahler.ComplexCover
