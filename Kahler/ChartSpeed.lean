module

public import Kahler.ChartStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform local control of chart speeds

On a compact part of a chart, the same neighborhood size works for every
unit direction. Homogeneity then gives a bound for every real velocity,
with a uniform factor independent of the chart and metric.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set Matrix Filter Metric ComplexHessian
open scoped ComplexOrder Topology Matrix.Norms.Operator

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (k : a.Potential)

local notation "E" => ι → ℂ

/-- Real speed for the convention ω = i∂∂̄φ. -/
def speed (i : κ) (y v : E) : ℝ :=
  Real.sqrt (2 * (v ⬝ᵥ k.metric i y *ᵥ star v).re)

theorem speed_nonneg (i : κ) (y v : E) : 0 ≤ k.speed i y v := Real.sqrt_nonneg _

theorem speed_transition {i j : κ} {z : E}
    (hi : z ∈ (a.e i).source) (hj : a.e i z ∈ (a.e j).target) (v : E) :
    k.speed i z v = k.speed j (a.tr i j z) (fderiv ℝ (a.tr i j) z v) :=
  congrArg Real.sqrt (k.speed_sq_transition hi hj v)

theorem speed_sq {i : κ} {y : E} (hy : y ∈ (a.e i).source) (v : E) :
    (k.speed i y v)^2 = 2 * (v ⬝ᵥ k.metric i y *ᵥ star v).re := by
  have h := (Complex.nonneg_iff.mp
    ((k.positive i y hy).posSemidef.dotProduct_mulVec_nonneg (star v))).1
  rw [star_star] at h
  exact Real.sq_sqrt (mul_nonneg zero_le_two h)

theorem speed_pos {i : κ} {y v : E} (hy : y ∈ (a.e i).source) (hv : v ≠ 0) :
    0 < k.speed i y v := by
  have h := (Complex.pos_iff.mp ((k.positive i y hy).dotProduct_mulVec_pos
    (star_ne_zero.mpr hv))).1
  rw [star_star] at h
  exact Real.sqrt_pos.mpr (mul_pos zero_lt_two h)

theorem speed_smul (i : κ) (y : E) (t : ℝ) (v : E) :
    k.speed i y (t • v) = |t| * k.speed i y v := by
  simp only [speed, star_smul, star_trivial, mulVec_smul, dotProduct_smul, smul_dotProduct,
    Complex.smul_re, smul_eq_mul]
  rw [show 2 * (t * (t * (v ⬝ᵥ k.metric i y *ᵥ star v).re)) =
    t ^ 2 * (2 * (v ⬝ᵥ k.metric i y *ᵥ star v).re) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

theorem continuousAt_speed {i : κ} {y : E} (hy : y ∈ (a.e i).source) (v : E) :
    ContinuousAt (fun p : (E) × (E) => k.speed i p.1 p.2) (y,v) := by
  have cg : ContinuousAt (k.metric i) y :=
    (contDiff_gram ComplexCoordinates.X ComplexCoordinates.Y (k.smooth_at hy)
      (m := 0) (by norm_num)).continuousAt
  have d : ContinuousAt (fun p : (E) × (E) => (k.metric i p.1, p.2)) (y,v) :=
    (cg.comp_of_eq (continuousAt_fst (p := (y,v))) rfl).prodMk continuousAt_snd
  have e : Continuous (fun p : Matrix ι ι ℂ × (E) => p.2) := continuous_snd
  have c : Continuous (fun p : Matrix ι ι ℂ × (E) => p.2 ⬝ᵥ p.1 *ᵥ star p.2) :=
    e.dotProduct (continuous_fst.matrix_mulVec e.star)
  have z := (c.continuousAt.comp d).re (K := ℂ)
  exact ((continuousAt_const (y := (2 : ℝ))).mul z).sqrt

/-- The comparison radius works even for a chart whose full domain is noncompact.
Only the center of comparison is required to belong to K. -/
theorem speed_near (i : κ) {K : Set (E)} (hk : IsCompact K) (h : K ⊆ (a.e i).source) :
    ∃ p : ℝ, 0 < p ∧ ∀ x ∈ K, ∀ y ∈ ball x p,
      y ∈ (a.e i).source ∧ ∀ v, k.speed i y v ≤ 2 * k.speed i x v := by
  let S := sphere (0 : E) 1
  let U := {p : ((E) × (E)) × (E) |
    k.speed i (p.1.1 + p.2) p.1.2 < 2 * k.speed i p.1.1 p.1.2}
  have inside : (K ×ˢ S) ×ˢ ({0} : Set (E)) ⊆ interior U := by
    rintro ⟨⟨x,v⟩,z⟩ ⟨⟨hx,hv⟩,(rfl : z = 0)⟩
    have pos := k.speed_pos (h hx) (norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp hv).trans_ne one_ne_zero))
    have c := k.continuousAt_speed (h hx) v
    have d : Continuous (fun p : ((E) × (E)) × (E) => (p.1.1 + p.2, p.1.2)) :=
      (continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd
    apply mem_interior_iff_mem_nhds.mpr
    refine (c.comp_of_eq (d.continuousAt (x := ((x,v),0))) (by simp)).eventually_lt
      (continuousAt_const.mul (c.comp_of_eq (continuousAt_fst (p := ((x,v),(0 : E)))) rfl)) ?_
    simp only [Function.comp_apply, add_zero]
    linarith
  obtain ⟨V,W,_,hw,hv,hw₀,bound⟩ := generalized_tube_lemma
    (hk.prod (isCompact_sphere (0 : E) 1)) isCompact_singleton isOpen_interior inside
  obtain ⟨p,hp,near⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hw₀ (mem_singleton _)))
  obtain ⟨r,hr,sub⟩ := hk.exists_cthickening_subset_open (a.e i).open_source h
  refine ⟨min p r, lt_min hp hr, fun x hx y hy => ?_⟩
  obtain ⟨le,lt⟩ := lt_min_iff.mp (mem_ball.mp hy)
  refine ⟨sub (mem_cthickening_of_dist_le _ x _ _ hx lt.le),fun v => ?_⟩
  by_cases hz : v = 0
  · simp [speed,hz]
  have hu : ‖v‖⁻¹ • v ∈ S :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hz)
  have mem : y - x ∈ W := near (mem_ball.mpr (by rwa [dist_zero_right,← dist_eq_norm]))
  have e : k.speed i (x + (y - x)) (‖v‖⁻¹ • v) < 2 * k.speed i x (‖v‖⁻¹ • v) :=
    interior_subset (bound (show ((x,‖v‖⁻¹ • v),y-x) ∈ V ×ˢ W from ⟨hv ⟨hx,hu⟩,mem⟩))
  rw [add_sub_cancel, speed_smul, speed_smul, mul_left_comm] at e
  exact le_of_mul_le_mul_left e.le (abs_pos.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hz)))

/-- Every sufficiently short displacement from a point in the neighborhood
gives an admissible edge. The step size may depend on the velocity. -/
theorem local_speed (i : κ) {K : Set (E)} (hk : IsCompact K) (h : K ⊆ (a.e i).source) :
    ∃ p : ℝ, 0 < p ∧ ∀ x ∈ K, ∀ v : E, ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ ball x p,
      k.step (a.e i y) (a.e i (y + t • v)) (|t| * (2 * k.speed i x v)) := by
  obtain ⟨p,hp,near⟩ := k.speed_near i hk h
  refine ⟨p/2,half_pos hp,fun x hx v => ?_⟩
  have small : ∀ᶠ t : ℝ in 𝓝 0, ‖t • v‖ < p/2 :=
    (continuous_id.smul continuous_const).norm.continuousAt
      (gt_mem_nhds (by simpa using half_pos hp))
  filter_upwards [small] with t ht y hy
  refine ⟨i,y,t • v,rfl,rfl,fun s hs => ?_⟩
  have mem : y + s • t • v ∈ ball x p := by
    apply mem_ball.mpr
    refine (dist_triangle _ y _).trans_lt ?_
    rw [dist_self_add_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    have h₁ := (mul_le_of_le_one_left (norm_nonneg (t • v)) hs.2).trans_lt ht
    exact (add_lt_add h₁ (mem_ball.mp hy)).trans_eq (add_halves _)
  obtain ⟨source,cmp⟩ := near x hx _ mem
  refine ⟨source,?_⟩
  rw [← k.speed_sq source, speed_smul]
  exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (k.speed_nonneg _ _ _))
    (mul_le_mul_of_nonneg_left (cmp v) (abs_nonneg _)) 2

end Kahler.ComplexCover.Potential
