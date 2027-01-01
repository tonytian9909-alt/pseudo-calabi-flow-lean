module

public import Kahler.NormalCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Straight chart segments of bounded speed

In row coordinates the differential acts by right multiplication by the
Jacobian, so the conjugate velocity goes on the right of the complex metric.
For ω = i∂∂̄φ the squared real speed is twice this Hermitian quadratic form.
The step relation tests only the square of the bound. Nonnegativity of
costs is imposed separately when adding segment lengths.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Matrix Set Filter ComplexCoordinates ComplexHessian
open scoped ComplexOrder Topology

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {b k : a.Potential}

/-- A single segment, including both endpoints, in a common chart. -/
def step (b : a.Potential) (x y : X) (r : ℝ) : Prop :=
  ∃ (i : κ) (z v : ι → ℂ), a.e i z = x ∧ a.e i (z + v) = y ∧
    ∀ t ∈ Icc (0 : ℝ) 1, z + t • v ∈ (a.e i).source ∧
      2 * (v ⬝ᵥ b.metric i (z + t • v) *ᵥ star v).re ≤ r ^ 2

/-- The squared speed used in `step` is invariant under the actual real
differential of a holomorphic chart transition. -/
theorem speed_sq_transition (b : a.Potential) {i j : κ} {z : ι → ℂ}
    (hi : z ∈ (a.e i).source) (hj : a.e i z ∈ (a.e j).target) (v : ι → ℂ) :
    let w := fderiv ℝ (a.tr i j) z v
    2 * (v ⬝ᵥ b.metric i z *ᵥ star v).re =
      2 * (w ⬝ᵥ b.metric j (a.tr i j z) *ᵥ star w).re := by
  have d : DifferentiableAt ℂ (a.tr i j) z :=
    (a.transition i j z hi hj).differentiableAt (by norm_num)
  have e : fderiv ℝ (a.tr i j) z v = v ᵥ* jac (a.tr i j) z := by
    rw [d.fderiv_restrictScalars ℝ]
    change fderiv ℂ (a.tr i j) z v = _
    funext j'
    conv_lhs => rw [expand v]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.vecMul, dotProduct, jac_apply d]
  dsimp only
  rw [e, b.congruence hi hj, star_vecMul, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec v]

theorem step_refl (b : a.Potential) (x : X) : b.step x x 0 := by
  refine ⟨a.index x, a.point x, 0, a.point_eq x, by simpa using a.point_eq x, ?_⟩
  intro t _
  simp [a.point_mem x]

theorem step_symm {x y : X} {r : ℝ} (edge : b.step x y r) : b.step y x r := by
  obtain ⟨i, z, v, hx, hy, seg⟩ := edge
  refine ⟨i, z + v, -v, hy, by simpa using hx, fun t ht => ?_⟩
  have e : z + v + t • (-v) = z + (1 - t) • v := by
    rw [smul_neg, sub_smul, one_smul, add_assoc, sub_eq_add_neg]
  rw [e, star_neg, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  exact seg (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

theorem step_mono {L : ℝ} (hle : ∀ i y, y ∈ (a.e i).source →
    (((L ^ 2 : ℝ) : ℂ) • b.metric i y - k.metric i y).PosSemidef)
    {x y : X} {r : ℝ} (edge : b.step x y r) : k.step x y (L * r) := by
  obtain ⟨i, z, v, hx, hy, seg⟩ := edge
  refine ⟨i, z, v, hx, hy, fun t ht => ?_⟩
  obtain ⟨mem, cap⟩ := seg t ht
  refine ⟨mem, ?_⟩
  have h := (Complex.nonneg_iff.mp ((hle i _ mem).dotProduct_mulVec_nonneg (star v))).1
  rw [star_star, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at h
  rw [mul_pow]
  linarith only [h, mul_le_mul_of_nonneg_left cap (sq_nonneg L)]

theorem step_congr (h : ∀ i y, y ∈ (a.e i).source → k.metric i y = b.metric i y) :
    b.step = k.step := by
  have transfer {b k : a.Potential} (e : ∀ i y, y ∈ (a.e i).source → k.metric i y = b.metric i y)
      {x y : X} {r : ℝ} (edge : b.step x y r) : k.step x y r := by
    obtain ⟨i, z, v, hx, hy, seg⟩ := edge
    refine ⟨i, z, v, hx, hy, fun t ht => ?_⟩
    obtain ⟨mem, cap⟩ := seg t ht
    rw [e i _ mem]
    exact ⟨mem, cap⟩
  funext x y r
  exact propext ⟨transfer h, transfer (fun i y hy => (h i y hy).symm)⟩

theorem Represents.step_eq_of_const {c : ℝ} (h : b.Represents k (fun _ => c)) :
    b.step = k.step := by
  apply step_congr
  intro i y hy
  unfold metric
  apply gram_congr_const _ _ (c := (c : ℂ))
  filter_upwards [(a.e i).open_source.mem_nhds hy] with z hz
  change (k.v i z : ℂ) = (b.v i z : ℂ) + (c : ℂ)
  rw [← Complex.ofReal_add]
  exact congrArg Complex.ofReal (sub_eq_iff_eq_add'.mp (h i z hz))

theorem Represents.step_eq (h : b.Represents k 0) : b.step = k.step :=
  Represents.step_eq_of_const (c := 0) h

end Kahler.ComplexCover.Potential
