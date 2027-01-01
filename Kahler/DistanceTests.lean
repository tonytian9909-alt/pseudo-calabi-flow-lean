module

public import Kahler.ChartBiLip
public import Kahler.CoverApproximation
import Kahler.LocalExtension
import Mathlib.Tactic.FieldSimp

/-! # Finite real tests detecting background distance

Near the diagonal, extend finitely many linear chart coordinates. Off the
diagonal, a single separating scalar works locally. Compactness then gives
a family independent of the center and of any second metric.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set Filter
open scoped Topology NNReal

variable {ι κ X : Type*} [Fintype ι] [MetricSpace X] [CompactSpace X]
  {a : ComplexCover ι κ X}

theorem exists_coordinate_test {x : X} {i : κ} (hx : x ∈ (a.e i).target)
    (L : (ι → ℂ) →L[ℝ] ℝ) :
    ∃ f : a.Test, f.val =ᶠ[𝓝 x] L ∘ (a.e i).symm := by
  have reg : a.TwiceOn (a.e i).target (L ∘ (a.e i).symm) := by
    intro j y hy
    have tr : ContDiffAt ℝ 2 (a.tr j i) y :=
      ((a.transition j i y hy.1 hy.2).restrict_scalars ℝ).of_le (by norm_num)
    exact (L.contDiff.contDiffAt.comp y tr).contDiffWithinAt
  obtain ⟨f, smooth, eq⟩ := a.local_extension (a.e i).open_target isClosed_singleton
    (singleton_subset_iff.mpr hx) reg
  exact ⟨⟨f, smooth⟩, eq x rfl⟩

namespace Potential.BackgroundDistance
variable [DecidableEq ι] {b : a.Potential} (base : b.BackgroundDistance)
include base

theorem local_tests (x : X) :
    ∃ s : Finset a.Test, ∀ᶠ z : X × X in 𝓝 (x,x),
      ∃ f ∈ s, dist z.1 z.2 ≤ |f.val z.1 - f.val z.2| := by
  classical
  obtain ⟨i, hx⟩ := a.covers x
  let e := a.e i
  obtain ⟨K, U, hu, lip⟩ := base.chart_forward i _ (e.map_target hx)
  let A := (Module.finBasis ℝ (ι → ℂ)).equivFunL
  let J := Fin (Module.finrank ℝ (ι → ℂ))
  let L (j : J) := (ContinuousLinearMap.proj j).comp A.toContinuousLinearMap
  choose g eq using fun j => exists_coordinate_test hx (L j)
  let c : ℝ := K * ‖A.symm.toContinuousLinearMap‖
  have hc : 0 ≤ c := mul_nonneg K.coe_nonneg (norm_nonneg _)
  let s := insert (0 : a.Test) (Finset.univ.image (fun j => c • g j))
  refine ⟨s, ?_⟩
  have near : ∀ᶠ y in 𝓝 x, y ∈ e.target ∧ e.symm y ∈ U ∧
      ∀ j, (g j).val y = A (e.symm y) j :=
    Eventually.and (e.open_target.mem_nhds hx)
      (Eventually.and ((e.continuousAt_symm hx).preimage_mem_nhds hu)
        (eventually_all.mpr fun j => eq j))
  filter_upwards [(continuous_fst.tendsto (x,x)).eventually near,
    (continuous_snd.tendsto (x,x)).eventually near] with z h₁ h₂
  obtain ⟨f, hf, cap⟩ := s.exists_max_image (fun f => |f.val z.1 - f.val z.2|)
    ⟨0, Finset.mem_insert_self ..⟩
  refine ⟨f, hf, ?_⟩
  have bd := lip.dist_le_mul _ h₁.2.1 _ h₂.2.1
  rw [e.right_inv h₁.1, e.right_inv h₂.1] at bd
  have inv := A.symm.lipschitzWith.dist_le_mul (A (e.symm z.1)) (A (e.symm z.2))
  rw [A.symm_apply_apply, A.symm_apply_apply] at inv
  refine (bd.trans (mul_le_mul_of_nonneg_left inv K.coe_nonneg)).trans ?_
  rw [← mul_assoc]
  change c * dist (A (e.symm z.1)) (A (e.symm z.2)) ≤ _
  rcases hc.eq_or_lt with zero | pos
  · rw [← zero, zero_mul]
    exact abs_nonneg _
  apply (le_div_iff₀' pos).mp
  refine (dist_pi_le_iff (div_nonneg (abs_nonneg _) hc)).mpr fun j => ?_
  rw [Real.dist_eq, ← h₁.2.2 j, ← h₂.2.2 j, le_div_iff₀' pos]
  have h := cap (c • g j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  change |c * (g j).val z.1 - c * (g j).val z.2| ≤ _ at h
  rwa [← mul_sub, abs_mul, abs_of_nonneg hc] at h

private theorem pair_tests (z : X × X) :
    ∃ s : Finset a.Test, ∀ᶠ p : X × X in 𝓝 z,
      ∃ f ∈ s, dist p.1 p.2 ≤ |f.val p.1 - f.val p.2| := by
  obtain ⟨x, y⟩ := z
  by_cases h : x = y
  · subst y
    exact base.local_tests x
  obtain ⟨_, ⟨f, hf, rfl⟩, ne⟩ := a.test4_separates h
  have hn : 0 < |f x - f y| := abs_pos.mpr (sub_ne_zero.mpr ne)
  let c := (dist x y + 1) / |f x - f y|
  let F : a.Test := ⟨fun z => c * f z, fun j =>
    contDiffOn_const.mul ((hf j).of_le (by norm_num))⟩
  have lt : dist x y < |F.val x - F.val y| := by
    have cp : 0 < c := by unfold c; positivity
    change dist x y < |c * f x - c * f y|
    rw [← mul_sub, abs_mul, abs_of_pos cp]
    unfold c
    rw [div_mul_cancel₀ _ hn.ne']
    exact lt_add_one _
  have cf : Continuous F.val := a.continuous_val F
  have reg : Continuous (fun p : X × X => |F.val p.1 - F.val p.2|) :=
    ((cf.comp continuous_fst).sub (cf.comp continuous_snd)).abs
  refine ⟨{F}, ?_⟩
  filter_upwards [(isOpen_lt continuous_dist reg).mem_nhds
    (show (x,y) ∈ {p : X × X | dist p.1 p.2 < |F.val p.1 - F.val p.2|} from lt)] with p hp
  exact ⟨F, Finset.mem_singleton_self _, le_of_lt hp⟩

/-- A finite sum of squared differences that vanishes at the center and
dominates the squared background distance everywhere. -/
theorem distance_sq_le_tests :
    ∃ s : Finset a.Test, ∀ x y : X,
      dist x y ^ 2 ≤ ∑ f ∈ s, (f.val x - f.val y) ^ 2 := by
  classical
  choose tests near using base.pair_tests
  let U (z : X × X) := {p : X × X |
    ∃ f ∈ tests z, dist p.1 p.2 ≤ |f.val p.1 - f.val p.2|}
  obtain ⟨s, _, cov⟩ := isCompact_univ.elim_nhds_subcover U (fun z _ => near z)
  refine ⟨s.biUnion tests, fun x y => ?_⟩
  obtain ⟨z, hz, f, hf, le⟩ := mem_iUnion₂.mp (cov (mem_univ (x, y)))
  have cap := pow_le_pow_left₀ dist_nonneg le 2
  rw [sq_abs] at cap
  exact cap.trans (Finset.single_le_sum (f := fun f : a.Test => (f.val x - f.val y)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_biUnion.mpr ⟨z, hz, hf⟩))

end Potential.BackgroundDistance
end Kahler.ComplexCover
