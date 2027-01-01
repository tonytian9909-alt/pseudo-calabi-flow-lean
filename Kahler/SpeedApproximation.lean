module

public import Kahler.ChartLipschitz
import Kahler.CoverPartition
import Kahler.WeightedDerivative
import Kahler.SpeedDual
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth approximation with a uniform directional bound

Choose the accuracy after bounding the derivatives of a fixed partition
in the given metric. Only this accuracy depends on the metric. The factor
three below is independent of both the metric and the partition.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Filter Set
open scoped Topology

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace X]
  [CompactSpace X] {a : ComplexCover ι κ X} (k : a.Potential)

private theorem partition_budget {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ x v,
      δ * (∑ i, |fderiv ℝ (a.cutoffs.w i ∘ a.e (a.index x)) (a.point x) v|) ≤
        k.speed (a.index x) (a.point x) v := by
  let W (x : X) := ∑ i, 2 * k.length (a.cutoffs.w i) x
  have cont : Continuous W := continuous_finsetSum _ fun i _ => continuous_const.mul
    (k.continuous_length (fun j => (a.cutoffs_test i j).of_le (by norm_num)))
  obtain ⟨M,cap⟩ := isCompact_univ.bddAbove_image cont.continuousOn
  have mp : 0 < max M 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨min ε (max M 1)⁻¹,lt_min he (inv_pos.mpr mp),min_le_left _ _,fun x v => ?_⟩
  let V := k.speed (a.index x) (a.point x) v
  have hv : 0 ≤ V := k.speed_nonneg _ _ _
  have b : W x ≤ max M 1 := (cap (mem_image_of_mem _ (mem_univ x))).trans (le_max_left _ _)
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Finset.sum_nonneg
    fun _ _ => abs_nonneg _)).trans ((inv_mul_le_iff₀ mp).mpr ?_)
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => k.apply_le_length (a.cutoffs_test i) x v)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right b hv

/-- No smoothness of f, nor differentiability of a distance function,
is required. The bounds hold even where several charts are active. -/
theorem approximate_speed {f : X → ℝ} (hf : Continuous f)
    (lip : ∀ x y r, 0 ≤ r → k.step x y r → |f y - f x| ≤ r)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : X → ℝ, a.Twice g ∧ ∀ x, |g x - f x| ≤ ε ∧
      ∀ v, |fderiv ℝ (g ∘ a.e (a.index x)) (a.point x) v| ≤
        3 * k.speed (a.index x) (a.point x) v := by
  obtain ⟨δ,hd,small,cost⟩ := k.partition_budget he
  choose g reg control using fun i =>
    k.approximate_in_chart (isClosed_tsupport _) (a.cutoffs.support i) hf lip hd
  let G := ∑ i, a.cutoffs.w i * g i
  have hG : G ∈ a.Test :=
    a.Test.sum_mem fun i _ j => (a.cutoffs_test i j).mul (reg i j)
  refine ⟨G,hG,fun x => ?_⟩
  let e := a.e (a.index x)
  let y := a.point x
  have mem : y ∈ e.source := a.point_mem x
  have base : e y = x := a.point_eq x
  have t : Tendsto e (𝓝 y) (𝓝 x) := by simpa only [base] using (e.continuousAt mem).tendsto
  have diff {p : X → ℝ} (h : a.Twice p) : DifferentiableAt ℝ (p ∘ e) y :=
    ((h _).contDiffAt (e.open_source.mem_nhds mem)).differentiableAt (by norm_num)
  have pair (v) : |G x - f x| ≤ δ ∧
      |fderiv ℝ (G ∘ e) y v| ≤ 3 * k.speed (a.index x) y v := by
    let V := k.speed (a.index x) y v
    have est := weighted_derivative (w := fun i => a.cutoffs.w i ∘ e)
      (g := fun i => g i ∘ e) (x := y) (c := f x) (A := 2*V) v hd.le
      (fun z => a.cutoffs.one (e z)) (fun i => a.cutoffs_nonneg i _)
      (fun i => diff (a.cutoffs_test i)) (fun i => diff (reg i))
      (fun i => by
        by_cases hx : x ∈ tsupport (a.cutoffs.w i)
        · right
          exact ⟨by rw [Function.comp_apply,base]; exact (control i x hx).1,
            (control i x hx).2 v⟩
        · exact Or.inl ((notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto t))
    constructor
    · simpa only [Function.comp_apply,base,G,Finset.sum_apply,Pi.mul_apply] using est.1
    · have eq : G ∘ e = fun z => ∑ i, (a.cutoffs.w i ∘ e) z * (g i ∘ e) z := by
        ext z
        simp only [G,Function.comp_apply,Finset.sum_apply,Pi.mul_apply]
      rw [eq]
      exact est.2.trans ((add_le_add le_rfl (cost x v)).trans_eq (show 2*V + V = 3*V by ring))
  exact ⟨(pair 0).1.trans small,fun v => (pair v).2⟩

end Kahler.ComplexCover.Potential
