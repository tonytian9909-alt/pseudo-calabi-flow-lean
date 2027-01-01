module

public import Kahler.DirichletInterpolation
public import Kahler.CoverTwistIntegral

/-! # Weighted Laplacians along a closed affine segment

The reference potential b need not be either endpoint. Continuity is
relative to the closed interval, including the two endpoint operators.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (b k u : a.Potential)

/-- The polynomial interpolation of the weighted Laplacian gives
joint continuity even for a C² test. No derivative of the test
above the order of the operator occurs. -/
theorem continuous_segment_operator {v : X → ℝ} (hv : a.Twice v) :
    ContinuousOn (fun p : ℝ × X => Real.exp (b.ratio (k.segment u p.1) p.2) *
      (k.segment u p.1).laplacian v p.2) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  obtain ⟨t,A,_,diff,interp⟩ := k.segment_laplacian_interpolation u
  have c : Continuous (fun p : ℝ × X => ∑ i, A i p.1 *
      (Real.exp (k.ratio (k.segment u (t i)) p.2) *
        (k.segment u (t i)).laplacian v p.2)) :=
    continuous_finsetSum _ fun i _ => ((diff i).continuous.comp continuous_fst).mul
      (((k.continuous_ratio _).rexp.mul
        ((k.segment u (t i)).continuous_laplacian hv)).comp continuous_snd)
  refine (c.mul ((b.continuous_ratio k).rexp.comp continuous_snd)).continuousOn.congr ?_
  rintro ⟨t, x⟩ ht
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [← interp v t ht.1 x, mul_right_comm, ← Real.exp_add]
  simp only [ratio, ← Complex.add_re, sub_add_sub_cancel]

/-- The bound here may depend on the whole fixed segment. A uniform
one-sided bound over families can instead use log concavity. -/
theorem bounded_segment_ratio [CompactSpace X] :
    ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |b.ratio (k.segment u t) x| ≤ B := by
  have c := (b.exp_ratio_segment k u).log (fun _ _ => (Real.exp_pos _).ne')
  obtain ⟨B, bound⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn c
  refine ⟨B, fun t ht x => ?_⟩
  simpa only [Function.uncurry_apply_pair, Real.log_exp, Real.norm_eq_abs] using
    bound (t, x) ⟨ht, mem_univ x⟩

end Kahler.ComplexCover.Potential
