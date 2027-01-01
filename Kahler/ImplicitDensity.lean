module

public import Kahler.UpperClassical
public import Kahler.Pluripotential.ContactVolume
import Mathlib.Tactic.NormNum

/-! # A maximum principle for the implicit Monge–Ampère equation

Write the old potential minus the new one as −t times the new log
density. At a maximum of the new log density this difference has
nonnegative complex Hessian, so the old volume is at least as large
at that point. Reversing the two metrics yields the other inequality.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set ComplexCoordinates
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u v w : a.Potential} {f : M → ℝ} {t B : ℝ}

/-- Local comparison of volume ratios at a minimum of a difference
of potentials. The reference metric is arbitrary. -/
theorem Represents.ratio_le_at_min (h : v.Represents u f) (b : a.Potential)
    {x : M} (hm : IsLocalMin f x) : b.ratio v x ≤ b.ratio u x := by
  have hy := a.point_mem x
  have m : IsLocalMin (f ∘ a.e (a.index x)) (a.point x) :=
    IsLocalMin.comp_continuous (by rw [point_eq]; exact hm) ((a.e _).continuousAt hy)
  have d := (h.smooth _).contDiffAt ((a.e _).open_source.mem_nhds hy)
  have p := gram_posSemidef_of_isLocalMin (d.of_le (by norm_num)) m
  rw [h.gram hy] at p
  have det : (v.metric (a.index x) (a.point x)).det.re ≤
      (u.metric (a.index x) (a.point x)).det.re := by
    simpa only [one_pow, one_mul] using Contact.det_lower_of_sub_posSemidef
      (B := v.metric (a.index x) (a.point x)) (H := u.metric (a.index x) (a.point x))
      zero_lt_one (v.positive _ _ hy) (by simpa using p)
  have cmp : b.ratio v (a.e (a.index x) (a.point x)) ≤
      b.ratio u (a.e (a.index x) (a.point x)) := by
    rw [b.ratio_log v hy, b.ratio_log u hy]
    exact sub_le_sub (Real.log_le_log (Complex.pos_iff.mp (v.metric_det_pos hy)).1 det) le_rfl
  simpa only [point_eq] using cmp

variable [CompactSpace M]

/-- To test an upper bound it suffices to consider points where the
old volume dominates the new one. -/
theorem Represents.implicit_upper (h : v.Represents u (fun x => -t * f x))
    (ht : 0 < t) (b : a.Potential)
    (bound : ∀ y, b.ratio v y ≤ b.ratio u y → f y ≤ B) (x : M) : f x ≤ B := by
  have c := a.continuous_test (fun i => (h.smooth i).of_le (by norm_num))
  obtain ⟨y, _, hm⟩ := isCompact_univ.exists_isMinOn ⟨x, mem_univ _⟩ c.continuousOn
  have cmp : -t * f y ≤ -t * f x := hm (mem_univ x)
  rw [neg_mul, neg_mul, neg_le_neg_iff] at cmp
  exact (le_of_mul_le_mul_left cmp ht).trans
    (bound y (h.ratio_le_at_min b (hm.isLocalMin (by simp))))

/-- The implicit update preserves the pointwise bounds on the log
density, uniformly in the positive step size, as in (2.10a). -/
theorem Represents.implicit_density (h : v.Represents u (fun x => -t * b.ratio v x))
    (ht : 0 < t) (hf : ∀ x, |b.ratio u x| ≤ B) : ∀ x, |b.ratio v x| ≤ B := by
  have k : u.Represents v (fun x => -t * (-b.ratio v x)) := by
    simpa only [Pi.neg_def, mul_neg] using h.symm
  intro x
  apply abs_le.mpr
  refine ⟨neg_le.mp (k.implicit_upper ht b ?_ x),
    h.implicit_upper ht b (fun y hy => hy.trans (abs_le.mp (hf y)).2) x⟩
  intro y hy
  exact neg_le.mpr ((abs_le.mp (hf y)).1.trans hy)

/-- Two implicit updates have identical log densities and agree in
every chart source. No conditions are imposed outside those sources. -/
theorem Represents.implicit_unique (h : v.Represents u (fun x => -t * b.ratio v x))
    (k : w.Represents u (fun x => -t * b.ratio w x)) (ht : 0 < t) :
    b.ratio v = b.ratio w ∧ v.Represents w 0 := by
  have le {v w : a.Potential} (hv : v.Represents u (fun x => -t * b.ratio v x))
      (hw : w.Represents u (fun x => -t * b.ratio w x)) : b.ratio v ≤ b.ratio w := by
    have diff : v.Represents w (fun x => -t * (b.ratio v x - b.ratio w x)) := by
      intro i y hy
      simpa only [sub_sub_sub_cancel_left, mul_sub] using
        congrArg₂ (· - ·) (hv i y hy) (hw i y hy)
    exact fun x => sub_nonpos.mp (diff.implicit_upper ht b (fun _ => sub_nonpos.mpr) x)
  have eq := le_antisymm (le h k) (le k h)
  refine ⟨eq, fun i y hy => ?_⟩
  rw [eq] at h
  exact sub_eq_zero.mpr (sub_right_injective ((k i y hy).trans (h i y hy).symm))

end Kahler.ComplexCover.Potential
