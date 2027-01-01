module

public import Kahler.Parabolic.ParabolicExtrema
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A bounded C² distance barrier

For (3.61), truncate the normalized barrier with a concave cubic.
The supporting affine function at each point suffices to control
the Laplacian simultaneously for all metrics on the cover.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Filter Set
open scoped Topology

private noncomputable def positivePow (n : ℕ) (x : ℝ) := (max x 0)^n

private theorem positivePow_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (positivePow (n+2)) (↑(n+2 : ℕ) * positivePow (n+1) x) x := by
  have neg (h : x ≤ 0) : HasDerivWithinAt (positivePow (n+2))
      (↑(n+2 : ℕ) * positivePow (n+1) x) (Iic 0) x := by
    rw [show positivePow (n+1) x = 0 by simp [positivePow, max_eq_right h], mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr ?_ ?_
    · intro y hy
      simp [positivePow, max_eq_right (show y ≤ 0 from hy)]
    · simp [positivePow, max_eq_right h]
  have pos (h : 0 ≤ x) : HasDerivWithinAt (positivePow (n+2))
      (↑(n+2 : ℕ) * positivePow (n+1) x) (Ici 0) x := by
    rw [show positivePow (n+1) x = x^(n+1) by simp [positivePow, max_eq_left h]]
    refine (hasDerivAt_pow (n+2) x).hasDerivWithinAt.congr ?_ ?_
    · intro y hy
      exact congrArg (· ^ (n+2)) (max_eq_left (show 0 ≤ y from hy))
    · exact congrArg (· ^ (n+2)) (max_eq_left h)
  rcases lt_trichotomy x 0 with h|h|h
  · exact (neg h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((neg h.le).union (pos h.ge)).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · exact (pos h.le).hasDerivAt (Ici_mem_nhds h)

private noncomputable def profile (x : ℝ) := 1 - positivePow 3 (1-x)

private theorem profile_twice : ContDiff ℝ 2 profile := by
  have diff (n : ℕ) : Differentiable ℝ (positivePow (n+2)) :=
    fun x => (positivePow_deriv n x).differentiableAt
  have d (n : ℕ) : deriv (positivePow (n+2)) =
      (fun x => ↑(n+2 : ℕ) * positivePow (n+1) x) :=
    funext fun x => (positivePow_deriv n x).deriv
  have sq : ContDiff ℝ 1 (positivePow (0+2)) := by
    rw [contDiff_one_iff_deriv, d]
    exact ⟨diff _, continuous_const.mul ((continuous_id.max continuous_const).pow _)⟩
  have cube : ContDiff ℝ 2 (positivePow (1+2)) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, d]
    exact ⟨diff _,by simp,contDiff_const.mul sq⟩
  exact contDiff_const.sub (cube.comp (contDiff_const.sub contDiff_id))

private theorem profile_one {s : ℝ} (h : 1 ≤ s) : profile s = 1 := by
  simp [profile, positivePow, max_eq_right (sub_nonpos.mpr h)]

private theorem profile_tangent {s : ℝ} (hs : 0 ≤ s) :
    ∃ c ∈ Icc (0 : ℝ) 3, ∀ t, c * s - profile s ≤ c * t - profile t := by
  rcases le_total 1 s with h|h
  · refine ⟨0,⟨le_rfl,by norm_num⟩,fun t => ?_⟩
    rw [profile_one h,zero_mul,zero_mul]
    exact sub_le_sub_left (sub_le_self _ (pow_nonneg (le_max_right _ _) 3)) _
  let p := 1 - s
  have hp : 0 ≤ p := sub_nonneg.mpr h
  have hp' : p ≤ 1 := sub_le_self _ hs
  refine ⟨3 * p^2,⟨mul_nonneg (by norm_num) (sq_nonneg _),
    mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hp hp')⟩,?_⟩
  intro t
  let q := max (1-t) 0
  have hq : 0 ≤ q := le_max_right _ _
  have cub : 0 ≤ (q-p)^2 * (q+2*p) :=
    mul_nonneg (sq_nonneg _) (add_nonneg hq (mul_nonneg zero_le_two hp))
  have cmp := mul_le_mul_of_nonneg_left (show 1-t ≤ q from le_max_left _ _) (sq_nonneg p)
  rw [show profile s = 1-p^3 by simp [profile, positivePow, p, max_eq_left (sub_nonneg.mpr h)]]
  change _ ≤ _ - (1-q^3)
  unfold p at *
  linarith only [cub,cmp]

private theorem profile_bounds {s : ℝ} (hs : 0 ≤ s) :
    min s 1 ≤ profile s ∧ profile s ≤ 1 ∧ profile s ≤ 3 * s := by
  have nz : 0 ≤ max (1-s) 0 := le_max_right _ _
  have le : max (1-s) 0 ≤ 1 := max_le (sub_le_self _ hs) zero_le_one
  refine ⟨?_,sub_le_self _ (pow_nonneg nz 3),?_⟩
  · rcases le_total 1 s with h|h
    · rw [profile_one h, min_eq_right h]
    have cmp := pow_le_of_le_one nz le (by decide : 3 ≠ 0)
    rw [max_eq_left (sub_nonneg.mpr h)] at cmp
    rw [min_eq_left h,profile,positivePow,max_eq_left (sub_nonneg.mpr h)]
    linarith
  · obtain ⟨c,hc,tan⟩ := profile_tangent (s := 0) le_rfl
    have zero : profile 0 = 0 := by norm_num [profile,positivePow]
    linarith only [tan s,zero,mul_le_mul_of_nonneg_right hc.2 hs]

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X}

/-- Bounded truncation of a local distance barrier for (3.61).
The distance need only be continuous, and both the lower bound for v
and the upper bound for its Laplacian are used solely inside d < 2A. -/
theorem cap {d v : X → ℝ} {A : ℝ} (hd : Continuous d) (hp : ∀ x, 0 ≤ d x)
    (ha : 0 < A) (hv : a.Twice v) (low : ∀ x, d x < 2*A → d x ≤ v x) :
    ∃ f : X → ℝ, a.Twice f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, min (d x) A ≤ A * f x) ∧ (∀ x, d x < 2*A → A * f x ≤ 3 * v x) ∧
      ∀ (k : a.Potential) (x : X) (L : ℝ), 0 ≤ L →
        (d x < 2*A → k.laplacian v x ≤ L) → A * k.laplacian f x ≤ 3 * L := by
  let f (y : X) := if d y < 2*A then profile (v y / A) else 1
  have inner {x : X} (h : d x < 2*A) : f x = profile (v x / A) := ite_eq_left h
  have outer {x : X} (h : A ≤ d x) : f x = 1 := by
    by_cases h' : d x < 2*A
    · exact (inner h').trans (profile_one ((one_le_div ha).mpr (h.trans (low x h'))))
    exact ite_eq_right h'
  have nonneg {x : X} (h : d x < 2*A) : 0 ≤ v x / A :=
    div_nonneg ((hp x).trans (low x h)) ha.le
  have smooth : a.Twice f := by
    intro i y hy
    have cont := hd.continuousAt.comp ((a.e i).continuousAt hy)
    by_cases h : d (a.e i y) < 2*A
    · have near : f ∘ a.e i =ᶠ[𝓝 y] profile ∘ (fun z => (v ∘ a.e i) z / A) :=
        (cont.eventually (gt_mem_nhds h)).mono fun _ hz => inner hz
      have d₂ := (hv i).contDiffAt ((a.e i).open_source.mem_nhds hy)
      exact ((profile_twice.contDiffAt.comp y (d₂.div_const A)).congr_of_eventuallyEq
        near).contDiffWithinAt
    · have big : A < d (a.e i y) := by linarith
      have near : f ∘ a.e i =ᶠ[𝓝 y] fun _ => 1 :=
        (cont.eventually (lt_mem_nhds big)).mono fun _ hz => outer hz.le
      exact (contDiffAt_const.congr_of_eventuallyEq near).contDiffWithinAt
  have bounds (x : X) : f x ∈ Icc (0 : ℝ) 1 := by
    by_cases h : d x < 2*A
    · rw [inner h]
      obtain ⟨lo,hi,_⟩ := profile_bounds (nonneg h)
      exact ⟨(le_min (nonneg h) zero_le_one).trans lo,hi⟩
    rw [show f x = 1 from ite_eq_right h]
    exact ⟨zero_le_one,le_rfl⟩
  refine ⟨f,smooth,bounds,?_,?_,?_⟩
  · intro x
    rcases le_total A (d x) with h|h
    · rw [outer h,mul_one,min_eq_right h]
    have hi : d x < 2*A := by linarith
    rw [min_eq_left h,inner hi,← div_le_iff₀' ha]
    exact (le_min (div_le_div_of_nonneg_right (low x hi) ha.le)
      ((div_le_one ha).mpr h)).trans (profile_bounds (nonneg hi)).1
  · intro x h
    rw [inner h]
    refine (mul_le_mul_of_nonneg_left (profile_bounds (nonneg h)).2.2 ha.le).trans_eq ?_
    rw [mul_left_comm A 3,mul_div_cancel₀ _ ha.ne']
  intro k x L hL lap
  suffices ∃ c : ℝ, c * k.laplacian v x ≤ 3 * L ∧
      IsLocalMin (fun y => c * v y + -A * f y) x by
    obtain ⟨c,le,hm⟩ := this
    have sign := k.laplacian_nonneg_of_isLocalMin (hv.linear smooth c (-A)) hm
    rw [k.laplacian_linear hv smooth] at sign
    linarith only [le,sign]
  by_cases h : d x < 2*A
  · obtain ⟨c,hc,tan⟩ := profile_tangent (nonneg h)
    refine ⟨c,(mul_le_mul_of_nonneg_left (lap h) hc.1).trans
      (mul_le_mul_of_nonneg_right hc.2 hL),?_⟩
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds h)] with y hy
    have cmp := mul_le_mul_of_nonneg_left (tan (v y / A)) ha.le
    rw [mul_sub,mul_sub,mul_left_comm A c,mul_div_cancel₀ _ ha.ne',
      mul_left_comm A c,mul_div_cancel₀ _ ha.ne'] at cmp
    rw [inner h,inner hy]
    linarith only [cmp]
  · refine ⟨0,by rw [zero_mul]; exact mul_nonneg (by norm_num) hL,?_⟩
    have e : f x = 1 := ite_eq_right h
    exact Eventually.of_forall fun y => by
      simp only [e,zero_mul,zero_add]
      exact mul_le_mul_of_nonpos_left (bounds y).2 (neg_nonpos.mpr ha.le)

end Kahler.ComplexCover.Potential
