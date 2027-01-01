module

public import PCF.LCMA.HeatAverage
public import Kahler.ParabolicExtrema
public import Kahler.ImplicitDensity
public import Kahler.TraceOrder
import Mathlib.Tactic.Linarith

/-! # The upper heat drift in Tian–Zheng, Claim 3.24

At heat time one the generator for the metric k/s is s Δₖ. The implicit
equation turns a bound by the trace of u into a constant Laplacian bound
after adding a multiple of the new log density. The final approximation
step only needs positivity and preservation of constants.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {b k u : a.Potential} {P : Markov X} {s B : ℝ}

/-- The time-one heat estimate for data with an upper bound on the generator. -/
def HeatUpper (P : Markov X) (k : a.Potential) (s : ℝ) : Prop :=
  ∀ v : C(X, ℝ), a.Twice v → ∀ L : ℝ, (∀ x, s * k.laplacian v x ≤ L) →
    ∀ x, P.op v x ≤ v x + L

/-- Removing a bounded correction from a one-sided displacement estimate. -/
theorem Markov.remove_correction (P : Markov X) {v f : C(X, ℝ)} {c n : ℝ}
    (bound : ∀ y, |f y| ≤ B) (nonneg : 0 ≤ c) (x : X)
    (h : P.op (v + c • f) x ≤ (v + c • f) x + c * n) :
    P.op v x ≤ v x + c * (n + 2 * B) := by
  have lower := P.mono (f := (-B) • 1) (h := f)
    (fun y => by simpa using (abs_le.mp (bound y)).1) x
  simp only [map_add, map_smul, P.unit, add_apply, smul_apply, smul_eq_mul,
    one_apply, mul_one] at h lower
  linarith only [h, mul_le_mul_of_nonneg_left lower nonneg,
    mul_le_mul_of_nonneg_left (abs_le.mp (bound x)).2 nonneg]

variable [CompactSpace X]

/-- The classical heat equation suffices. No derivative at time zero or
commutation of the heat operator with the Laplacian is assumed. -/
theorem HeatUpper.of_heatEquation (Q : ℝ → Markov X) (hs : 0 ≤ s)
    (initial : ∀ v : C(X, ℝ), (Q 0).op v = v)
    (cont : ∀ v : C(X, ℝ), a.Twice v →
      ContinuousOn (fun p : ℝ × X => (Q p.1).op v p.2) (Icc 0 1 ×ˢ univ))
    (space : ∀ v : C(X, ℝ), a.Twice v → ∀ t ∈ Ioc (0 : ℝ) 1, a.Twice ((Q t).op v))
    (time : ∀ v : C(X, ℝ), a.Twice v → ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x,
      HasDerivWithinAt (fun r => (Q r).op v x)
        (s * k.laplacian ((Q t).op v) x) (Icc 0 1) t) : HeatUpper (Q 1) k s := by
  intro v hv L hL x
  by_contra! fail
  obtain ⟨c, lc, cx⟩ := exists_between (show L < (Q 1).op v x - v x by linarith only [fail])
  let g : ℝ × X → ℝ := fun p => v p.2 - (Q p.1).op v p.2 + c * p.1
  have gc : ContinuousOn g (Icc 0 1 ×ˢ univ) :=
    ((v.continuous.comp continuous_snd).continuousOn.sub (cont v hv)).add
      (continuous_const.mul continuous_fst).continuousOn
  have last : (1, x) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set X) :=
    ⟨right_mem_Icc.mpr zero_le_one, mem_univ x⟩
  obtain ⟨⟨t,y⟩, ⟨ht,_⟩, hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
    ⟨_, last⟩ gc
  change t ∈ Icc (0 : ℝ) 1 at ht
  have min_at (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (z : X) :
      v y - (Q t).op v y + c * t ≤ v z - (Q r).op v z + c * r :=
    hm (a := (r,z)) ⟨hr, mem_univ z⟩
  have pos : t ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨ht.1.lt_of_ne ?_, ht.2⟩
    intro eq
    have h := min_at 1 last.1 x
    rw [← eq, initial] at h
    linarith only [h, cx]
  have dt := ComplexCover.time_nonpos_of_min pos
    (((time v hv t pos y).const_sub (v y)).add
      ((hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).const_mul c))
    (fun r hr => min_at r hr y)
  have dx := k.laplacian_nonneg_of_isLocalMin (hv.linear (space v hv t pos) 1 (-1))
    (x := y) (Filter.Eventually.of_forall fun z => by
      simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using!
        le_of_add_le_add_right (min_at t ht z))
  rw [k.laplacian_linear hv (space v hv t pos), one_mul, neg_one_mul, ← sub_eq_add_neg] at dx
  exact lc.not_ge (le_trans (by linarith only [dt])
    ((mul_le_mul_of_nonneg_left (sub_nonneg.mp dx) hs).trans (hL y)))

private theorem corrected_lap {z w n T L : ℝ} (hs : 0 < s)
    (lap : z ≤ L * T) (tr : s * w = n - T) :
    s * (z + L * s * w) ≤ L * s * n := by
  linarith only [mul_le_mul_of_nonneg_left lap hs.le, congrArg (fun q => L*s*q) tr]

/-- The correction in (3.62), contracted against k. The bound uses the
old density only and has no dependence on the truncation height. -/
theorem HeatUpper.drift (heat : HeatUpper P k s)
    (step : k.Represents u (fun x => -s * b.ratio k x)) (hs : 0 < s)
    (hf : ∀ x, |b.ratio u x| ≤ B) (v : C(X, ℝ)) (hv : a.Twice v)
    {L : ℝ} (hl : 0 ≤ L) (lap : ∀ x, k.laplacian v x ≤ L * Wedge.trace (u.frame k x).w)
    (x : X) : P.op v x ≤ v x + (L * s) * ((Fintype.card ι : ℝ) + 2 * B) := by
  let f : C(X, ℝ) := ⟨b.ratio k, b.continuous_ratio k⟩
  have smooth : a.Twice f := b.smooth_ratio k
  have bound : ∀ y, |f y| ≤ B := step.implicit_density hs hf
  have corr : a.Twice (v + (L*s) • f) := by
    simpa only [one_mul] using! hv.linear smooth 1 (L*s)
  have upper (y : X) :
      s * k.laplacian (v + (L*s) • f) y ≤ (L*s) * Fintype.card ι := by
    have tr : s * k.laplacian f y = (Fintype.card ι : ℝ) - Wedge.trace (u.frame k y).w := by
      rw [← k.frame_T_self y, k.frame_T_re]
      exact step.implicit_laplacian_along k y
    have lin : k.laplacian (v + (L*s) • f) y =
        k.laplacian v y + (L*s) * k.laplacian f y := by
      simpa only [one_mul] using! k.laplacian_linear hv smooth 1 (L*s) y
    rw [lin]
    exact corrected_lap hs (lap y) tr
  exact P.remove_correction bound (mul_nonneg hl hs.le) x
    (heat (v + (L*s) • f) corr _ upper x)

/-- Pass to a continuous capped barrier via smooth approximations with
the same trace bound. Derivatives of the limit are not required. -/
theorem HeatUpper.drift_of_approx (heat : HeatUpper P k s)
    (step : k.Represents u (fun x => -s * b.ratio k x)) (hs : 0 < s)
    (hf : ∀ x, |b.ratio u x| ≤ B) (v : C(X, ℝ)) {L : ℝ} (hl : 0 ≤ L)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ w : C(X, ℝ), a.Twice w ∧
      (∀ y, |v y - w y| ≤ ε) ∧
      ∀ y, k.laplacian w y ≤ L * Wedge.trace (u.frame k y).w)
    (x : X) : P.op v x ≤ v x + (L * s) * ((Fintype.card ι : ℝ) + 2 * B) := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨w, hw, close, lap⟩ := approx _ (half_pos he)
  have cmp := P.add_error (f := v) (h := w) (c := ε/2)
    (fun y => by linarith only [(abs_le.mp (close y)).2]) x
  linarith only [cmp, heat.drift step hs hf w hw hl lap x, (abs_le.mp (close x)).1]

end PCF.LCMA
