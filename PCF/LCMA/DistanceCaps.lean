module

public import PCF.LCMA.Interior
public import Kahler.LocalExtension
import Kahler.CoverCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # One barrier for the local test and heat averaging

We extend a local C² test from a slightly larger rescaled ball.
The derivatives of this extension outside the smaller ball are irrelevant. The upper Hessian bound is tested against
arbitrary metrics, including every other implicit step.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler ComplexCover Set

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {d : Family H X} {p : H → b.SameClass}
  {F : ℝ} {δ : H → ℝ → X → X → ℝ}

/-- The local part of (3.1b). The time threshold may shrink with
the radius, but the Hessian and center constants must be uniform. -/
def DistanceBounds (d : Family H X) (p : H → b.SameClass)
    (F : ℝ) (δ : H → ℝ → X → X → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∃ T : ℝ, 0 < T ∧
    ∀ h, (∀ x, |d.F h x| ≤ F) → ∀ r, 0 < r → r ≤ T → ∀ q,
      ∃ v : X → ℝ, a.TwiceOn {x | δ h r q x < R} v ∧ v q ≤ C ∧ ∀ x, δ h r q x < R →
        δ h r q x ≤ v x ∧ (p h).val.HessianUpperAt v (C/r) x

structure DistanceCap (u : a.Potential) (ds : X → ℝ) (q : X) (r A C : ℝ)
    (f : C(X, ℝ)) : Prop where
  twice : a.Twice f
  range : ∀ x, f x ∈ Icc (0 : ℝ) 1
  lower : ∀ x, min (ds x) A ≤ A * f x
  center : f q ≤ C/A
  lap : ∀ (k : a.Potential) (x : X), k.laplacian f x ≤
    (C/A/r) * Wedge.trace (u.frame k x).w

def DistanceCaps (d : Family H X) (p : H → b.SameClass)
    (F : ℝ) (δ : H → ℝ → X → X → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 1 ≤ A → ∃ T : ℝ, 0 < T ∧ T ≤ 1/2 ∧
    ∀ h, (∀ x, |d.F h x| ≤ F) → ∀ r, 0 < r → r ≤ T → ∀ q,
      ∃ f : C(X, ℝ), DistanceCap (p h).val (δ h r q) q r A C f

/-- The cubic cap spends a factor three on the center and on the
Hessian. Cutting the time threshold to 1/2 allows heat scales up to 2r. -/
theorem DistanceBounds.caps [CompactSpace X] (bound : DistanceBounds d p F δ)
    (dist : ∀ h, (∀ x, |d.F h x| ≤ F) → HeatDistance (δ h) 1)
    (continuous : ∀ h, (∀ x, |d.F h x| ≤ F) → ∀ r, 0 < r → r ≤ 1 → ∀ z, Continuous (δ h r z)) :
    DistanceCaps d p F δ := by
  obtain ⟨C,hc,build⟩ := bound
  refine ⟨3*C,by positivity,?_⟩
  intro A ha
  have hp := zero_lt_one.trans_le ha
  obtain ⟨T,ht,barr⟩ := build (2*A+1) (by linarith)
  refine ⟨min T (1/2),lt_min ht (by norm_num),min_le_right _ _,?_⟩
  intro h hf r hr rt q
  obtain ⟨v,hv,vc,vl⟩ := barr h hf r hr (rt.trans (min_le_left _ _)) q
  have hi := (rt.trans (min_le_right _ _)).trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have diag := (dist h hf).diag r hr hi q
  have cd := continuous h hf r hr hi q
  obtain ⟨g,hg,eq⟩ := a.local_extension (isOpen_lt cd (continuous_const (y := 2*A+1)))
    (isClosed_le cd (continuous_const (y := 2*A)))
    (fun _ hx => lt_of_le_of_lt hx (lt_add_one _)) hv
  have center : g q ≤ C := (eq q (diag.trans_le (by positivity))).eq_of_nhds.trans_le vc
  have localBound (x : X) (hx : δ h r q x < 2*A) :
      δ h r q x ≤ g x ∧ (p h).val.HessianUpperAt g (C/r) x := by
    obtain ⟨lower,upper⟩ := vl x (hx.trans (lt_add_one _))
    exact ⟨lower.trans_eq (eq x hx.le).eq_of_nhds.symm,upper.congr (eq x hx.le)⟩
  have pos (x : X) : 0 ≤ δ h r q x := by
    have tr := (dist h hf).triangle r hr hi q x q
    rw [diag,(dist h hf).symm r hr hi x q] at tr
    linarith only [tr]
  obtain ⟨f,reg,range,low,upper,lap⟩ := Potential.cap (continuous h hf r hr hi q)
    pos hp hg (fun x hx => (localBound x hx).1)
  refine ⟨⟨f,a.continuous_test reg⟩,reg,range,low,(le_div_iff₀' hp).mpr
    ((upper q (diag.trans_lt (by positivity))).trans
      (mul_le_mul_of_nonneg_left center (by norm_num))),?_⟩
  intro k x
  have nn : 0 ≤ Wedge.trace ((p h).val.frame k x).w :=
    Finset.sum_nonneg fun i _ => ((p h).val.frame k x).w_nonneg i
  have est := lap k x (C/r * Wedge.trace ((p h).val.frame k x).w)
    (mul_nonneg (div_pos hc hr).le nn) (fun hx => (localBound x hx).2.laplacian k)
  exact ((le_div_iff₀' hp).mpr est).trans_eq (by ring)

/-- A cap of small height at the pole and fixed generator budget.
Choose the height before the radius and the time threshold. -/
theorem DistanceCaps.centered (caps : DistanceCaps d p F δ)
    (continuous : ∀ h, (∀ x, |d.F h x| ≤ F) → ∀ r, 0 < r → r ≤ 1 → ∀ z, Continuous (δ h r z))
    (density : ∀ h, b.ratio (p h).val = d.F h) {M : ℝ} (hm : 0 < M) :
    ∃ K T : ℝ, 1 ≤ K ∧ 0 < T ∧ T ≤ 1 ∧ ∀ h, (∀ x, |d.F h x| ≤ F) →
      ∀ r, 0 < r → r ≤ T → ∀ q, ∃ f : X → ℝ,
        a.Twice f ∧ f q ≤ 1 / (4*M) ∧ closure {y | f y < 1} ⊆ {y | δ h r q y ≤ K} ∧
        ∀ y, 0 ≤ f y ∧ r * (Real.exp (b.ratio (p h).val y) * (p h).val.laplacian f y) ≤ 1/4 := by
  obtain ⟨C,hc,build⟩ := caps
  let n : ℝ := Fintype.card ι
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let K := 1 + 4*M*C + 4 * (Real.exp F * C * n)
  have hk : 1 ≤ K := by unfold K; linarith [show 0 < M*C by positivity,show 0 ≤ Real.exp F * C * n by positivity]
  have kp := zero_lt_one.trans_le hk
  obtain ⟨T,ht,ht₂,cap⟩ := build K hk
  refine ⟨K,T,hk,ht,by linarith,?_⟩
  intro h hf r hr rt q
  have hi : r ≤ 1 := by linarith
  obtain ⟨f,s⟩ := cap h hf r hr rt q
  refine ⟨f,s.twice,s.center.trans ?_,?_,?_⟩
  · rw [div_le_div_iff₀ kp (by positivity)]
    unfold K
    linarith only [show 0 ≤ Real.exp F * C * n by positivity]
  · refine closure_minimal ?_ (isClosed_le (continuous h hf r hr hi q) continuous_const)
    intro x hx
    have le := (s.lower x).trans_lt (mul_lt_of_lt_one_right kp hx)
    exact (lt_of_not_ge fun e => le.not_ge (min_eq_right e).ge).le
  intro x
  refine ⟨(s.range x).1,?_⟩
  have lap := s.lap (p h).val x
  rw [← Potential.frame_T_re, Potential.frame_T_self] at lap
  have upper : Real.exp (b.ratio (p h).val x) ≤ Real.exp F := by
    rw [density]
    exact Real.exp_le_exp.mpr (abs_le.mp (hf x)).2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lap
    (Real.exp_pos _).le) hr.le).trans ?_
  change _ * (_ * (C/K/r * n)) ≤ _
  rw [show r * (Real.exp (b.ratio (p h).val x) * (C / K / r * n)) =
      Real.exp (b.ratio (p h).val x) * C * n / K by field_simp, div_le_iff₀ kp]
  have mono := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right upper hc.le) hn
  unfold K
  linarith only [mono,show 0 < M*C by positivity]

/-- The cap can be used without its heat drift in the local maximum
principle. The inner center need not coincide with the ball center. -/
theorem DistanceCaps.interior (caps : DistanceCaps d p F δ)
    (dist : ∀ h, (∀ x, |d.F h x| ≤ F) → HeatDistance (δ h) 1)
    (continuous : ∀ h, (∀ x, |d.F h x| ≤ F) → ∀ r, 0 < r → r ≤ 1 → ∀ z, Continuous (δ h r z))
    (density : ∀ h, b.ratio (p h).val = d.F h) :
    InteriorBarriers d p F δ := by
  intro A _
  obtain ⟨K,T,hk,ht,hi,cap⟩ := caps.centered continuous density zero_lt_one
  refine ⟨A+K,T,lt_add_of_pos_right A (zero_lt_one.trans_le hk),ht,?_⟩
  intro h hf r hr rt z q hq
  obtain ⟨f,s,center,closed,op⟩ := cap h hf r hr rt q
  refine ⟨f,s,by simpa only [mul_one] using center,?_,fun x _ => op x⟩
  intro x hx
  exact ((dist h hf).triangle r hr (rt.trans hi) z q x).trans_lt
    (add_lt_add_of_lt_of_le hq (closed (closure_mono inter_subset_right hx)))

end PCF.LCMA
