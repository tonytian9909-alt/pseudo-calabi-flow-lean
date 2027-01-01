module

public import Kahler.CoverResolvent
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # Smooth level tests for a local subsolution

The derivative of the scalar test rises from zero to one on the first
half of the gap between the levels. A test supported in the open set
can then be extended by zero and used in Green's formula without a
weak derivative of the positive part.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set Filter MeasureTheory ScalarHessian
open scoped Topology RealInnerProductSpace

/-- A nondecreasing C² approximation to the positive part above k,
with slope at most one and an explicit lower bound above l. -/
theorem level_profile {k l : ℝ} (hl : k < l) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ (∀ s, deriv f s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s ≤ k, f s = 0) ∧ (∀ s, 0 ≤ f s) ∧ ∀ s ≥ l, (l-k)/2 ≤ f s := by
  let d := (l-k)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hl)
  let σ (s : ℝ) := Real.smoothTransition ((s-k)/d)
  have reg : ContDiff ℝ 1 σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const d)
  have c := reg.continuous
  let f (s : ℝ) := ∫ t in k..s, σ t
  have slope (s : ℝ) : HasDerivAt f (σ s) s :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable k s)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have df : deriv f = σ := funext fun s => (slope s).deriv
  have zero (s : ℝ) (hs : s ≤ k) : f s = 0 := by
    have e : EqOn σ (fun _ => (0 : ℝ)) (uIcc k s) := by
      rw [uIcc_of_ge hs]
      exact fun _ ht => Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) hd.le)
    exact (intervalIntegral.integral_congr e).trans intervalIntegral.integral_zero
  have nn (s : ℝ) : 0 ≤ f s := by
    rcases le_total s k with hs|hs
    · exact (zero s hs).ge
    exact intervalIntegral.integral_nonneg hs (fun _ _ => Real.smoothTransition.nonneg _)
  refine ⟨f, ?_, ?_, zero, nn, ?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, df]
    exact ⟨fun s => (slope s).differentiableAt, by simp, reg⟩
  · rw [df]
    exact fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  intro s hs
  have h : k + d ≤ s := by unfold d; linarith
  have e : EqOn σ (fun _ => (1 : ℝ)) (uIcc (k + d) s) := by
    rw [uIcc_of_le h]
    exact fun _ ht => Real.smoothTransition.one_of_one_le
      ((one_le_div hd).mpr (le_sub_iff_add_le'.mpr ht.1))
  unfold f
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable k (k+d))
    (c.intervalIntegrable _ s), intervalIntegral.integral_congr e, intervalIntegral.integral_const,
    smul_eq_mul, mul_one]
  exact le_add_of_nonneg_of_le (nn (k+d)) (by unfold d; linarith)

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (u : a.Potential) {w z : X → ℝ}

private theorem contraction_at (hw : a.Twice w) {x : X} {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d (w x)) (hd : d ∈ Icc (0 : ℝ) 1)
    (e : z =ᶠ[𝓝 x] f ∘ w) :
    u.gradEnergy z x ≤ (u.frame u x).movingPairing (u.pull u z x) (u.pull u w x) := by
  let s := u.frame u x
  have t : Tendsto (u.param u x) (𝓝 0) (𝓝 x) := by
    simpa only [u.param_center] using (u.param_cont u x).tendsto
  have eg : u.pull u z x =ᶠ[𝓝 0] u.pull u (f ∘ w) x :=
    (e.comp_tendsto t).mono fun _ eq => congrArg Complex.ofReal eq
  have dw := u.param_diff u (f := w) (fun i => (hw i).of_le (by norm_num)) x
  have deriv : HasDerivAt f d ((w ∘ u.param u x) 0) := by
    rw [Function.comp_apply, u.param_center]
    exact hf
  have g : grad s.X s.Y (u.pull u z x) s.x = d • grad s.X s.Y (u.pull u w x) s.x :=
    (grad_congr s.X s.Y eg).trans (grad_comp_real _ _ dw deriv)
  change s.movingPairing _ _ ≤ s.movingPairing _ _
  unfold NormalPair.movingPairing
  rw [g]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (s.w_nonneg i)
  simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq]
  exact mul_le_of_le_one_left (mul_nonneg hd.1 (sq_nonneg _)) hd.2

variable [CompactSpace X] [Fintype κ] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  (p : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include p

/-- A local scalar contraction z of w has Dirichlet energy bounded
by the mixed pairing. Different scalar functions can be used on
different neighborhoods. -/
theorem local_contraction (hw : a.Twice w)
    (h : ∀ x, ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ deriv f (w x) ∈ Icc (0 : ℝ) 1 ∧
      z =ᶠ[𝓝 x] f ∘ w) :
    a.Twice z ∧ (∫ x, (u.length z x)^2 ∂u.probability ν) ≤
      -(∫ x, z x * u.laplacian w x ∂u.probability ν) := by
  have hz : a.Twice z := by
    intro i y hy
    obtain ⟨f,hf,_,e⟩ := h (a.e i y)
    have d := (hw i).contDiffAt ((a.e i).open_source.mem_nhds hy)
    exact ((hf.contDiffAt.comp y d).congr_of_eventuallyEq
      (e.comp_tendsto ((a.e i).continuousAt hy).tendsto)).contDiffWithinAt
  refine ⟨hz, ?_⟩
  let pair (x : X) := (u.frame u x).movingPairing (u.pull u z x) (u.pull u w x)
  have cont : Continuous pair := by
    have test := (u.scalar_self p ν hw).realTest (u.scalar_self p ν hz)
      (fun x => (u.smooth_pull u (by norm_num) hw x).differentiableAt (by norm_num))
      (fun _ => Eventually.of_forall fun _ => Complex.conj_ofReal _)
    exact (test.continuousMoving (u.represents_self.cutoffs p ν)).2
  have green : -(∫ x, z x * u.laplacian w x ∂u.probability ν) =
      ∫ x, pair x ∂u.probability ν := by
    have eq := u.green_laplacian p ν hw hz (fun y => y) (fun _ => 1)
      (fun _ => hasDerivAt_id' _) continuous_const
    simp only [one_mul] at eq
    rw [probability, integral_smul_measure, integral_smul_measure, eq, smul_neg, neg_neg]
  rw [green]
  simp_rw [u.length_energy]
  refine integral_mono ((u.continuous_gradEnergy hz).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ?_
  intro x
  obtain ⟨f,hf,hd,e⟩ := h x
  exact u.contraction_at hw ((hf.differentiable (by norm_num) _).hasDerivAt) hd e

/-- Localized level test for the Stampacchia iteration in (4.6)–(4.7). -/
theorem level_test {B : Set X} {w : X → ℝ} {k l : ℝ} (hb : IsOpen B) (hw : a.Twice w)
    (hs : closure (B ∩ {x | 0 < w x}) ⊆ B) (hk : 0 ≤ k) (hl : k < l) :
    ∃ z : X → ℝ, a.Twice z ∧ (∀ x, 0 ≤ z x) ∧
      Function.support z ⊆ B ∩ {x | k < w x} ∧
      (∀ x ∈ B, l < w x → (l-k)/2 ≤ z x) ∧
      (∫ x, (u.length z x)^2 ∂u.probability ν) ≤
        -(∫ x, z x * u.laplacian w x ∂u.probability ν) := by
  obtain ⟨f,hf,hd,zero,nn,high⟩ := level_profile hl
  let z := B.indicator (f ∘ w)
  have supp : Function.support z ⊆ B ∩ {x | k < w x} := by
    intro x hx
    have hB : x ∈ B := by
      by_contra nx
      exact hx (indicator_of_notMem nx _)
    refine ⟨hB, ?_⟩
    change k < w x
    exact lt_of_not_ge fun he => hx ((indicator_of_mem hB (f ∘ w)).trans (zero _ he))
  have closed : tsupport z ⊆ B :=
    (closure_mono (show Function.support z ⊆ B ∩ {x | 0 < w x} from
      fun _ h => ⟨(supp h).1,hk.trans_lt (supp h).2⟩)).trans hs
  have test : ∀ x, ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ deriv g (w x) ∈ Icc (0 : ℝ) 1 ∧
      z =ᶠ[𝓝 x] g ∘ w := by
    intro x
    by_cases hx : x ∈ B
    · refine ⟨f,hf,hd _,?_⟩
      filter_upwards [hb.mem_nhds hx] with y hy
      exact indicator_of_mem hy _
    exact ⟨fun _ => 0, contDiff_const, by simp, notMem_tsupport_iff_eventuallyEq.mp
      (fun h => hx (closed h))⟩
  obtain ⟨hz,energy⟩ := u.local_contraction p ν hw test
  refine ⟨z,hz,indicator_nonneg (fun _ _ => nn _),supp,?_,energy⟩
  intro x hx he
  exact (high _ he.le).trans_eq (indicator_of_mem hx (f ∘ w)).symm

end Kahler.ComplexCover.Potential
