module

public import LCMA.BarrierExtension
public import Kahler.LogBarrier
public import Kahler.SmoothBarrierCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Smooth auxiliary cutoffs on a large fraction of a ball

Tian–Zheng, Lemma 5.13, Step 1. Both tests use one barrier. The radius
and the level threshold are uniform over all slices and centers. A unit
collar puts the closed support inside the specified open ball.
-/
@[expose] public section
namespace LCMA
open Kahler ComplexCover Set MeasureTheory

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [MeasurableSpace X] {a : ComplexCover ι κ X}

/-- Equation (5.26). The sign is encoded as an upper bound on -χᵏ.
No derivative of the continuous distance is taken. -/
structure ProjectionCutoff (g : a.Potential) (μ : Measure X) (d : X → ℝ)
    (r M A L : ℝ) (χ : X → ℝ) : Prop where
  smooth : a.SmoothScalar χ
  range : ∀ y, χ y ∈ Icc (0:ℝ) A
  support : tsupport χ ⊆ {y | d y < A}
  power : ∀ (y : X) (k : ℕ), g.HessianUpperAt (fun z => -(χ z ^ k))
    ((k:ℝ) * χ y ^ (k-1) * (L/r)) y
  high : 7/8 * μ.real {y | d y < M} ≤ μ.real ({y | d y < M} ∩ {y | A/2 ≤ χ y})

variable [CompactSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {b : a.Potential} {p : H → b.SameClass} {d : Family H X} {B : ℝ}
  {δ : H → ℝ → X → X → ℝ}

/-- Choose the Hessian constant before the inner radius. The bound on
the trace used to normalize W includes both exp B and the dimension. -/
theorem FixedBarriers.cutoffs (fixed : FixedBarriers d p B δ) (cmp : DistanceComparison d B δ)
    (localEst : InteriorEstimates d p μ B δ) (density : ∀ h, b.ratio (p h).val = d.F h) :
    ∃ L : ℝ, 0 < L ∧ ∀ I : ℝ, 1 ≤ I → ∃ M A c : ℝ, I < M ∧ 0 < A ∧ 0 < c ∧
      ∀ R : ℝ, 8*M < R → A < R → ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧
        ∀ h, (∀ x, |d.F h x| ≤ B) → (p h).val.Smooth →
        ∀ r, 0 < r → r ≤ T → ∀ x,
          (p h).val.DensityToPoint μ (fun y => Real.exp (d.F h y))
            {y | δ h r x y < 8*M} {y | δ h r x y < M} {y | δ h r x y < I} r c ∧
          ∃ χ, ProjectionCutoff (p h).val μ (δ h r x) r M A L χ := by
  obtain ⟨L,hL,barriers⟩ := fixed.extend cmp
  let K := max L (Real.exp B * L * Fintype.card ι)
  have hk : 0 < K := hL.trans_le (le_max_left _ _)
  refine ⟨L,hL,?_⟩
  intro I hi
  have size : I < I + 4*K + 1 := by linarith only [hk]
  obtain ⟨M,S,β,C,hm,hs,hβ,hc,logTest⟩ := localEst.logTests _ (hi.trans size.le)
  let t := max 1 (8 * (Real.log 8 + C / β + C))
  have ht : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
  let E := K * (Real.exp t - 1)
  have hE : 0 ≤ E := mul_nonneg hk.le (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht.le))
  let A := 2 * (E+2)
  have ha : 0 < A - 1 := by unfold A; linarith only [hE]
  have ap : 0 < A := by linarith only [ha]
  refine ⟨M,A,Real.exp (-(2*C+C/β))/8,size.trans hm,ap,by positivity,?_⟩
  intro R hR gap
  obtain ⟨U,hu,ui,make⟩ := barriers R (ap.trans gap)
  refine ⟨min U S,lt_min hu hs,(min_le_left _ _).trans ui,?_⟩
  intro h hf smooth r hr rt x
  have ri := rt.trans ((min_le_left _ _).trans ui)
  obtain ⟨v,tv,center,good⟩ := make h hf smooth r hr (rt.trans (min_le_left _ _)) x
  have pos : M < 8*M := by linarith only [hm,size,hi]
  have rho (y : X) : Real.exp (b.ratio (p h).val y) ∈ Icc (0:ℝ) (Real.exp B) := by
    rw [density]
    exact ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr (abs_le.mp (hf y)).2⟩
  have test := logTest h hf r hr (rt.trans (min_le_right _ _)) x
  constructor
  · rw [← density]
    have gain := test.density hβ hc (fun _ hy => lt_trans hy pos)
      (fun _ hy => lt_trans hy (hm.trans pos))
    exact fun v tv hp op mass y hy => gain v tv hp op mass y (lt_trans hy size)
  have sub := test.large_sublevel
    hβ hc (fun _ hy => lt_trans hy pos) tv hr hL.le hk (fun y _ => rho y) (le_max_right _ _)
    (fun y hy => ⟨(good y (lt_trans hy hR)).2.1,(good y (lt_trans hy hR)).2.2.2⟩)
    (x := x) ((cmp.metric h hf).diag r hr ri x |>.trans_lt (by linarith only [hi,size]))
    (center.trans (le_max_left _ _)) ht (le_max_right _ _)
  obtain ⟨χ,sm,range,supp,low,pow⟩ := Potential.barrier_cutoff (cmp.continuous h hf r hr ri x)
    ha ((sub_lt_self A zero_lt_one).trans gap) (div_pos hL hr).le tv
    (fun y hy => (good y hy).1) (fun y hy => (good y hy).2)
  refine ⟨χ,sm,fun y => ⟨(range y).1,(range y).2.trans (sub_le_self _ zero_le_one)⟩,
    fun y hy => lt_of_le_of_lt (show δ h r x y ≤ A-1 from supp hy) (sub_lt_self A zero_lt_one),
    pow,sub.trans ?_⟩
  refine measureReal_mono ?_
  intro y hy
  refine ⟨hy.1,le_trans ?_ (low y (lt_trans hy.1 (pos.trans hR)))⟩
  have level : v y ≤ E := hy.2
  unfold A
  linarith only [level]

end LCMA
