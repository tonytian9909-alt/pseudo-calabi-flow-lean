module

public import Kahler.PotentialRegular
public import PCF.W1pEstimate.Static.PressureFieldCharts

/-! # Cutoff compatibility from the same point charts for all four fluxes

At each point q parametrizes the moving normal frame. The change of
coordinates for ∂χ is shared by every test. A local section of the fixed
chart over the support of its cutoff gives continuity of the scalar
contractions without differentiating the choice of normal coordinates.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure.Atlas
open Kahler ComplexHessian MatrixCalculus RealFlux PotentialChart ScalarHessian
open MeasureTheory Filter Matrix
open scoped Matrix.Norms.Operator ComplexConjugate Topology

variable {ι M E V κ : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace M] [TopologicalSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {μ : Measure M} {ν : Measure V} {s : M → NormalPair ι E} [Fintype κ]
  {a : Atlas κ μ ν s} {q : M → E → M}

/-- The support is subordinate to the fixed chart, which has a local
inverse there. The point chart q only needs to be defined continuously
at its center. No flux occurs in these hypotheses. -/
structure Cutoffs (a : Atlas κ μ ν s) (q : M → E → M) : Prop where
  center : ∀ x, q x (s x).x = x
  cont : ∀ x, ContinuousAt (q x) (s x).x
  diff : ∀ i x, DifferentiableAt ℝ (a.χ i ∘ q x) (s x).x
  support : ∀ i, tsupport (a.χ i) ⊆ (a.chart i).region
  sections : ∀ i, Cutoff.Sections (a.χ i) (a.chart i).param (a.chart i).U
  change : ∀ i y, ∀ hy : y ∈ (a.chart i).U, let c := a.chart i
    let x := c.param y
    grad c.X c.Y (c.pull (a.χ i)) y = (c.change y hy).A *ᵥ
      grad (s x).X (s x).Y (complexify (a.χ i ∘ q x)) (s x).x

namespace Cutoffs

variable {f u P : M → ℝ} {F U P₀ : M → E → ℂ}

/-- The same sections let one check global continuity of any scalar
by working in the fixed charts. -/
theorem continuous (h : a.Cutoffs q)
    (hc : ∀ i, ContinuousOn (f ∘ (a.chart i).param) (a.chart i).U) :
    Continuous f :=
  Cutoff.continuous_of_sections (param := fun i => (a.chart i).param)
    (U := fun i => (a.chart i).U) a.one h.sections (fun i => (a.chart i).isOpen) hc

/-- Replace the observable of a test by the cutoff using just the
change of its holomorphic covector. -/
theorem transforms (h : a.Cutoffs q) (i : κ) (t : (a.chart i).Transforms f u F U) :
    (a.chart i).Transforms f (a.χ i) F (fun x => complexify (a.χ i ∘ q x)) :=
  fun y hy => ⟨(t y hy).hessian, h.change i y hy, (t y hy).df⟩

/-- Transport the scalar contraction computed in the point chart.
This argument is independent of the row divergence of the density. -/
theorem compatible (h : a.Cutoffs q) {C : κ → V → Matrix ι ι ℂ}
    (B : M → ι → ι → E → ℂ) (e : κ → M → ℝ)
    (hc : ∀ i, ContDiffOn ℝ 1 (C i) (a.chart i).U)
    (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ (a.chart i).param) (a.chart i).U)
    (he : ∀ i x, let r := s x
      (∑ j, ∑ l, dz (r.X l) (r.Y l) (complexify (a.χ i ∘ q x)) r.x *
        B x j l r.x).re = e i x)
    (hp : ∀ i y, y ∈ (a.chart i).U → let c := a.chart i
      pair c.X c.Y (C i) (c.pull f) (a.χ i ∘ c.param) y = c.density y * e i (c.param y)) :
    a.Compatible C f 1 := by
  have curve (x : M) : ∃ γ : ℝ → M, γ 0 = x ∧ ContinuousAt γ 0 ∧
      ∀ i, HasDerivAt (a.χ i ∘ γ) (e i x) 0 := by
    obtain ⟨γ, hg, cg, hd⟩ := cutoff_curve (s x).X (s x).Y (B x) (χ := a.χ)
      (e := fun i => e i x) (h.cont x) (fun i => h.diff i x) (fun i => he i x)
    exact ⟨γ, hg.trans (h.center x), cg, hd⟩
  have zero (i : κ) (x : M) (hx : x ∉ tsupport (a.χ i)) : e i x = 0 := by
    obtain ⟨γ, hg, cg, hd⟩ := curve x
    exact Cutoff.derivative_zero (hg.symm ▸ hx) cg (hd i)
  refine ⟨e, ?_, fun i x hx => zero i x (mt (@h.support i x) hx), ?_, ?_⟩
  · intro i
    refine (h.sections i).continuous ?_ (zero i)
    intro y hy
    let c := a.chart i
    have hn := c.isOpen.mem_nhds hy
    have ct := continuousAt_pair c.X c.Y ((hc i).contDiffAt hn)
      ((smooth_complexify (hf i)).contDiffAt hn) (c.cutoff.contDiffAt hn)
    have cr : ContinuousAt c.density y := (contDiffAt_det (c.smooth_g y hy)).continuousAt.re
    refine (ct.div cr (c.positive y hy).ne').congr ?_
    filter_upwards [hn] with z hz
    exact (congrArg (· / c.density z) (hp i z hz)).trans
      (mul_div_cancel_left₀ _ (c.positive z hz).ne')
  · intro i y hy c
    rw [Pi.one_apply, one_mul]
    exact hp i y hy
  · intro x
    obtain ⟨γ, hg, _, hd⟩ := curve x
    exact ⟨γ, hg, hd⟩

/-- The ordinary metric works directly on the two covectors of a
transformed test. In particular no separate regularity assumption on
a choice of normal representation of f is needed. -/
theorem ordinary (h : a.Cutoffs q)
    (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ (a.chart i).param) (a.chart i).U)
    (tf : ∀ i, (a.chart i).Transforms f u F U) :
    a.Compatible (fun i => cofactor (a.chart i).g) f 1 := by
  let e := fun i x => pair (s x).X (s x).Y (cofactor (s x).g₀) (F x) (a.χ i ∘ q x) (s x).x
  refine h.compatible (fun x => coeff (s x).X (s x).Y (cofactor (s x).g₀) (F x)) e
    (fun i => (a.chart i).densityOn.smooth) hf (fun _ _ => rfl) ?_
  intro i y hy c
  let x := c.param y
  let r := s x
  let lap := (cofactor r.g₀ r.x * gram r.X r.Y (F x) r.x).trace.re
  have test : Contractions r.X r.Y (cofactor r.g₀) (F x) (complexify (a.χ i ∘ q x))
      r.x 1 lap (e i x) := by
    constructor <;> rw [one_mul]
    rfl
  have ht := h.transforms i (tf i) y hy
  have hc := test.cofactor_change (g' := c.g) (c.change y hy) ht (c.density_eq y hy)
  exact hc.real_pair EventuallyEq.rfl

/-- The same cutoff differential also suffices for the flux with
the rank-one gradient insertion. -/
theorem mixed (h : a.Cutoffs q)
    (hp : ∀ i, ContDiffOn ℝ 2 (P ∘ (a.chart i).param) (a.chart i).U)
    (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ (a.chart i).param) (a.chart i).U)
    {z : M → ℝ} {Z : M → E → ℂ}
    (tp : ∀ i, (a.chart i).Transforms P z P₀ Z)
    (tf : ∀ i, (a.chart i).Transforms f u F U)
    (dp : ∀ x, DifferentiableAt ℝ (P₀ x) (s x).x)
    (rp : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (P₀ x y) = P₀ x y)
    (df : ∀ x, DifferentiableAt ℝ (F x) (s x).x)
    (rf : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (F x y) = F x y) :
    a.Compatible (fun i => (a.chart i).mixedDensity P) f 1 := by
  let B := fun x => coeff (s x).X (s x).Y
    (gradientCofactor (s x).X (s x).Y (s x).g₀ (P₀ x)) (F x)
  let e := fun i x => mixedAlong (s x) (P₀ x) (complexify (a.χ i ∘ q x)) (F x)
  refine h.compatible B e (fun i => (a.chart i).smooth_mixedDensity (hp i)) hf ?_ ?_
  · exact fun i x => (s x).base_coeff_gradientCofactor (dp x) (rp x) _ (df x) (rf x)
  · intro i y hy c
    have dP := ((smooth_complexify (hp i)).contDiffAt (c.isOpen.mem_nhds hy)).differentiableAt
      (by norm_num)
    have hc := c.gradient_contractions (h.transforms i (tp i)) (tf i) y hy dP
      (dp _) (rp _) (df _) (rf _)
    exact hc.real_pair EventuallyEq.rfl

/-- The atlas assumptions for all four fluxes now use only one set
of point chart and cutoff data, plus the scalar test changes. -/
theorem tests {P Z : M → E → ℂ} {K : ℝ} (h : a.Cutoffs q)
    (hp : ∀ i, ContDiffOn ℝ 3 (globalP s P ∘ (a.chart i).param) (a.chart i).U)
    (hz : ∀ i, ContDiffOn ℝ 1 ((fields s P Z K).Z ∘ (a.chart i).param) (a.chart i).U)
    (hu : ∀ i, ContDiffOn ℝ 2 ((fields s P Z K).U ∘ (a.chart i).param) (a.chart i).U)
    (hf : ∀ i, ContDiffOn ℝ 2 (globalF s ∘ (a.chart i).param) (a.chart i).U)
    (uu : ∀ i, (a.chart i).Transforms (fields s P Z K).U (fields s P Z K).U
      (localU s P Z K) (localU s P Z K))
    (pz : ∀ i, (a.chart i).Transforms (globalP s P) (fields s P Z K).Z P Z)
    (pd : ∀ i, (a.chart i).Transforms (globalP s P) (fields s P Z K).D P
      (fun x => (s x).complexLap (P x)))
    (fu : ∀ i, (a.chart i).Transforms (globalF s) (fields s P Z K).U
      (fun x => (s x).reverseLogDensity) (localU s P Z K))
    (dp : ∀ x, DifferentiableAt ℝ (P x) (s x).x)
    (rp : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (P x y) = P x y) :
    a.Tests P Z K := by
  have hp₂ (i : κ) : ContDiffOn ℝ 2 (globalP s P ∘ (a.chart i).param) (a.chart i).U :=
    (hp i).of_le (by norm_num)
  refine ⟨hp, hz, hu, hf, uu, pz, pd, fu, h.ordinary hu uu, h.ordinary hp₂ pz,
    h.mixed hp₂ hf pz fu dp rp ?_ ?_, h.ordinary hf fu⟩
  · exact fun x => ((s x).smooth_log_g₀.sub (s x).smooth_log_g).differentiableAt (by norm_num)
  · intro x
    filter_upwards [(s x).real_F] with y hy
    rw [(s x).reverseLogDensity_eq, map_neg, hy]

end Cutoffs
end PCF.ContinuationEstimates.Static.Pressure.Atlas
