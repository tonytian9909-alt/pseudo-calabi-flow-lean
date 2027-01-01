module

public import PCF.W1pEstimate.Static.PressureCharts
public import PCF.W1pEstimate.Static.PressureSigned
import Mathlib.Tactic.Ring

/-! # The pressure flux W ΔP ∇P

The normal member of the pair, g₀, is the moving metric. In a fixed
chart the real flux is multiplied by the signed scalar exp(K Z²) ΔP.
The derivative of ΔP contributes the term in the Bochner remainder.
The derivatives of the exponential and of ∇P give the other two
terms of (4.135) and (4.190). No division by ΔP or |∂P| is used.
-/

@[expose] public section
noncomputable section

open Kahler ComplexHessian MatrixCalculus RealFlux PotentialChart
open scoped Matrix.Norms.Operator ComplexConjugate Topology

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Kahler.RealFlux

variable (X Y : ι → E) (C : E → Matrix ι ι ℂ) (f : E → ℂ)

/-- Product rule for the scalar paired with any fixed flux. -/
theorem pair_mul {a b : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    pair X Y C f (a * b) x = a x * pair X Y C f b x + b x * pair X Y C f a x := by
  unfold pair
  rw [← along X Y (ha.mul hb), ← along X Y ha, ← along X Y hb,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_mul ha hb, ← mul_assoc, ← mul_assoc, ← add_mul]
  rfl

/-- The Laplacian recovered from a density contraction is C¹ if the
potential and the pressure are C³. The denominator is the volume
density, positive on the open chart. -/
theorem smooth_lap {Ω : Set E} {d ρ : E → ℝ} (ho : IsOpen Ω)
    (hc : ContDiffOn ℝ 1 C Ω) (hf : ContDiffOn ℝ 3 f Ω) (hr : ContDiffOn ℝ 1 ρ Ω)
    (hp : ∀ x ∈ Ω, 0 < ρ x)
    (ht : ∀ x ∈ Ω, (C x * gram X Y f x).trace.re = ρ x * d x) :
    ContDiffOn ℝ 1 d Ω := by
  classical
  have h : ContDiffOn ℝ 1 (fun x => (C x * gram X Y f x).trace.re / ρ x) Ω := by
    refine ho.contDiffOn_iff.mpr fun x hx => ?_
    have h₀ := ho.mem_nhds hx
    have h₁ := contDiff_gram X Y (hf.contDiffAt h₀) (m := 1) (by norm_num)
    have h₂ := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.contDiff.contDiffAt.comp x
      ((hc.contDiffAt h₀).mul h₁)
    exact (Complex.reCLM.contDiff.contDiffAt.comp x h₂).div (hr.contDiffAt h₀) (hp x hx).ne'
  exact h.congr fun x hx => by rw [ht x hx, mul_div_cancel_left₀ _ (hp x hx).ne']

end Kahler.RealFlux

namespace PCF.ContinuationEstimates.Static.Pressure
open MeasureTheory Measure

namespace Signed

variable (X Y : ι → E) (K : ℝ) {C : E → Matrix ι ι ℂ} {P : E → ℂ}
  {D Z U : E → ℝ} {x : E} {ρ lap pD zP uP : ℝ}

/-- The product rule is applied in a fixed chart, before any
specialization to a moving normal frame. C already contains ρ. -/
theorem pressure_divergence (hc : ContDiffAt ℝ 1 C x) (hp : ContDiffAt ℝ 2 P x)
    (hz : ∀ j, (∑ i, dz (X i) (Y i) (fun y => C y j i) x) = 0)
    (hd : DifferentiableAt ℝ D x) (hs : DifferentiableAt ℝ Z x)
    (hD : Contractions X Y C P (complexify D) x ρ lap pD)
    (hZ : Contractions X Y C P (complexify Z) x ρ lap zP) :
    (∑ k, fderiv ℝ ((fun y => Real.exp (K * Z y ^ 2) * D y) *
        components (coeff X Y C P) k) x (dirs X Y k)) =
      ρ * (Real.exp (K * Z x ^ 2) * (pD + (2*K*Z x*zP*D x + lap*D x))) := by
  have hw : DifferentiableAt ℝ (fun y => Real.exp (K * Z y ^ 2)) x := by
    simp only [sq]
    exact ((differentiableAt_const K).fun_mul (hs.fun_mul hs)).exp
  refine (divergence_weighted_at X Y hc hp hz (hw.mul hd)).trans ?_
  rw [hD.hessian,
    pair_mul X Y C P hw hd, pair_exp_sq X Y C P K hs,
    hD.real_pair (v := D) Filter.EventuallyEq.rfl, hZ.real_pair (v := Z) Filter.EventuallyEq.rfl]
  simp only [Pi.mul_apply]
  ring

/-- Contraction of the same flux against the derivative of the
observable. Multiplication by the signed multiplier D is exact. -/
theorem pressure_along (Z D : E → ℝ) (hu : DifferentiableAt ℝ U x)
    (hU : Contractions X Y C P (complexify U) x ρ lap uP) :
    (∑ k, fderiv ℝ U x (dirs X Y k) *
      ((fun y => Real.exp (K * Z y ^ 2) * D y) * components (coeff X Y C P) k) x) =
      ρ * (Real.exp (K * Z x ^ 2) * D x * uP) := by
  rw [along_weighted X Y hu, hU.real_pair (v := U) Filter.EventuallyEq.rfl]
  ring

end Signed

variable {M V κ : Type*} [MeasurableSpace M] [TopologicalSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  [DecidableEq ι] {μ : Measure M} {ν : Measure V} {s : M → NormalPair ι E}
  {P U Z : M → ℝ} {P₀ U₀ Z₀ : M → E → ℂ}

namespace Chart

variable {χ : M → ℝ} (c : Chart μ ν s χ)

/-- C³ pressure in the fixed coordinates gives a C¹ pullback of ΔP.
Only the transformed Hessian is used here. -/
theorem smooth_normalLap (h : c.Transforms P U P₀ U₀)
    (hp : ContDiffOn ℝ 3 (P ∘ c.param) c.U)
    (hf : ∀ x, DifferentiableAt ℝ (P₀ x) (s x).x)
    (hr : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (P₀ x y) = P₀ x y) :
    ContDiffOn ℝ 1 ((fun x => (s x).normalLap (P₀ x)) ∘ c.param) c.U := by
  refine smooth_lap c.X c.Y (cofactor c.g) (c.pull P) c.isOpen c.densityOn.smooth
    (smooth_complexify hp) ?_ c.positive ?_
  · refine c.isOpen.contDiffOn_iff.mpr fun y hy => ?_
    exact Complex.reCLM.contDiff.contDiffAt.comp y (contDiffAt_det (c.smooth_g y hy))
  · exact fun y hy => (c.contractions h y hy (hf _) (hr _)).hessian

end Chart

variable [Fintype κ] {a : Atlas κ μ ν s}

/-- Reparametrize the same cutoff curves at speed w(x). Thus a
continuous signed multiplier needs no new overlap hypotheses. -/
theorem Atlas.Compatible.mul {C : κ → V → Matrix ι ι ℂ} {b w : M → ℝ}
    (h : a.Compatible C P b) (hw : Continuous w) : a.Compatible C P (w * b) := by
  obtain ⟨e, ce, he, hc, curves⟩ := h
  refine ⟨fun i x => w x * e i x, fun i => hw.mul (ce i), ?_, ?_, ?_⟩
  · intro i x hx
    simp only [he i x hx, mul_zero]
  · intro i y hy
    simp only [Pi.mul_apply, mul_assoc, hc i y hy]
    exact mul_left_comm _ _ _
  · intro x
    obtain ⟨γ, hg, hd⟩ := curves x
    refine ⟨γ ∘ (fun t => w x * t), by simp [hg], fun i => ?_⟩
    have h₀ : HasDerivAt (fun t => w x * t) (w x) (0 : ℝ) := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (w x)
    have h₁ : HasDerivAt (a.χ i ∘ γ) (e i x) (w x * 0) := by simpa using hd i
    exact h₁.scomp 0 h₀

/-- The flux exp(K Z²) D ∇P with an arbitrary signed multiplier.
In (4.135) D = ΔP. In (4.159) use ∇F while keeping D = ΔP. -/
theorem Signed.weightedFlux_of_atlas {D : M → ℝ} {D₀ : M → E → ℂ} [BorelSpace M] [CompactSpace M] [IsFiniteMeasure μ]
    [BorelSpace V] [FiniteDimensional ℝ V] [IsAddHaarMeasure ν]
    (a : Atlas κ μ ν s) (K : ℝ)
    (hf : ∀ x, DifferentiableAt ℝ (P₀ x) (s x).x)
    (hr : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (P₀ x y) = P₀ x y)
    (hp₂ : ∀ i, ContDiffOn ℝ 2 (P ∘ (a.chart i).param) (a.chart i).U)
    (hu : ∀ i, ContDiffOn ℝ 1 (U ∘ (a.chart i).param) (a.chart i).U)
    (hz : ∀ i, ContDiffOn ℝ 1 (Z ∘ (a.chart i).param) (a.chart i).U)
    (hd : ∀ i, ContDiffOn ℝ 1 (D ∘ (a.chart i).param) (a.chart i).U)
    (tu : ∀ i, (a.chart i).Transforms P U P₀ U₀)
    (tz : ∀ i, (a.chart i).Transforms P Z P₀ Z₀)
    (td : ∀ i, (a.chart i).Transforms P D P₀ D₀)
    (cut : a.Compatible (fun i => cofactor (a.chart i).g) P 1)
    (cu : Continuous U) (cz : Continuous Z)
    (cd : Continuous D) (cl : Continuous (fun x => (s x).normalLap (P₀ x)))
    (czp : Continuous (fun x => (s x).normalPairing (Z₀ x) (P₀ x)))
    (cpd : Continuous (fun x => (s x).normalPairing (P₀ x) (D₀ x)))
    (cup : Continuous (fun x => (s x).normalPairing (U₀ x) (P₀ x))) :
    Green μ U (fun x => Real.exp (K*Z x^2) * ((s x).normalPairing (P₀ x) (D₀ x) +
        (2*K*Z x*(s x).normalPairing (Z₀ x) (P₀ x)*D x + (s x).normalLap (P₀ x)*D x)))
      (fun x => Real.exp (K*Z x^2)*D x*(s x).normalPairing (U₀ x) (P₀ x)) := by
  let W := fun x => Real.exp (K * Z x ^ 2)
  have cw : Continuous W := (continuous_const.mul (cz.pow 2)).rexp
  have hcut := cut.mul (cw.mul cd)
  rw [mul_one] at hcut
  refine hcut.green hu hp₂ ?_ (fun i => (a.chart i).densityOn.smooth) ?_ ?_ cu
    (cw.mul (cpd.add ((((continuous_const.mul cz).mul czp).mul cd).add (cl.mul cd))))
    ((cw.mul cd).mul cup)
  · exact fun i => ((contDiffOn_const.mul ((hz i).pow 2)).exp).mul (hd i)
  · intro i y hy
    let c := a.chart i
    have h₀ := c.isOpen.mem_nhds hy
    have hD := c.contractions (td i) y hy (hf _) (hr _)
    have hZ := c.contractions (tz i) y hy (hf _) (hr _)
    have comm (x : M) : (s x).normalPairing (D₀ x) (P₀ x) =
        (s x).normalPairing (P₀ x) (D₀ x) :=
      Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
    simp only [comm] at hD
    exact Signed.pressure_divergence c.X c.Y K (c.densityOn.smooth.contDiffAt h₀)
      ((smooth_complexify (hp₂ i)).contDiffAt h₀) (c.densityOn.zero y hy)
      (((hd i).contDiffAt h₀).differentiableAt one_ne_zero)
      (((hz i).contDiffAt h₀).differentiableAt one_ne_zero) hD hZ
  · intro i y hy
    let c := a.chart i
    have hU := c.contractions (tu i) y hy (hf _) (hr _)
    have h := ((hu i).contDiffAt (c.isOpen.mem_nhds hy)).differentiableAt one_ne_zero
    exact (along_weighted c.X c.Y h (cofactor c.g) (c.pull P) ((W * D) ∘ c.param)).symm.trans
      (Signed.pressure_along c.X c.Y K (Z ∘ c.param) (D ∘ c.param) h hU)

/-- Green's identity for W ΔP ∇P on the moving volume. The three
frame changes concern only the Hessian and the first derivatives of
the scalar inputs. The choice of normal coordinates may vary with x.
Taking U₀ to be weightedNorm gives the test in the pressure estimate. -/
theorem Signed.pressureFlux.of_atlas [BorelSpace M] [CompactSpace M] [IsFiniteMeasure μ]
    [BorelSpace V] [FiniteDimensional ℝ V] [IsAddHaarMeasure ν]
    (a : Atlas κ μ ν s) (K : ℝ)
    (hf : ∀ x, DifferentiableAt ℝ (P₀ x) (s x).x)
    (hr : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (P₀ x y) = P₀ x y)
    (hp : ∀ i, ContDiffOn ℝ 3 (P ∘ (a.chart i).param) (a.chart i).U)
    (hu : ∀ i, ContDiffOn ℝ 1 (U ∘ (a.chart i).param) (a.chart i).U)
    (hz : ∀ i, ContDiffOn ℝ 1 (Z ∘ (a.chart i).param) (a.chart i).U)
    (tu : ∀ i, (a.chart i).Transforms P U P₀ U₀)
    (tz : ∀ i, (a.chart i).Transforms P Z P₀ Z₀)
    (td : ∀ i, (a.chart i).Transforms P (fun x => (s x).normalLap (P₀ x))
      P₀ (fun x => (s x).complexLap (P₀ x)))
    (cut : a.Compatible (fun i => cofactor (a.chart i).g) P 1)
    (cu : Continuous U) (cz : Continuous Z)
    (cd : Continuous (fun x => (s x).normalLap (P₀ x)))
    (czp : Continuous (fun x => (s x).normalPairing (Z₀ x) (P₀ x)))
    (cpd : Continuous (fun x => (s x).normalPairing (P₀ x) ((s x).complexLap (P₀ x))))
    (cup : Continuous (fun x => (s x).normalPairing (U₀ x) (P₀ x))) :
    Signed.pressureFlux μ K U (fun x => Real.exp (K * Z x ^ 2))
      (fun x => (s x).normalLap (P₀ x)) Z (fun x => (s x).normalPairing (Z₀ x) (P₀ x))
      (fun x => (s x).normalPairing (P₀ x) ((s x).complexLap (P₀ x)))
      (fun x => (s x).normalPairing (U₀ x) (P₀ x)) := by
  have hd (i : κ) := (a.chart i).smooth_normalLap (tu i) (hp i) hf hr
  unfold Signed.pressureFlux
  simpa only [sq] using Signed.weightedFlux_of_atlas a K hf hr
    (fun i => (hp i).of_le (by norm_num)) hu hz hd tu tz td cut cu cz cd cd czp cpd cup

end PCF.ContinuationEstimates.Static.Pressure
