module

public import Kahler.FrameContinuity
public import PCF.W1pEstimate.Static.PressureCutoff

/-! # Continuity of all pressure observables in fixed charts

Only R = 1 + tr_φ ω₀ needs the background matrix in the fixed chart.
The determinant ratio alone would not determine this trace. Every
other field uses the ordinary or mixed contractions of the test data,
the squared norm of the mixed Hessian, and scalar algebra.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure
open Kahler ComplexHessian MatrixCalculus RealFlux PotentialChart ScalarHessian
open MeasureTheory Filter Matrix
open scoped Matrix.Norms.Operator ComplexConjugate Topology

variable {ι M E V κ : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace M] [TopologicalSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {μ : Measure M} {ν : Measure V} {s : M → NormalPair ι E} [Fintype κ]
  {a : Atlas κ μ ν s} {q : M → E → M}
  {f u p z : M → ℝ} {F U P Z : M → E → ℂ}

namespace Chart

variable {χ : M → ℝ} (c : Chart μ ν s χ)

theorem continuousAt_density (y : V) (hy : y ∈ c.U) : ContinuousAt c.density y :=
  (contDiffAt_det (c.smooth_g y hy)).continuousAt.re

theorem inverse_change (y : V) (hy : y ∈ c.U) :
    let A := (c.change y hy).A
    (c.g y) = A * 1 * Aᴴ := by
  have h : c.g y = (c.change y hy).A * (s (c.param y)).g₀ (s (c.param y)).x *
      (c.change y hy).Aᴴ := (c.change y hy).metric
  exact h.trans (congrArg (fun G => (c.change y hy).A * G * (c.change y hy).Aᴴ)
    (s (c.param y)).base)

/-- The fixed chart need not be normal, or even diagonal. -/
theorem continuousOn_reference {G : V → Matrix ι ι ℂ} (hG : ContinuousOn G c.U)
    (ht : ∀ y, ∀ hy : y ∈ c.U, let r := s (c.param y)
      let A := (c.change y hy).A
      G y = A * r.g r.x * Aᴴ) :
    ContinuousOn ((fun x => Wedge.trace (s x).a) ∘ c.param) c.U := by
  intro y hy
  have hn := c.isOpen.mem_nhds hy
  have hi := (contDiff_inv (c.smooth_g y hy) (c.unit y hy)).continuousAt
  refine ((continuousAt_trace_re (hi.mul (hG.continuousAt hn))).congr ?_).continuousWithinAt
  filter_upwards [hn] with z hz
  have h := relative_trace_change (c.change z hz).unit (c.inverse_change z hz) (ht z hz)
  change ((c.g z)⁻¹ * G z).trace.re = Wedge.trace (s (c.param z)).a
  rw [h, NormalPair.g, (s (c.param z)).diag]
  simp [weights, Wedge.trace]

theorem continuousOn_mixedEnergy (hf : ContDiffOn ℝ 2 (f ∘ c.param) c.U)
    (tr : c.Transforms f u F U) (hF : ∀ x, ContDiffAt ℝ 2 (F x) (s x).x) :
    ContinuousOn ((fun x => (s x).mixedEnergy (F x)) ∘ c.param) c.U := by
  intro y hy
  have hn := c.isOpen.mem_nhds hy
  have hi := (contDiff_inv (c.smooth_g y hy) (c.unit y hy)).continuousAt
  have hh := contDiff_gram c.X c.Y ((smooth_complexify hf).contDiffAt hn) (m := 0) (by norm_num)
  have ct := ((hi.mul hh.continuousAt).mul hi).mul (contDiffAt_adjoint hh).continuousAt
  refine ((continuousAt_trace_re ct).congr ?_).continuousWithinAt
  filter_upwards [hn] with z hz
  let r := s (c.param z)
  let H := gram c.X c.Y (c.pull f) z
  have h := relative_square_change (c.change z hz).unit (c.inverse_change z hz)
    (tr z hz).hessian
  change ((c.g z)⁻¹ * H * (c.g z)⁻¹ * Hᴴ).trace.re = r.mixedEnergy (F (c.param z))
  unfold H
  rw [h, r.mixedEnergy_eq (hF _)]
  simp only [inv_one, one_mul, mul_one, trace_adjoint_re, gram, Matrix.of_apply, r]

end Chart

namespace Atlas

/-- Background metric in the fixed charts. Its derivatives are not
needed for continuity of the reference trace. -/
def Background (a : Atlas κ μ ν s) : Prop :=
  ∀ i, let c := a.chart i
    ∃ G : V → Matrix ι ι ℂ, ContinuousOn G c.U ∧
      ∀ y, ∀ hy : y ∈ c.U, let r := s (c.param y)
        let A := (c.change y hy).A
        G y = A * r.g r.x * Aᴴ

theorem Background.of_potentials (b : κ → V → ℝ)
    (hb : ∀ i, ContDiffOn ℝ 2 (b i) (a.chart i).U)
    (ht : ∀ i, let c := a.chart i
      ∀ y, ∀ hy : y ∈ c.U, let r := s (c.param y)
        let A := (c.change y hy).A
        gram c.X c.Y (complexify (b i)) y = A * r.g r.x * Aᴴ) :
    a.Background := by
  intro i c
  refine ⟨gram c.X c.Y (complexify (b i)), ?_, ht i⟩
  intro y hy
  exact (contDiff_gram c.X c.Y ((smooth_complexify (hb i)).contDiffAt (c.isOpen.mem_nhds hy))
    (m := 0) (by norm_num)).continuousAt.continuousWithinAt

namespace Cutoffs

/-- Simultaneously transport the weighted Hessian trace and the
pairing. This works for both coefficient densities in the tests. -/
theorem continuous_contractions (h : a.Cutoffs q)
    {C : κ → V → Matrix ι ι ℂ} {b e : M → ℝ}
    (hc : ∀ i, ContDiffOn ℝ 1 (C i) (a.chart i).U)
    (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ (a.chart i).param) (a.chart i).U)
    (hu : ∀ i, ContDiffOn ℝ 1 (u ∘ (a.chart i).param) (a.chart i).U)
    (he : ∀ i, let c := a.chart i
      ∀ y ∈ c.U, Contractions c.X c.Y (C i) (c.pull f) (c.pull u) y (c.density y)
        (b (c.param y)) (e (c.param y))) :
    Continuous b ∧ Continuous e := by
  have H (i : κ) := continuousOn_contractions (a.chart i).X (a.chart i).Y
    (b := b ∘ (a.chart i).param) (e := e ∘ (a.chart i).param)
    (a.chart i).isOpen (a.chart i).continuousAt_density (a.chart i).positive
    (hc i) (smooth_complexify (hf i)) (hu i) (he i)
  exact ⟨h.continuous fun i => (H i).1, h.continuous fun i => (H i).2⟩

theorem continuous_ordinary (h : a.Cutoffs q)
    (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ (a.chart i).param) (a.chart i).U)
    (hu : ∀ i, ContDiffOn ℝ 1 (u ∘ (a.chart i).param) (a.chart i).U)
    (tr : ∀ i, (a.chart i).Transforms f u F U)
    (df : ∀ x, DifferentiableAt ℝ (F x) (s x).x)
    (rf : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (F x y) = F x y) :
    Continuous (fun x => (s x).normalLap (F x)) ∧
      Continuous (fun x => (s x).normalPairing (U x) (F x)) :=
  h.continuous_contractions (fun i => (a.chart i).densityOn.smooth) hf hu
    fun i y hy => (a.chart i).contractions (tr i) y hy (df _) (rf _)

/-- Reality of F supplies the transformation for its holomorphic
covector from that of its antiholomorphic covector. -/
theorem continuous_normSq (h : a.Cutoffs q)
    (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ (a.chart i).param) (a.chart i).U)
    (tr : ∀ i, (a.chart i).Transforms f u F U)
    (df : ∀ x, DifferentiableAt ℝ (F x) (s x).x)
    (rf : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (F x y) = F x y) :
    Continuous (fun x => ((s x).normSq (F x) (s x).x).re) := by
  have tf (i : κ) : (a.chart i).Transforms f f F F := by
    intro y hy x
    let c := a.chart i
    have hd := ((smooth_complexify (hf i)).contDiffAt (c.isOpen.mem_nhds hy)).differentiableAt
      (by norm_num)
    exact ⟨(tr i y hy).hessian, c.pressure_grad (tr i) y hy hd (df _) (rf _), (tr i y hy).df⟩
  exact (h.continuous_ordinary hf (fun i => (hf i).of_le (by norm_num)) tf df rf).2.congr
    fun x => (s x).normalPairing_self _

theorem continuous_mixed (h : a.Cutoffs q)
    (hp : ∀ i, ContDiffOn ℝ 2 (p ∘ (a.chart i).param) (a.chart i).U)
    (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ (a.chart i).param) (a.chart i).U)
    (hz : ∀ i, ContDiffOn ℝ 1 (z ∘ (a.chart i).param) (a.chart i).U)
    (tp : ∀ i, (a.chart i).Transforms p z P Z)
    (tf : ∀ i, (a.chart i).Transforms f u F U)
    (dp : ∀ x, DifferentiableAt ℝ (P x) (s x).x)
    (rp : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (P x y) = P x y)
    (df : ∀ x, DifferentiableAt ℝ (F x) (s x).x)
    (rf : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (F x y) = F x y) :
    Continuous (fun x => mixedTrace (s x) (P x) (F x)) ∧
      Continuous (fun x => mixedAlong (s x) (P x) (Z x) (F x)) := by
  refine h.continuous_contractions (fun i => (a.chart i).smooth_mixedDensity (hp i))
    hf hz ?_
  intro i c y hy
  have hd := ((smooth_complexify (hp i)).contDiffAt (c.isOpen.mem_nhds hy)).differentiableAt
    (by norm_num)
  exact c.gradient_contractions (tp i) (tf i) y hy hd (dp _) (rp _) (df _) (rf _)

/-- The Hessian in the mixed slot is only evaluated. Continuity of
its entries suffices, even when neither scalar has three derivatives. -/
theorem continuous_mixedHessian (h : a.Cutoffs q)
    (hp : ∀ i, ContDiffOn ℝ 2 (p ∘ (a.chart i).param) (a.chart i).U)
    (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ (a.chart i).param) (a.chart i).U)
    (tp : ∀ i, (a.chart i).Transforms p u P U)
    (tf : ∀ i, (a.chart i).Transforms f u F U)
    (dp : ∀ x, DifferentiableAt ℝ (P x) (s x).x)
    (rp : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (P x y) = P x y)
    (df : ∀ x, DifferentiableAt ℝ (F x) (s x).x)
    (rf : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (F x y) = F x y) :
    Continuous (fun x => mixedHessian (s x) (P x) (F x)) := by
  refine h.continuous fun i => ?_
  let c := a.chart i
  have dh (y : V) (hy : y ∈ c.U) :=
    (smooth_complexify (hp i)).contDiffAt (c.isOpen.mem_nhds hy)
  let B := mixedCofactor c.g (gram c.X c.Y (c.pull p))
  refine continuousOn_of_density (b := pair c.X c.Y B (c.pull f) (p ∘ c.param))
    c.isOpen c.continuousAt_density c.positive ?_ (fun y hy =>
      c.hessian_pair (tp i) (tf i) y hy ((dh y hy).differentiableAt (by norm_num))
        (dp _) (rp _) (df _) (rf _))
  intro y hy
  have hc : ContDiffAt ℝ 0 B y := contDiffAt_mixedCofactor ((c.smooth_g y hy).of_le (by norm_num))
    (contDiff_gram _ _ (dh y hy) (by norm_num)) (c.unit y hy)
  have hF := (smooth_complexify (hf i)).contDiffAt (c.isOpen.mem_nhds hy)
  have hB : ContDiffAt ℝ 0 (fun w => ∑ j, ∑ k, dz (c.X k) (c.Y k) (c.pull p) w *
      coeff c.X c.Y B (c.pull f) j k w) y := by
    apply ContDiffAt.sum
    intro j _
    apply ContDiffAt.sum
    exact fun k _ => (contDiff_dz _ _ (dh y hy) (by norm_num)).mul
      ((contDiffAt_entries.mp hc j k).mul (contDiff_dbar _ _ hF (by norm_num)))
  exact hB.continuousAt.re

end Cutoffs

/-- Every regularity field follows from the test changes and local
calculus. No continuity is assumed for the assignment x ↦ s x. -/
theorem Tests.regular {K : ℝ} (h : a.Tests P Z K) (cut : a.Cutoffs q) (base : a.Background)
    (hp : ∀ x, ContDiffAt ℝ 3 (P x) (s x).x)
    (rp : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (P x y) = P x y)
    (hz : ∀ x, DifferentiableAt ℝ (Z x) (s x).x)
    (rz : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (Z x y) = Z x y) :
    (fields s P Z K).Regular := by
  let t := fields s P Z K
  have dp (x : M) := (hp x).differentiableAt (by norm_num)
  have df (x : M) := (s x).smooth_reverseLogDensity.differentiableAt (by norm_num)
  have rf (x : M) := (s x).real_reverseLogDensity
  have du (x : M) := (s x).diff_weightedNorm K (hp x) (hz x)
  have ru (x : M) := (s x).real_weightedNorm K (P x) (rz x)
  have hp₂ (i : κ) : ContDiffOn ℝ 2 (globalP s P ∘ (a.chart i).param) (a.chart i).U :=
    (h.hp i).of_le (by norm_num)
  have hu₁ (i : κ) : ContDiffOn ℝ 1 (t.U ∘ (a.chart i).param) (a.chart i).U :=
    (h.hu i).of_le (by norm_num)
  have hd (i : κ) : ContDiffOn ℝ 1 (t.D ∘ (a.chart i).param) (a.chart i).U :=
    (a.chart i).smooth_normalLap (h.pd i) (h.hp i) dp rp
  have pu (i : κ) := (h.pz i).combine (h.uu i)
  have cu : Continuous t.U := cut.continuous fun i => (h.hu i).continuousOn
  have cz : Continuous t.Z := cut.continuous fun i => (h.hz i).continuousOn
  have cw : Continuous t.W := weight_continuous cz
  have cq : Continuous t.Q := cut.continuous_normSq hp₂ h.pz dp rp
  have cf : Continuous t.F₂ := cut.continuous_normSq h.hf h.fu df rf
  have cr : Continuous t.R := by
    refine continuous_const.add (cut.continuous ?_)
    intro i
    obtain ⟨G, hG, ht⟩ := base i
    exact (a.chart i).continuousOn_reference hG ht
  have ch : Continuous t.H := cut.continuous fun i =>
    (a.chart i).continuousOn_mixedEnergy (hp₂ i) (h.pz i) (fun x => (hp x).of_le (by norm_num))
  obtain ⟨cl, cg⟩ := cut.continuous_ordinary h.hu hu₁ h.uu du ru
  obtain ⟨cd, cup⟩ := cut.continuous_ordinary hp₂ hu₁ pu dp rp
  obtain ⟨cΔ, cuf⟩ := cut.continuous_ordinary h.hf hu₁ h.fu df rf
  have czp := (cut.continuous_ordinary hp₂ h.hz h.pz dp rp).2
  have cpd : Continuous t.pD := (cut.continuous_ordinary hp₂ hd h.pd dp rp).2.congr
    fun _ => Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
  obtain ⟨ct, c₁⟩ := cut.continuous_mixed hp₂ h.hf hu₁ pu h.fu dp rp df rf
  have c₂ := (cut.continuous_mixed hp₂ h.hf h.hz h.pz h.fu dp rp df rf).2
  have c₃ := cut.continuous_mixedHessian hp₂ h.hf pu h.fu dp rp df rf
  have cj : Continuous t.J := (((continuous_const.mul cpd).sub (cq.mul cΔ)).add ct).congr
    fun x => (remainderAt_eq (s x) (P x)).symm
  exact ⟨cu, cw, cq, cr, cz, cf, cg.congr (fun x => (s x).normalPairing_self _),
    cl.div cw (fun _ => (Real.exp_pos _).ne'), ch, cj, cd, cΔ, cup, czp, cuf, cpd, ct, c₁,
    (continuous_const.mul cz).mul c₂, c₃⟩

end Atlas
end PCF.ContinuationEstimates.Static.Pressure
