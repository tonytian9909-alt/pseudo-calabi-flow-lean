module

public import PCF.Properness.Windows
public import PCF.Dissipation.Dissipation
import Mathlib.Tactic.Linarith

/-! # The two waiting times in (6.31), dissipation and a cscK cluster point -/

@[expose] public section
namespace PCF.Flow
open Set Filter
open scoped Topology

variable {H X : Type*} {m : Model H X}

/-- gradF is the Lᵖⁿ norm, size k the Cᵏ norm of the potential, ellipticity
the two-sided metric comparison constant. gradR is the squared L² norm. -/
structure Observables (H X : Type*) where
  gradF : H → ℝ
  size : ℕ → H → ℝ
  ellipticity : H → ℝ
  diss : H → ℝ
  scalar : H → X → ℝ
  calabi : H → ℝ
  gradR : H → ℝ

def UniformGeometry (q : Observables H X) (U : Set H) : Prop :=
  (∀ k, ∃ C : ℝ, ∀ h ∈ U, q.size k h ≤ C) ∧
  (∃ C : ℝ, ∀ h ∈ U, q.ellipticity h ≤ C)

def IsCscK (m : Model H X) (q : Observables H X) (h : H) : Prop :=
  ∀ x, q.scalar h x = m.Rbar

variable {q : Observables H X}

/-- Only the consequences of smooth subsequential convergence used below. -/
structure Compactness (m : Model H X) (q : Observables H X) : Prop where
  boundedGrad : ∀ U, UniformGeometry q U → ∃ B, ∀ h ∈ U, q.gradR h ≤ B
  extract : ∀ U, UniformGeometry q U → ∀ u : ℕ → H, (∀ j, u j ∈ U) →
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ l : H,
      Tendsto (fun j => q.calabi (u (κ j))) atTop (𝓝 (q.calabi l)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ∀ x, |m.F (u (κ j)) x - m.F l x| < ε
  zero : ∀ h, q.calabi h = 0 → IsCscK m q h

/-- (6.5) and (6.32). calabi is the integral of the squared curvature defect. -/
structure EnergyLaw (m : Model H X) (q : Observables H X) : Prop where
  continuous : ∀ φ, m.Solution φ (Ici 0) → ContinuousOn (m.mabuchi ∘ φ) (Ici 0)
  derivative : ∀ φ, m.Solution φ (Ici 0) → ∀ t : ℝ, 0 < t →
    HasDerivAt (m.mabuchi ∘ φ) (-q.diss (φ t)) t
  nonneg : ∀ h, 0 ≤ q.diss h
  test : ∀ h, q.calabi h ^ 2 ≤ q.gradR h * q.diss h

/-- Uniform log density convergence implies the CT volume-ratio criterion. -/
theorem volume_close {u : ℕ → H} {l : H}
    (hlog : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x, |m.F (u j) x - m.F l x| < ε)
    {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x, |Real.exp (m.F (u j) x - m.F l x) - 1| < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_exp.continuousAt (x := 0)) ε hp
  filter_upwards [hlog δ hδ] with j hj x
  simpa only [Real.dist_eq, Real.exp_zero] using
    h (x := m.F (u j) x - m.F l x) (by simpa [Real.dist_eq] using hj x)

/-- (6.32) forces the smooth cluster point to have constant scalar curvature. -/
theorem Compactness.cluster (c : Compactness m q) (law : EnergyLaw m q)
    {U : Set H} (reg : UniformGeometry q U) (u : ℕ → H) (hu : ∀ j, u j ∈ U)
    (hd : Tendsto (fun j => q.diss (u j)) atTop (𝓝 0)) :
    ∃ l : H, IsCscK m q l ∧ ∀ ε : ℝ, 0 < ε →
      ∃ j, ∀ x, |Real.exp (m.F (u j) x - m.F l x) - 1| < ε := by
  obtain ⟨B, hB⟩ := c.boundedGrad U reg
  obtain ⟨κ, hκ, l, hc, hF⟩ := c.extract U reg u hu
  have hsq : Tendsto (fun j => q.calabi (u j) ^ 2) atTop (𝓝 0) := by
    have ht : Tendsto (fun j => B * q.diss (u j)) atTop (𝓝 0) := by
      simpa using hd.const_mul B
    exact squeeze_zero (fun _ => sq_nonneg _) (fun j =>
      (law.test (u j)).trans (mul_le_mul_of_nonneg_right (hB _ (hu j)) (law.nonneg _))) ht
  have hz : q.calabi l ^ 2 = 0 :=
    tendsto_nhds_unique (hc.pow 2) (hsq.comp hκ.tendsto_atTop)
  refine ⟨l, c.zero l (sq_eq_zero_iff.mp hz), fun ε hp => ?_⟩
  obtain ⟨j, hj⟩ := (volume_close (m := m) (u := fun i => u (κ i)) (l := l) hF hp).exists
  exact ⟨κ j, hj⟩

variable [PseudoMetricSpace X]

/-- CT Theorem 4.3 then Lemma 4.6, with uniform estimates for families
and the corresponding changes of normalization. -/
structure Smoothing (m : Model H X) (q : Observables H X) : Prop where
  gradient : ∀ ψ : ℕ → ℝ → H, (∀ j, m.Solution (ψ j) (Ici 0)) →
    m.FBound (Model.late ψ 1) → CommonModulus m.P (Model.late ψ 1) →
    ∃ B, ∀ h ∈ Model.late ψ (5/4), q.gradF h ≤ B
  bootstrap : ∀ ψ : ℕ → ℝ → H, (∀ j, m.Solution (ψ j) (Ici 0)) →
    m.FBound (Model.late ψ (5/4)) → (∃ B, ∀ h ∈ Model.late ψ (5/4), q.gradF h ≤ B) →
    UniformGeometry q (Model.late ψ (3/2))

theorem Smoothing.late (ct : Smoothing m q) (hr : LCMA.TraceEstimate m.toFamily)
    {ψ : ℕ → ℝ → H} (sol : ∀ j, m.Solution (ψ j) (Ici 0))
    (hb : m.FBound (Model.late ψ 1)) : UniformGeometry q (Model.late ψ (3/2)) := by
  obtain ⟨B, hp, hF⟩ := hb
  have hm := m.toPressure.modulus hr hp hF
  apply ct.bootstrap ψ sol _ (ct.gradient ψ sol ⟨B, hp, hF⟩ hm)
  refine ⟨B, hp, ?_⟩
  rintro _ ⟨j, t, hlo, hhi, rfl⟩
  exact hF _ ⟨j, t, by linarith, hhi, rfl⟩

end PCF.Flow
