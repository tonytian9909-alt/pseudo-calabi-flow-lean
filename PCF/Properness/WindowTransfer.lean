module

public import PCF.C0Estimate.DensityMoments
public import PCF.Properness.FormProperness
import Kahler.RechartVolume
import Kahler.IncrementCocycle

/-! # Tian–Zheng Proposition 6.7 in the original coordinates

The group isomorphism transports each fixed inverse pullback. The
normalized scalar functions and their density moments are unchanged.
In particular the sequence of automorphisms is chosen before the order.
-/
@[expose] public section
namespace PCF.Flow.DensityMoments
open Kahler MeasureTheory Set NormalizedChart
open Kahler.ComplexCover (Form)

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} {U : ℝ → X → ℝ}

/-- One sequence acts on the whole forward path. Only the moment
bound is restricted to the closed windows [j, j+2]. -/
def WindowBounds (b : a.Potential) (U : ℝ → X → ℝ) : Prop :=
  ∃ σ : ℕ → a.Aut₀, σ 0 = 1 ∧ ∃ V : ℕ → ℝ → X → ℝ,
    (∀ j t, 0 ≤ t → V j t ∈ (Form.metric b).energySlice ∧
      (Form.metric b).pullsPerturbation (V j t) (U t) ((σ j)⁻¹).val.val.toContinuousMap) ∧
    ∀ p : ℝ, 1 < p → ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, ∀ t ∈ Icc (j : ℝ) (j + 2 : ℝ),
      densityMoment b p (V j t) ≤ B

section Rechart
variable {J : Type*} [Fintype J] (r : a.Rechart J)
  {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]

/-- This equality needs neither energy normalization nor a flow. -/
theorem densityMoment_rechart {u : a.Potential} {f : X → ℝ}
    (rep : b.Represents u f) (p : ℝ) :
    densityMoment (r.pull b) p f = densityMoment b p f := by
  rw [densityMoment, densityMoment, (r.pull b).represents_self.meanAt_eq volume,
    b.represents_self.meanAt_eq volume, (r.represents rep).relativeDensity_eq_ratio,
    rep.relativeDensity_eq_ratio, r.ratio, r.probability]

omit [Nonempty X] in
/-- Descent retains the specified group element, even if other elements
give the same metric. -/
theorem pullsPerturbation_of_rechart (g : r.atlas.Aut₀)
    {h k : State (r.pull b) ν}
    (pull : ((family (r.pull b) ν).u h).MetricPull ((family (r.pull b) ν).u k)
      (fun x => g⁻¹ • x)) :
    (Form.metric b).pullsPerturbation k.val h.val
      ((r.aut₀Equiv.symm g)⁻¹).val.val.toContinuousMap := by
  have p := (family b ν).represents ((rechartState ν r b).symm h)
  have q := (family b ν).represents ((rechartState ν r b).symm k)
  apply (p.metricPull_iff_pair q (a.aut₀_complex (r.aut₀Equiv.symm g)⁻¹)).mp
  apply (r.metricPull_iff (a.aut₀_hol (r.aut₀Equiv.symm g)⁻¹)).mp
  simp only [← map_inv, r.aut₀Equiv_symm_smul]
  exact pull.congr_zero
    ((r.represents p).zero_of_same ((family (r.pull b) ν).represents h))
    ((r.represents q).zero_of_same ((family (r.pull b) ν).represents k))

theorem WindowBounds.of_rechart {φ : ℝ → State (r.pull b) ν}
    (read : ∀ t ≥ 0, (φ t).val = U t) (σ : ℕ → r.atlas.Aut₀) (first : σ 0 = 1)
    (ψ : ℕ → ℝ → State (r.pull b) ν)
    (pull : ∀ j t, 0 ≤ t →
      ((family (r.pull b) ν).u (φ t)).MetricPull ((family (r.pull b) ν).u (ψ j t))
        (fun x => (σ j)⁻¹ • x))
    (bounds : ∀ p : ℝ, 1 < p → ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, ∀ t ∈ Icc (j : ℝ) (j + 2 : ℝ),
      densityMoment (r.pull b) p (ψ j t).val ≤ B) : WindowBounds b U := by
  refine ⟨fun j => r.aut₀Equiv.symm (σ j), by simp only [first, map_one],
    fun j t => (ψ j t).val, ?_, ?_⟩
  · intro j t ht
    rw [energySlice_eq b ν, ← read t ht]
    exact ⟨((rechartState ν r b).symm (ψ j t)).property,
      pullsPerturbation_of_rechart r (σ j) (pull j t ht)⟩
  · intro p hp
    obtain ⟨B,pos,cap⟩ := bounds p hp
    refine ⟨B,pos,fun j t ht => ?_⟩
    have rep := (family b ν).represents ((rechartState ν r b).symm (ψ j t))
    exact (densityMoment_rechart r rep p).symm.trans_le (cap j t ht)

end Rechart

theorem WindowBounds.of_balls {φ : ℝ → State b.onBalls volume}
    (read : ∀ t ≥ 0, (φ t).val = U t) (σ : ℕ → a.ballRefinement.Aut₀) (first : σ 0 = 1)
    (ψ : ℕ → ℝ → State b.onBalls volume)
    (pull : ∀ j t, ((family b.onBalls volume).u (φ t)).MetricPull
      ((family b.onBalls volume).u (ψ j t)) (fun x => (σ j)⁻¹ • x))
    (bounds : ∀ p : ℝ, 1 < p → ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, ∀ t ∈ Icc (j : ℝ) (j + 2 : ℝ),
      densityMoment b.onBalls p (ψ j t).val ≤ B) : WindowBounds b U :=
  WindowBounds.of_rechart a.ballRechart read σ first ψ (fun j t _ => pull j t) bounds

end PCF.Flow.DensityMoments
