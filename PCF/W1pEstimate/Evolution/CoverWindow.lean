module

public import Kahler.CoverComparison
public import Kahler.CoverCurvature
public import Kahler.CoverSmoothing
public import PCF.W1pEstimate.Evolution.CoverPressure
public import PCF.W1pEstimate.Evolution.CoverReference
public import PCF.W1pEstimate.Evolution.CoverMoment

/-! # Pressure windows on the original coordinate cover

Geometry and oscillation bounds are fixed at a given density budget,
before choosing orders or a modulus. The two probes have different
gauges. The moving chart uses P − P(o), while the reference chart uses
P − P(o) − F(o). Hence only the latter needs the extra density budget.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.CoverPath
open Kahler MeasureTheory Set Static
open scoped ComplexOrder

variable {n : ℕ} {κ M : Type*} [MetricSpace M] {a : ComplexCover (Fin n) κ M}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {b : a.Potential} (w : a.Partition) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

/-- The fixed costs of all slices. The order, modulus, smoothing scale,
time window and choice of a base point do not enter these estimates. -/
structure Prepared (b : a.Potential) (g : Pressure.Geometry n) : Prop where
  volume : (b.volume ν).real univ ≤ g.V
  lower : ∀ (u : a.Potential) x, (b.frame u x).curvatureLower g.b.R
  ricci : ∀ (f : CoverPath b) t, f.Ricci t g.b.ric
  comparison : ∃ L : ℝ, g.C₁ = CompactPatch.comparisonCost (Fintype.card (Fin n)) 1 L ∧
    g.C₂ = g.C₁^2 ∧ ∀ i, ∀ y ∈ w.piece i, (((L^2 : ℝ) : ℂ) • b.metric i y - 1).PosSemidef
  oscillation : ∀ (f : CoverPath b) t, f.At t g.R₀ → (∀ x, |f.F t x| ≤ g.b.B) →
    ∀ x y, |f.φ t x - f.φ t y| ≤ g.b.A ∧ |f.P t x - f.P t y| + g.b.B ≤ g.P₀

/-- The choice of all geometric constants uses just the fixed class,
the scalar in the Poisson equation and the density budget. -/
theorem prepare [Nonempty M] (hp : UniformMovingPoincare (b.energyFamily w ν))
    (hs : UniformMovingSobolev n (b.energyFamily w ν)) {B : ℝ} (hb : 0 ≤ B) (m : ℝ) :
    ∃ g : Pressure.Geometry n, g.b.B = B ∧ g.R₀ = m ∧ Prepared w ν b g := by
  obtain ⟨R, hr, lower⟩ := b.uniform_curvature
  obtain ⟨C, hc, ric⟩ := b.uniform_ricci
  obtain ⟨L, _, hl⟩ := w.lower_bound b
  obtain ⟨A, D, ha, hd, osc⟩ := uniform_cover_oscillation w ν hp hs hb hc m
  let W : Static.Potential.GradientWeight := ⟨A, B, C, R, ha, hb, hc, hr⟩
  let E := CompactPatch.comparisonCost (Fintype.card (Fin n)) 1 L
  let g : Pressure.Geometry n := ⟨W, D+B, m, (b.volume ν).real univ, E, E^2, hs.1,
    add_nonneg hd hb, measureReal_nonneg, CompactPatch.comparisonCost_nonneg _ _ _, sq_nonneg _⟩
  refine ⟨g, rfl, rfl, le_rfl, lower, fun f t => ric (f.u t), ⟨L, rfl, rfl, hl⟩, ?_⟩
  intro f t v hf x y
  have h : f.Ricci t C := ric (f.u t)
  have e := osc (f.u t) hf _ _ (f.represents t) (fun i => (v.pressure i).of_le (by norm_num))
    v.poisson_background h.diagonal x y
  exact ⟨e.1, add_le_add_left e.2 B⟩

namespace Prepared
variable {w ν} {g : Pressure.Geometry n} (p : Prepared w ν b g)
  {I : Set ℝ} {f : CoverPath b} {t s L : ℝ} {ω : ℝ → ℝ}
  {o : g.Order} (σ : SmoothingScale ω o.parameters.allowance) (x₀ : M)

include p

omit [CompactSpace M] in
theorem centered_bounds (v : f.At t g.R₀) (hf : ∀ x, |f.F t x| ≤ g.b.B) :
    (∀ x, |(f.center x₀).φ t x| ≤ g.b.A) ∧
    (∀ x, |(f.center x₀).P t x + (v.center x₀).offset| ≤ g.P₀) := by
  have h (x : M) := p.oscillation f t v hf x x₀
  refine ⟨fun x => (h x).1, fun x => ?_⟩
  change |f.P t x - f.P t x₀ + -f.F t x₀| ≤ _
  exact (abs_add_le _ _).trans ((add_le_add le_rfl
    ((abs_neg _).le.trans (hf x₀))).trans (h x).2)

theorem charts (op : IsOpen I) (d : f.Joint I) (sub : Ico s (s+L) ⊆ I)
    (flow : ∀ t ∈ Ioo s (s+L), Nonempty (f.At t g.R₀))
    (hf : ∀ t ∈ Ioo s (s+L), ∀ x, |f.F t x| ≤ g.b.B) :
    o.Charts σ ((f.center x₀).pressureSlice ν) (f.center x₀).P
      ((f.center x₀).forward (o.lam σ)) ((f.center x₀).gradient g.b)
      a.val w.seminorm κ κ (Fin n → ℂ) ν (b.volume ν) s L := by
  let c := f.center x₀
  have dc := d.center x₀ op
  obtain ⟨R, cost, hess, low⟩ := p.comparison
  refine ⟨c.forwardWindow ν op dc o σ sub, ?_, ?_⟩
  · intro t ht
    obtain ⟨v⟩ := flow t ht
    obtain ⟨ha, hP⟩ := p.centered_bounds x₀ v (hf t ht)
    refine ⟨(v.center x₀).reference ν op dc (sub (Ioo_subset_Ico_self ht)) w o σ
      a.val a.smooth ha hP (p.lower (c.u t)) (p.ricci c t)
      ((mass w ν c t).le.trans p.volume) ?_⟩
    intro z h₁ _ x
    rw [cost]
    exact w.reference_bound b (c.u t) low z h₁ x
  · intro t ht
    obtain ⟨v⟩ := flow t ht
    refine (v.center x₀).moving ν op dc (sub (Ioo_subset_Ico_self ht)) w o σ
      (p.ricci c t) a.smooth ?_
    rw [hess, cost]
    exact fun z h₁ h₂ => w.moving_bounds b (c.u t) low z h₁ h₂

end Prepared
end PCF.ContinuationEstimates.CoverPath
