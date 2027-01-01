module

public import Kahler.NormalizedProduct
public import Kahler.WeakComparison
public import Kahler.LeviCover
public import Kahler.ClosedForm
public import Kahler.HolomorphicAtlas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-! # The α-invariant in geometric and chart units

Di Nezza–Guedj–Lu, *Finite entropy vs finite energy*, p. 7, proof of
Theorem 2.1. Use the same full top power and i∂∂̄/π convention as in
Corollary 2.2. The scaled exponent is chosen before the potential.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set Real
open scoped Manifold ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace M] [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}
  {b : a.Potential}

def UnitAlpha (b : a.Potential) : Prop :=
  letI := a.realAtlas
  CompactSpace M → ConnectedSpace M → BorelSpace M → Finite κ →
  IsManifold 𝓘(ℂ,ι → ℂ) ∞ M → 0 < Fintype.card ι → (Form.metric b).IsKahler → b.Smooth →
  (a.wedgeMeasure b.metric univ) univ = 1 →
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ v : M → ℝ, b.PositiveCurrent (fun x => v x / π) →
    IsGreatest (range v) 0 →
    (∫ x, Real.exp (ε * |v x|) ∂a.wedgeMeasure b.metric univ) ≤ C

variable [CompactSpace M]

theorem UnitAlpha.invariant [ConnectedSpace M] (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (ref : b.unitWedge.UnitAlpha) (hn : 0 < Fintype.card ι) (hb : b.Smooth) :
    AlphaInvariant (fun f => ∫ x, f x ∂b.probability ν) b.WeakPSH := by
  have same := b.unitWedge_probability ν hn
  let := a.realAtlas
  have smooth := unitWedge_smooth hb
  obtain ⟨ε,C,hε,hC,est⟩ := ref inferInstance inferInstance inferInstance inferInstance
    a.complexAtlas_smooth hn (Form.locallyKahler_metric smooth).isKahler smooth
    (by rw [same, measure_univ])
  let d := π * b.unitScale
  have hd : 0 < d := mul_pos Real.pi_pos b.unitScale_pos
  refine ⟨ε*d,C,mul_pos hε hd,hC,?_⟩
  intro u hu _ top
  let v (x : M) := d*u x
  have ht : IsGreatest (range v) 0 := by
    obtain ⟨x,hx⟩ := top.1
    refine ⟨⟨x,by simp [v,hx]⟩,?_⟩
    rintro _ ⟨y,rfl⟩
    exact mul_nonpos_of_nonneg_of_nonpos hd.le (top.2 (mem_range_self y))
  have p : b.unitWedge.WeakPSH (fun x => v x / π) := by
    have e : (fun x => v x / π) = fun x => b.unitScale * u x := by
      funext x
      dsimp only [v,d]
      rw [mul_assoc, mul_div_cancel_left₀ _ Real.pi_ne_zero]
    rw [e]
    exact hu.rescale b.unitScale_pos
  have eq (x : M) : ε * |v x| = -(ε*d)*u x := by
    rw [abs_of_nonpos (ht.2 (mem_range_self x))]
    unfold v
    ring
  simpa only [same,eq] using est v p.positiveCurrent ht

end Kahler.ComplexCover.Potential
