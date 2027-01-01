module

public import Kahler.RelativeMaximum
public import Kahler.Sobolev.RelativeSpectralBound
public import Kahler.CoverLevel
public import Kahler.LevelMass
public import Kahler.Sobolev.DistributionIteration
import Mathlib.Tactic.Linarith

/-! # Relative maximum from the Faber–Krahn inequality

The energy of a smooth level test is measured in the moving metric.
Its forcing term, the level masses and the normalization of the ball
all use the reference probability.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b u : a.Potential} {φ : X → ℝ}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {B : Set X} {r ε M θ : ℝ}

/-- The density cancels when Green's formula is written in the reference
probability. Only the values of the source where the test is positive enter. -/
theorem Represents.level_energy (hu : b.Represents u φ) (w : a.Partition)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {v : X → ℝ} {k l C : ℝ}
    (hb : IsOpen B) (hv : a.Twice v) (hs : closure (B ∩ {x | 0 < v x}) ⊆ B)
    (hr : 0 ≤ r) (hk : 0 ≤ k) (hl : k < l)
    (op : ∀ x ∈ B, 0 < v x → -C ≤ r * (Real.exp (b.ratio u x) * u.laplacian v x)) :
    ∃ z : X → ℝ, a.Twice z ∧ Function.support z ⊆ B ∩ {x | k < v x} ∧
      (∀ x ∈ B, l < v x → (l-k)/2 ≤ z x) ∧
      r * (∫ x, (u.length z x)^2 ∂u.probability ν) ≤ C * ∫ x, z x ∂b.probability ν := by
  obtain ⟨z,hz,nn,supp,low,energy⟩ := u.level_test w ν hb hv hs hk hl
  refine ⟨z,hz,supp,low,(mul_le_mul_of_nonneg_left energy hr).trans ?_⟩
  have cz := a.continuous_test hz
  have cf := (b.continuous_ratio u).rexp.mul (cz.mul (u.continuous_laplacian hv))
  rw [hu.probability_ratio w ν, integral_exp_density (b.continuous_ratio u),
    ← integral_neg, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono
    ((continuous_const.mul cf.neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_const.mul cz).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ?_
  intro x
  by_cases hx : z x = 0
  · simp [hx]
  have h := supp (Function.mem_support.mpr hx)
  linarith only [mul_le_mul_of_nonneg_left (op x h.1 (hk.trans_lt h.2)) (nn x)]

/-- Tian–Zheng (4.6)–(4.8) and the Stampacchia iteration. An open strict
superlevel set of zero mass is empty, giving the estimate at every point. -/
theorem FaberKrahn.maximum (fk : u.FaberKrahn ν (b.probability ν) B r ε M θ)
    (w : a.Partition) (hu : b.Represents u φ) (hb : IsOpen B)
    (hpos : 0 < (b.probability ν).real B) (hm : 0 ≤ M) (ht : 0 < θ) (hr : 0 ≤ r) :
    u.RelativeMaximum (b.probability ν) (fun x => Real.exp (b.ratio u x)) B r ε
      (stampacchiaConstant (2 * (M * (5/4))) θ) θ := by
  intro v hv hs op small q hq
  let μ := b.probability ν
  let A (k : ℝ) := B ∩ {x | k < v x}
  let m (k : ℝ) := μ.real (A k) / μ.real B
  have opened (k : ℝ) : IsOpen (A k) := hb.inter (isOpen_lt continuous_const (a.continuous_test hv))
  have pos (k : ℝ) (_ : 0 ≤ k) : 0 ≤ m k := div_nonneg measureReal_nonneg hpos.le
  have anti : AntitoneOn m (Ici 0) := by
    intro k _ l _ h
    exact div_le_div_of_nonneg_right (measureReal_mono
      (show A l ⊆ A k from fun _ hx => ⟨hx.1,h.trans_lt hx.2⟩)) hpos.le
  have step (k l : ℝ) (hk : 0 ≤ k) (hl : k < l) :
      (l-k)^2 * m l ≤ (2 * (M * (5/4)) * (m k)^θ)^2 * m k := by
    obtain ⟨z,hz,supp,low,energy⟩ := hu.level_energy w ν hb hv hs hr hk hl op
    have cz := a.continuous_test hz
    have mk : m k ≤ ε := (anti le_rfl hk hk).trans small
    have test := fk (A k) inter_subset_left (opened k).measurableSet mk z hz supp
    have hmk := mul_nonneg hm (Real.rpow_nonneg (pos k hk) θ)
    have estimate : (∫ x, z x ^ 2 ∂μ) ≤ M * (5/4) * (m k)^θ * ∫ x, z x ∂μ := by
      refine (test.trans (mul_le_mul_of_nonneg_left energy hmk)).trans_eq ?_
      rw [← mul_assoc, mul_right_comm M]
    rw [mul_assoc 2]
    exact level_mass hpos (opened k).measurableSet (opened l).measurableSet hl
      (mul_nonneg (mul_nonneg hm (by norm_num)) (Real.rpow_nonneg (pos k hk) θ))
      (cz.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((cz.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      supp (fun x hx => low x hx.1 hx.2) estimate
  have stop := stampacchia (mul_nonneg zero_le_two (mul_nonneg hm (by norm_num))) ht pos anti step
  let L := stampacchiaConstant (2 * (M * (5/4))) θ * (m 0)^θ
  by_contra! fail
  have positive : 0 < μ.real (A L) :=
    ENNReal.toReal_pos ((opened L).measure_pos μ ⟨q,hq,fail⟩).ne' (measure_ne_top μ _)
  exact (div_pos positive hpos).ne' stop

end Kahler.ComplexCover.Potential
