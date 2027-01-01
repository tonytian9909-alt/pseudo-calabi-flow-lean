module

public import PCF.LCMA.HeatRescale
public import PCF.LCMA.RescaledBalls
public import Kahler.RiemannianHarnack
import Kahler.CoverPartition
import Kahler.HeatOperators
import Kahler.CoverJacobianBound
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! # One lower Ricci bound for the balls and heat averages

The analytic inputs concern ordinary, unscaled smooth metrics. Choose
the heat family once, independently of the comparison radius. Uniqueness
for the implicit equation identifies the Laplacian of any other choice.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler ComplexCover MeasureTheory
open scoped ContDiff

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {b k : a.Potential} {d : Family H X} {p : H → b.SameClass}
  {B C s : ℝ}

/-- Classical Riemannian heat solvability and the positive-solution
Harnack inequality. No operators or comparison of PCF scales are input. -/
structure HeatTheory [Fintype κ] [MeasurableSpace X] [BorelSpace X]
    (a : ComplexCover ι κ X) : Prop where
  solve : ∀ k : a.Potential, k.RiemannianHeat
  harnack : a.LiYauReference

def SmoothImplicit (p : H → b.SameClass) : Prop :=
  ∀ h, ∀ s : ℝ, 0 < s → ∀ k : a.Potential,
    k.Represents (p h).val (fun x => -s * b.ratio k x) → k.Smooth

variable [CompactSpace X] [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

theorem HeatTheory.rescale (ht : HeatTheory a) (conn : ConnectedSpace X)
    (hn : 0 < Fintype.card ι) (hk : k.Smooth)
    (hc : 0 ≤ C) (hs : 0 < s) (ric : k.RicciLower (C/s)) :
    ∃ Q : ℝ → Markov X, HeatEquation Q k s ∧
    ∀ R x y, k.chartDistance x y / Real.sqrt s ≤ R → ∀ f : C(X, ℝ), (∀ z, 0 ≤ f z) →
      (Q (1/2)).op f x ≤ scaledFactor (2 * Fintype.card ι) C R * (Q 1).op f y := by
  let := conn
  obtain ⟨T,one,init,heat⟩ := (((ht.solve k).existence conn hn hk.metricRegular).solvable a.cutoffs).operators
  let P (t : ℝ) : Markov X := ⟨T t,one t⟩
  refine ⟨fun τ => P (s/2 * τ), HeatEquation.rescale (P := P) hs init heat (fun _ => rfl),?_⟩
  intro R x y dist f hf
  have key := ht.harnack.realHarnack.liYau.rescale conn hn hk.metricRegular hc hs ric (heat f).toHeatEvolution
    (fun t _ => (P t).nonneg f hf) dist
  dsimp only
  rw [show s/2 * (1/2) = s/4 by ring, mul_one]
  exact key

variable (conn : ConnectedSpace X) (hn : 0 < Fintype.card ι)
  (smooth : SmoothImplicit p) (hc : 0 < C)
  (lower : ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ s, 0 < s → s ≤ 1 → ∀ k : a.Potential,
    k.Represents (p h).val (fun x => -s * b.ratio k x) → k.RicciLower (C/s))
include conn hn smooth hc lower

theorem HeatTheory.auxiliary (ht : HeatTheory a) (solve : ∀ h, ImplicitSolvableAt (p h)) :
    AuxiliaryHeat d p B (rescaled p) := by
  have supply (h : H) (hf : ∀ x, |d.F h x| ≤ B) (s : ℝ) (hs : 0 < s) (hi : s ≤ 1) :
      ∃ Q : ℝ → Markov X,
        (∀ k : a.Potential, k.Represents (p h).val (fun x => -s * b.ratio k x) →
          HeatEquation Q k s) ∧
        ∀ R x y, rescaled p h s x y ≤ R → ∀ f : C(X, ℝ), (∀ z, 0 ≤ f z) →
          (Q (1/2)).op f x ≤ scaledFactor (2 * Fintype.card ι) C R * (Q 1).op f y := by
    obtain ⟨v,hv⟩ := solve h s hs hi
    obtain ⟨Q,eq,har⟩ := ht.rescale conn hn (smooth h s hs v hv) hc.le hs
      (lower h hf s hs hi v hv)
    refine ⟨Q,fun k hk => eq.of_laplacian_eq
      (hv.implicit_unique hk hs).2.laplacian_eq_of_zero,?_⟩
    rw [rescaled_eq (p := p) (h := h) hs hv]
    exact har
  let _ : Nonempty (Markov X) := ⟨⟨PositiveLinearMap.id ℝ C(X, ℝ),rfl⟩⟩
  choose! Q eq har using supply
  refine ⟨Q,eq,fun R _ => ⟨_,scaledFactor_pos (2 * Fintype.card ι) C R,?_⟩⟩
  exact fun h hf s hs hi => har h hf s hs hi R

theorem ball_estimates_of_ricci (ext : a.RicciBalls) :
    BallEstimates d p ν B (rescaled p) := by
  intro R hR
  obtain ⟨K,hK,est⟩ := ext.rescale (ν := ν) conn hn hc hR
  refine ⟨K,hK,?_⟩
  intro h hf s hs hi z k hk
  rw [rescaled_eq (p := p) (h := h) hs hk]
  exact est k (smooth h s hs k hk) s hs (lower h hf s hs hi k hk) z

end PCF.LCMA
