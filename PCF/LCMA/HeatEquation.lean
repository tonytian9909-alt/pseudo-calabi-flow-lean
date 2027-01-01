module

public import PCF.LCMA.DistanceCaps
public import PCF.LCMA.HeatDrift
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the auxiliary heat equation to the two-scale drift

The heat time is τ, the implicit step is s, and the barrier is at scale r.
Harnack and the drift use the same averaging operators. The latter only
uses the equation on (0,1] and continuity up to τ=0.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler ComplexCover Set

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {d : Family H X} {p : H → b.SameClass}
  {F : ℝ} {δ : H → ℝ → X → X → ℝ}

structure HeatEquation (Q : ℝ → Markov X) (k : a.Potential) (s : ℝ) : Prop where
  initial : ∀ v : C(X, ℝ), (Q 0).op v = v
  cont : ∀ v : C(X, ℝ), a.Twice v →
    ContinuousOn (fun p : ℝ × X => (Q p.1).op v p.2) (Icc 0 1 ×ˢ univ)
  space : ∀ v : C(X, ℝ), a.Twice v → ∀ t ∈ Ioc (0 : ℝ) 1, a.Twice ((Q t).op v)
  laplace : ∀ v : C(X, ℝ), a.Twice v →
    ContinuousOn (fun p : ℝ × X => k.laplacian ((Q p.1).op v) p.2) (Ioo 0 1 ×ˢ univ)
  time : ∀ v : C(X, ℝ), a.Twice v → ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x,
    HasDerivWithinAt (fun τ => (Q τ).op v x)
      (s * k.laplacian ((Q t).op v) x) (Icc 0 1) t

/-- The time-one and half-time averages are evaluations of the same
solution family. The metric is forced by the implicit equation at s. -/
def AuxiliaryHeat (d : Family H X) (p : H → b.SameClass) (F : ℝ)
    (δ : H → ℝ → X → X → ℝ) : Prop :=
  ∃ Q : H → ℝ → ℝ → Markov X,
    (∀ h, (∀ x, |d.F h x| ≤ F) → ∀ s, 0 < s → s ≤ 1 → ∀ k : a.Potential,
      k.Represents (p h).val (fun x => -s * b.ratio k x) → HeatEquation (Q h s) k s) ∧
    ∀ R : ℝ, 1 ≤ R → ∃ M : ℝ, 0 < M ∧ ∀ h, (∀ x, |d.F h x| ≤ F) →
      HeatHarnack (δ h) (fun s => Q h s (1/2)) (fun s => Q h s 1) 1 R M

variable [CompactSpace X]

theorem AuxiliaryHeat.uniform (heat : AuxiliaryHeat d p F δ)
    (solve : ∀ h, ImplicitSolvableAt (p h)) (density : ∀ h, b.ratio (p h).val = d.F h)
    (dist : ∀ h, (∀ x, |d.F h x| ≤ F) → HeatDistance (δ h) 1)
    (caps : DistanceCaps d p F δ) (hF : 0 ≤ F) : UniformHeat d F δ := by
  obtain ⟨Q,eq,har⟩ := heat
  obtain ⟨C,hc,build⟩ := caps
  let L := (Fintype.card ι : ℝ) + 2 * F
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨fun h s => Q h s 1,fun h s => Q h s (1/2),dist,har,C + C * L,by positivity,?_⟩
  intro A hA
  have ha := zero_lt_one.trans_le hA
  obtain ⟨T,ht,ht₂,cap⟩ := build A hA
  refine ⟨T,ht,by linarith,?_⟩
  intro h hf
  choose! f test using cap h hf
  refine ⟨{ pos := ha, u := f, d := C/A, e := C*L/A, error := by positivity
            range := fun r hr hi q => (test r hr hi q).range
            lower := fun r hr hi q => (test r hr hi q).lower
            center := fun r hr hi q => (test r hr hi q).center
            drift := ?_ }, ?_⟩
  · intro r hr hi s hs fit q x
    have one : s ≤ 1 := by linarith
    obtain ⟨k,hk⟩ := solve h s hs one
    have sol := eq h hf s hs one k hk
    have up := HeatUpper.of_heatEquation (Q h s) hs.le sol.initial sol.cont sol.space sol.time
    have fu : ∀ y, |b.ratio (p h).val y| ≤ F := by rw [density]; exact hf
    have ftest := test r hr hi q
    exact (up.drift hk hs fu (f r q) ftest.twice (by positivity) (ftest.lap k) x).trans_eq
      (by change _ + _ * L = _; ring)
  · exact (add_div C (C*L) A).symm.le

end PCF.LCMA
