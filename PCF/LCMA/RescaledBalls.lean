module

public import PCF.LCMA.BackgroundComparison
public import PCF.LCMA.Pinching
public import Kahler.RicciBalls
import PCF.LCMA.Rescaling
import Mathlib.Tactic.Positivity

/-! # Rescaled balls of the implicit metrics, (2.24a)–(2.24e)

Use the same implicit equation as in the trace test. On the positive
times of interest, equality of local metrics suffices for independence
of choices, including values off the chart domains.
-/
@[expose] public section
noncomputable section
namespace PCF.LCMA
open Kahler ComplexCover

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {d : Family H X} {p : H → b.SameClass}

def rescaled (p : H → b.SameClass) (h : H) (r : ℝ) (x y : X) : ℝ := by
  classical
  exact if ex : ∃ k : a.Potential, k.Represents (p h).val (fun z => -r * b.ratio k z) then
    ex.choose.chartDistance x y / Real.sqrt r else 0

theorem rescaled_eq [CompactSpace X] {h : H} {r : ℝ} {k : a.Potential} (hr : 0 < r)
    (step : k.Represents (p h).val (fun z => -r * b.ratio k z)) :
    rescaled p h r = fun x y => k.chartDistance x y / Real.sqrt r := by
  have ex : ∃ v : a.Potential, v.Represents (p h).val (fun z => -r * b.ratio v z) := ⟨k,step⟩
  have eq := (ex.choose_spec.implicit_unique step hr).2.step_eq
  funext x y
  rw [rescaled,dite_eq_left ex,Potential.chartDistance,eq]
  rfl

theorem rescaled_comparison [CompactSpace X] (base : b.BackgroundDistance)
    (hn : 0 < Fintype.card ι) (osc : PotentialOscillation b)
    (solve : ∀ h, ImplicitSolvableAt (p h)) (density : ∀ h, b.ratio (p h).val = d.F h)
    {B : ℝ} (hb : 0 ≤ B) :
    DistanceComparison d B (rescaled p) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ s, 0 < s → s ≤ 1 → ∀ k : a.Potential,
        k.Represents (p h).val (fun x => -s * b.ratio k x) → k.RicciLower (C/s) := by
  obtain ⟨η,c,C,hη,hi,hc,hC,sharp⟩ := pinching hn osc B hb
  refine ⟨?_,C,hC,?_⟩
  swap
  · intro h hf s hs hi k step i y hy
    rw [← density] at hf
    exact (sharp (p h) (solve h) hf s hs hi k step i y hy).2.2
  let m : ℝ := (Fintype.card ι - (1:ℝ)) * (1-η)
  have hm : 0 ≤ m := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) (sub_nonneg.mpr hi.le)
  have point (h : H) (hf : ∀ x, |d.F h x| ≤ B) (r : ℝ) (hr : 0 < r) (rt : r ≤ 1) :
      ∃ k : a.Potential, rescaled p h r = (fun x y => k.chartDistance x y / Real.sqrt r) ∧
        Chain.Linked k.step ∧ ∀ x y,
          dist x y ≤ (Real.sqrt c)⁻¹ * r ^ (η/2) * rescaled p h r x y ∧
          rescaled p h r x y ≤ Real.sqrt C / r ^ ((1+m)/2) * dist x y := by
    obtain ⟨k,step⟩ := solve h r hr rt
    rw [← density] at hf
    have both := sharp (p h) (solve h) hf r hr rt k step
    obtain ⟨link,ine⟩ := base.compare (k := k)
      (by positivity : 0 < c * r ^ (1-η)) (by positivity : 0 ≤ C * r ^ (-m))
      (fun i y hy => (both i y hy).1) (fun i y hy => (both i y hy).2.1)
    have eq := rescaled_eq (p := p) (h := h) hr step
    refine ⟨k,eq,link,fun x y => ?_⟩
    rw [eq,← lower_rescale hc hr,← upper_rescale hC hr]
    exact ⟨(ine x y).1,div_le_div_of_nonneg_right (ine x y).2 (Real.sqrt_nonneg _)⟩
  refine ⟨?_,⟨(Real.sqrt c)⁻¹,η/2,by positivity,by positivity,?_⟩,
    ⟨Real.sqrt C,(1+m)/2,by positivity,by positivity,?_⟩⟩
  · intro h hf
    constructor
    · intro r hr rt x
      obtain ⟨k,eq,_⟩ := point h hf r hr rt
      simp [eq,Potential.chartDistance]
    · intro r hr rt x y
      obtain ⟨k,eq,_⟩ := point h hf r hr rt
      simp only [eq,Potential.chartDistance,Chain.symm k.step x y]
    · intro r hr rt x y z
      obtain ⟨k,eq,link,_⟩ := point h hf r hr rt
      rw [eq,← add_div]
      exact div_le_div_of_nonneg_right (Chain.triangle link x y z) (Real.sqrt_nonneg _)
  · intro h hf r hr rt x y
    obtain ⟨_,_,_,est⟩ := point h hf r hr rt
    exact (est x y).1
  · intro h hf r hr rt x y
    obtain ⟨_,_,_,est⟩ := point h hf r hr rt
    exact (est x y).2

end PCF.LCMA
