module

public import Kahler.SoftEnergy
public import Kahler.PowerEstimate
public import Kahler.GradientChain
import Mathlib.Tactic.Linarith

/-! # A uniform upper bound above a sublevel set

Only the gradient chain rule and Green identity for the original scalar
are used. The level m can be chosen after the function and the measure.
In particular, m can be a median. No L² bound on f is required.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {f L q : X → ℝ} {μ : Measure X}

theorem Green.sub_const (h : Green μ f L q) (m : ℝ) : Green μ (fun x => f x - m) L q := by
  intro g g' hg hc
  refine h (fun y => g (y-m)) (fun y => g' (y-m)) (fun x => ?_) hc
  exact HasDerivAt.comp_sub_const (f x) m (hg x)

namespace Moser
variable {ν : Measure X} {a : MovingSlice ν}

/-- Analytic compatibility of one function with the chosen Dirichlet form.
The derivative and integral hypotheses do not involve the Sobolev constants. -/
structure Test (a : MovingSlice ν) (f L : X → ℝ) : Prop where
  continuous : Continuous f
  lap : Continuous L
  grad : Continuous (a.grad f)
  parts : Green a.volume f L (fun x => a.grad f x ^ 2)
  chain : a.Chain f
  domain : ∀ m p : ℝ, 2 ≤ p → (fun x => softPower p (f x - m)) ∈ a.domain

variable [CompactSpace X] [OpensMeasurableSpace X] {A p P χ C α : ℝ}

theorem Test.powers (t : Test a f L) (ha : 0 ≤ A) (hl : ∀ x, -A ≤ L x)
    (m : ℝ) (hp : 2 ≤ p) :
    let v := fun x => softPower p (f x - m)
    a.Admissible v ∧ a.energy v ≤ A*p*moment a.volume (p-1) (fun x => soft (f x - m)) := by
  let g y := softPower p (y-m)
  let dg y := softSlope p (y-m)
  have hd (y : ℝ) : HasDerivAt g (dg y) y :=
    HasDerivAt.comp_sub_const y m (softPower_hasDerivAt p (y-m))
  have cd : Continuous dg := (continuous_softSlope p).comp (continuous_id.sub continuous_const)
  refine ⟨t.chain.admissible t.continuous t.grad hd cd (t.domain m p hp), ?_⟩
  change (∫ x, a.grad (g ∘ f) x ^ 2 ∂a.volume) ≤ _
  simp_rw [t.chain g dg hd cd]
  exact soft_energy hp ha (t.continuous.sub continuous_const) t.lap (t.grad.pow 2)
    (fun _ => sq_nonneg _) hl (t.parts.sub_const m)

/-- All constants are independent of the function and the level. -/
theorem Test.upper_bound [a.volume.IsOpenPosMeasure] (t : Test a f L)
    (hP : 0 ≤ P) (hχ : 1 < χ) (hC : 0 ≤ C) (ha : 0 ≤ A) (hα : 0 < α)
    (pi : a.Poincare P) (sob : a.Sobolev χ C) (hl : ∀ x, -A ≤ L x)
    {m : ℝ} (mass : α ≤ a.volume.real {x | f x ≤ m}) (x : X) :
    f x - m ≤ upper P χ C A α := by
  have h : α ≤ a.volume.real {y | soft (f y - m) ≤ 2} :=
    mass.trans (measureReal_mono fun y hy => soft_le (sub_nonpos.mpr hy))
  exact (le_soft _).trans (bound_of_powers hP hχ hC ha hα pi sob (fun _ => soft_one _)
    h (fun _ hp => t.powers ha hl m hp) x)

/-- Common bound for functions with a prescribed lower Laplacian bound
and a sublevel set of prescribed mass. -/
def Control (a : MovingSlice ν) (A α U : ℝ) : Prop :=
  ∀ {f L : X → ℝ}, Test a f L → (∀ x, -A ≤ L x) → ∀ {m : ℝ},
    α ≤ a.volume.real {x | f x ≤ m} → ∀ x, f x - m ≤ U

theorem control [a.volume.IsOpenPosMeasure]
    (hP : 0 ≤ P) (hχ : 1 < χ) (hC : 0 ≤ C) (ha : 0 ≤ A) (hα : 0 < α)
    (pi : a.Poincare P) (sob : a.Sobolev χ C) : Control a A α (upper P χ C A α) :=
  fun {_ _} h hl {_} hm => h.upper_bound hP hχ hC ha hα pi sob hl hm

end Moser
end Kahler
