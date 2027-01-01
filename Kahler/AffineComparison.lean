module

public import Kahler.Energy.CoverAubinCocycleSegment
public import Kahler.ImplicitDensity
import Mathlib.Tactic.Linarith

/-! # Comparison for the positive-slope Monge–Ampère equation

The maximum principle applies to differences of represented potentials.
The centres need not represent positive metrics or even be continuous.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential.Represents

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M] [CompactSpace M]
  {a : ComplexCover ι κ M} {b u v : a.Potential} {ψ χ f g : M → ℝ} {β D : ℝ}

/-- A lower bound on the first log ratio and an upper bound on the second
suffice. The difference bound D can have either sign. -/
theorem affine_comparison (p : b.Represents u ψ) (q : b.Represents v χ) (hβ : 0 < β)
    (sub : ∀ x, β * (ψ x - f x) ≤ b.ratio u x)
    (sup : ∀ x, b.ratio v x ≤ β * (χ x - g x))
    (bound : ∀ x, f x - g x ≤ D) : ∀ x, ψ x - χ x ≤ D := by
  have diff : u.Represents v (fun x => -(1 : ℝ) * (ψ x - χ x)) := by
    simp only [neg_one_mul, neg_sub]
    exact p.diff q
  refine diff.implicit_upper zero_lt_one b fun y hy => ?_
  have le := le_of_mul_le_mul_left ((sub y).trans (hy.trans (sup y))) hβ
  linarith only [le, bound y]

/-- The same uniform error bound works for every positive slope. -/
theorem affine_nonexpansive (p : b.Represents u ψ) (q : b.Represents v χ) (hβ : 0 < β)
    (eq : ∀ x, b.ratio u x = β * (ψ x - f x))
    (eq' : ∀ x, b.ratio v x = β * (χ x - g x))
    (bound : ∀ x, |f x - g x| ≤ D) : ∀ x, |ψ x - χ x| ≤ D := by
  have both := fun x => abs_sub_le_iff.mp (bound x)
  intro x
  exact abs_sub_le_iff.mpr
    ⟨p.affine_comparison q hβ (fun y => (eq y).ge) (fun y => (eq' y).le) (fun y => (both y).1) x,
     q.affine_comparison p hβ (fun y => (eq' y).ge) (fun y => (eq y).le) (fun y => (both y).2) x⟩

/-- The affine equation fixes the additive constant of the global solution. -/
theorem affine_unique (p : b.Represents u ψ) (q : b.Represents v χ) (hβ : 0 < β)
    (eq : ∀ x, b.ratio u x = β * (ψ x - f x))
    (eq' : ∀ x, b.ratio v x = β * (χ x - f x)) : ψ = χ := by
  funext x
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (p.affine_nonexpansive q hβ eq eq' (fun y => by simp) x))

end Kahler.ComplexCover.Potential.Represents
