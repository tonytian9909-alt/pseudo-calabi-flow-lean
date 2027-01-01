module

public import Kahler.Pluripotential.ContactForm
import Kahler.CoverShift
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # The upper obstacle in a chart

Adding the Hessian of Aφ + εP to the background form replaces the
background metric by the moving metric. The formula also applies to
the obstacle shifted by the supremum of the envelope.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open ComplexCoordinates ComplexHessian
open PotentialChart (complexify smooth_complexify)

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u : a.Potential} {φ P : M → ℝ}
  {j : κ} {y : ι → ℂ}

theorem Represents.contact_obstacle_twice (h : b.Represents u φ) (A ε : ℝ)
    (hp : a.Twice P) : a.Twice (fun x => A * φ x + ε * P x) :=
  Twice.linear (fun i => (h.smooth i).of_le (by norm_num)) hp A ε

theorem Represents.contact_obstacle_sub_const_twice (h : b.Represents u φ) (A ε c : ℝ)
    (hp : a.Twice P) : a.Twice (fun x => A * φ x + ε * P x - c) :=
  fun i => (h.contact_obstacle_twice A ε hp i).sub contDiffOn_const

/-- This identity precedes both the positivity test and use of the
pressure equation. It holds for either choice of sign. -/
theorem Represents.contact_obstacle (h : b.Represents u φ) (A ε : ℝ)
    (hp : a.Twice P) (hy : y ∈ (a.e j).source) :
    b.baseForm A ε j y +
      ComplexHessian.gram X Y (complexify ((fun x => A * φ x + ε * P x) ∘ a.e j)) y =
      b.contactForm u A ε P j y := by
  have nh := (a.e j).open_source.mem_nhds hy
  have lin := gram_real_linear X Y A ε
    (((smooth_complexify (h.smooth j)).contDiffAt nh).of_le (by norm_num))
    ((smooth_complexify (hp j)).contDiffAt nh)
  rw [h.gram hy] at lin
  rw [show (fun x => A * φ x + ε * P x) ∘ a.e j =
      fun z => A * (φ ∘ a.e j) z + ε * (P ∘ a.e j) z from rfl, lin, baseForm, contactForm]
  simp only [Complex.coe_smul, smul_sub, smul_add]
  abel

theorem Represents.contact_obstacle_sub_const (h : b.Represents u φ) (A ε c : ℝ)
    (hp : a.Twice P) (hy : y ∈ (a.e j).source) :
    b.baseForm A ε j y +
      ComplexHessian.gram X Y (complexify ((fun x => A * φ x + ε * P x - c) ∘ a.e j)) y =
      b.contactForm u A ε P j y := by
  rw [← h.contact_obstacle A ε hp hy]
  exact congrArg (b.baseForm A ε j y + ·) (congrFun
    (gram_complexify_sub_const X Y ((fun x => A * φ x + ε * P x) ∘ a.e j) c) y)

end Kahler.ComplexCover.Potential
