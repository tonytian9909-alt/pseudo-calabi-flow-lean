module

public import Kahler.InverseJet
public import Kahler.HolderSpaces.LittleParametric
public import Kahler.HolderSpaces.LittleSmoothFamily
import Kahler.HolderSpaces.JetFamilyAt

/-! # Inverse coordinate jets evaluated along a moving chart -/
@[expose] public section
namespace Kahler.Little
open Function
open scoped ContDiff

variable {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p : P}

theorem smoothAt_spatialJet {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {ψ : P → W → B} {x : W} (h : ContDiffAt ℝ ∞ (uncurry ψ) (p,x)) :
    ContDiffAt ℝ ∞ (fun z : P × W =>
      (fderiv ℝ (ψ z.1) z.2, fderiv ℝ (fderiv ℝ (ψ z.1)) z.2)) (p,x) := by
  have d := spatial_fderiv (m := ∞) h (by simp)
  exact d.prodMk (spatial_fderiv (f := fun b => fderiv ℝ (ψ b)) d (by simp))

/-- This only uses the local regularity of both coordinate maps.
The identity between a map and its inverse enters the Hessian formula separately. -/
theorem smoothAt_inverseJet [CompleteSpace W] {β : ℝ} (hb : 0 < β) (lt : β < 1)
    {D : Set W} [CompactSpace ↥D] {φ ψ : P → W → W}
    (hf : ∀ x ∈ D, ContDiffAt ℝ ∞ (uncurry φ) (p,x))
    (hg : ∀ x ∈ D, ContDiffAt ℝ ∞ (uncurry ψ) (p,φ p x)) :
    SmoothFamilyAt β (fun b (z : D) =>
      (fderiv ℝ (ψ b) (φ b z), fderiv ℝ (fderiv ℝ (ψ b)) (φ b z))) p := by
  apply smoothAt_of_joint hb lt (K := D) (f := fun b z =>
    (fderiv ℝ (ψ b) (φ b z), fderiv ℝ (fderiv ℝ (ψ b)) (φ b z)))
  intro x hx
  exact (smoothAt_spatialJet (hg x hx)).comp (f := fun z : P × W => (z.1,φ z.1 z.2))
    (p,x) (contDiffAt_fst.prodMk (hf x hx))

end Kahler.Little
