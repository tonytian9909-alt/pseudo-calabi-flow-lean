module

public import Kahler.Dbar.WeightedDbarVolume
public import Kahler.LeviUpperBound

/-! # The weighted estimate for a singular metric

Corollary 5.3 also allows locally integrable line weights with a
current lower bound. We recover the essential upper bound from the
Levi current before interpreting the coefficient of the solution.
-/
@[expose] public section
namespace Kahler
open MeasureTheory ComplexCoordinates ComplexHessian
open PotentialChart (complexify)
open scoped ComplexOrder ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Corollary 5.3 in degree (n,1), allowing singular weights. -/
def Demailly (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  DemaillyFor ι (fun U φ => LocallyIntegrableOn φ U volume)

theorem Demailly.toC2 (solve : Demailly ι) : DemaillyC2 ι :=
  DemaillyFor.restrict solve fun _ op _ reg =>
    reg.continuousOn.locallyIntegrableOn op.measurableSet

/-- The input for a singular weight is a positive current. No pointwise
value of its Hessian, or even of its logarithmic potential, is needed. -/
theorem Demailly.solve_current (solve : Demailly ι) (hn : 0 < Fintype.card ι)
    {U : Set (ι → ℂ)} (dom : WeaklyPseudoconvex U) {P Ψ : (ι → ℂ) → ℝ}
    (sm : ContDiffOn ℝ ∞ P U) (pos : ∀ z ∈ U, (gram X Y (complexify P) z).PosDef)
    {δ : ℝ} (hd : 0 < δ)
    (curv : PositiveLeviCurrent volume U (fun z => Ψ z - δ * P z)) :
    DbarBound volume (fundamentalVolume volume U (gram X Y (complexify P))) U P Ψ δ := by
  obtain ⟨reg,upper⟩ := curv.locally_bddAbove_of_sub dom.isOpen (sm.continuousOn.const_mul δ)
  refine DemaillyFor.solve_weight solve hn dom sm pos hd ?_ upper curv
  simpa only [Pi.smul_def, smul_eq_mul, div_eq_inv_mul] using reg.smul (2:ℝ)⁻¹

theorem Demailly.weighted (solve : Demailly ι) :
    WeightedDbar (volume : Measure (ι → ℂ)) (fundamentalVolume volume) :=
  solve.toC2.weighted

theorem Demailly.dbarL2 (solve : Demailly ι) : DbarL2 (volume : Measure (ι → ℂ)) :=
  solve.toC2.dbarL2

end Kahler
