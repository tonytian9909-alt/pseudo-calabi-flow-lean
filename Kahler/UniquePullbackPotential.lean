module

public import Kahler.OriginalEnergySlice
public import Kahler.FormProper

/-! # Normalized potentials of a fixed pullback

The pairings determine the coefficient matrix by testing on the standard
basis. Neither invertibility of the map nor any group action is used.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Matrix
open scoped Matrix

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {σ : C(M,M)}

theorem PullsCoefficients.unique
    {A B T : κ → (ι → ℂ) → Matrix ι ι ℂ}
    (p : a.PullsCoefficients A T σ) (q : a.PullsCoefficients B T σ)
    (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) : A i y = B i y := by
  let z := σ (a.e i y)
  have pair (v w : ι → ℂ) := (p i (a.index z) y hy (a.mem z) v w).trans
    (q i (a.index z) y hy (a.mem z) v w).symm
  ext j k : 1
  simpa [Pi.star_single,single_dotProduct] using pair (Pi.single j 1) (Pi.single k 1)

variable [Fintype κ] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {G : a.Form} {f g v : M → ℝ}

theorem Form.LocallyKahler.eq_of_pull (h : G.LocallyKahler)
    (hf : f ∈ G.energySlice) (hg : g ∈ G.energySlice)
    (p : G.pullsPerturbation f v σ) (q : G.pullsPerturbation g v σ) : f = g :=
  h.eq_of_testForm_eq hf.1 hg.1 (PullsCoefficients.unique p q) (hf.2.trans hg.2.symm)

end Kahler.ComplexCover
