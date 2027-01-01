module

public import LCMA.SuperTest
public import Kahler.SmoothLaplace
import Kahler.SmoothStep

/-! # Smooth elliptic regularity for the shifted linearized operator

Specialize the weighted Laplacian to the positive volume ratio. This
uses only the local Euclidean regularity reference on a fixed slice.
-/
@[expose] public section
namespace LCMA
open Kahler Kahler.ComplexCover Kahler.Schauder

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential}

theorem SmoothElliptic.of_gilbargTrudinger (g : b.SameClass)
    (ref : GilbargTrudingerSmooth (2 * Fintype.card ι)) : SmoothElliptic g := by
  intro hb hg c v src
  exact hg.of_weighted_laplacian ref (w := Real.exp ∘ b.ratio g.val)
    (fun i => (hb.ratio hg i).exp) (fun x => Real.exp_pos _) v.property (c := c) src

end LCMA
