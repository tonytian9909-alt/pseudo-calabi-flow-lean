module

public import Kahler.FiberChartLoss
public import Kahler.ChartUpper
public import Kahler.Pluripotential.PlurisubharmonicMax
import Kahler.HorizontalHessian

/-! # Plurisubharmonic tests pulled back from a projection

In Claim 5.16 the projected test is smooth only on a neighborhood
of the projected ball. The zero vertical direction is allowed, and
the upper form bound for the negative is valid in every chart.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set ComplexCoordinates
open scoped ComplexOrder

variable {m : ℕ} {κ X : Type*} [MetricSpace X]
  {a : ComplexCover (Fin (m+1)) κ X} {i : κ} {U : Set X}

theorem planeProjection_continuousOn (a : ComplexCover (Fin (m+1)) κ X) (i : κ) :
    ContinuousOn (a.planeProjection i) (a.e i).target :=
  (a.planeParam i).symm.continuousOn.fst

theorem planeProjection_open (op : IsOpen U) (sub : U ⊆ (a.e i).target) :
    IsOpen (a.planeProjection i '' U) := by
  rw [show a.planeProjection i = Prod.fst ∘ (a.planeParam i).symm from rfl, image_comp]
  exact isOpenMap_fst _ ((a.planeParam i).isOpen_image_symm_of_subset_target op sub)

/-- Pull back on any subset of a chart. Openness is needed only
on the base where the C² test is differentiated. -/
theorem Potential.upper_neg_projection (g : a.Potential)
    {V : Set (Fin m → ℂ)} {v : (Fin m → ℂ) → ℝ}
    (sub : U ⊆ (a.e i).target) (op : IsOpen V) (maps : MapsTo (a.planeProjection i) U V)
    (reg : ContDiffOn ℝ 2 v V) (psh : ContinuousPSHOn V v) :
    a.TwiceOn U (fun x => -v (a.planeProjection i x)) ∧
      ∀ x ∈ U, g.HessianUpperAt (fun y => -v (a.planeProjection i y)) 0 x := by
  let f := fun z => v (planeSplit m z).1
  have d (x : X) (hx : x ∈ U) : ContDiffAt ℝ 2 v (a.planeProjection i x) :=
    reg.contDiffAt (op.mem_nhds (maps hx))
  have pos := (continuousPSHOn_iff_gram op reg).mp psh
  have bound := g.upper_sub_psh (f := f) sub (le_refl 0) zero_le_one 0
    (fun x hx => contDiffAt_projection (d x hx))
    (fun x hx => (gram_projection_posSemidef_iff (d x hx)).mpr (pos _ (maps hx)))
  simpa only [zero_mul, zero_add, neg_one_mul, sub_zero] using! bound

end Kahler.ComplexCover
