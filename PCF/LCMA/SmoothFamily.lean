module

public import PCF.LCMA.Auxiliary
public import PCF.LCMA.Spatial
public import PCF.LCMA.SurfaceEmbedding
public import Kahler.PoissonGauge
import Kahler.BackgroundConnected
import Kahler.ChartBiLip
import Kahler.CoverAubinCocycleSegment

/-! # Resolvent estimates on the entire smooth Kähler class

No additive normalization is imposed on a potential. In higher dimension
the implicit step and all its affine segments are again smooth members
of the same class. Only the ordinary Poisson test property is needed on
these segments. In dimension one both auxiliary solves are bypassed.
-/
@[expose] public section
noncomputable section
namespace PCF.LCMA
open Kahler ComplexCover MeasureTheory

variable {n : ℕ} {κ X H : Type*} [MetricSpace X] {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} {p : H → b.SameClass}

abbrev SmoothClass (b : a.Potential) := {g : b.SameClass // g.val.Smooth}

theorem ImplicitSolvableAt.of_smooth (hb : b.Smooth) (aux : b.AffineMA)
    {g : b.SameClass} (sm : g.val.Smooth) : ImplicitSolvableAt g := by
  obtain ⟨_,rep⟩ := g.property
  exact fun _ ht _ => aux.implicit_step hb rep (rep.smoothScalar hb sm) ht

variable [CompactSpace X]

theorem SmoothImplicit.of_smooth (hb : b.Smooth) (aux : b.AffineMA)
    (sm : ∀ i, (p i).val.Smooth) : SmoothImplicit p := by
  intro i s hs k step
  obtain ⟨_,rep⟩ := (p i).property
  exact aux.implicit_smooth hb rep (rep.smoothScalar hb (sm i)) hs step

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]

theorem AuxiliaryPoisson.of_smooth (hb : b.Smooth) (aux : b.AffineMA)
    (tests : ∀ g : SmoothClass b, b.PoissonTests g.val.val ν)
    (sm : ∀ i, (p i).val.Smooth) : AuxiliaryPoisson p ν := by
  intro i s hs _ k step t ht
  obtain ⟨_,rep⟩ := (p i).property
  have hk := rep.symm.diff step.symm
  have seg := hk.symm.diff (step.segment ht)
  have reg := aux.implicit_segment_smooth hb rep (rep.smoothScalar hb (sm i)) hs step t
  exact tests ⟨seg.member,reg⟩

variable [Nonempty X]

/-- The index type may select a subfamily, but the auxiliary metrics
need not belong to that subfamily. Neither the mean nor the equation
field of the family occurs in these two estimates. -/
theorem CoverEstimates.of_smooth {d : Family H X}
    (w : a.Partition) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
    (pi : UniformMovingPoincare (b.energyFamily w ν))
    (sob : UniformMovingSobolev n (b.energyFamily w ν))
    (osc : PotentialOscillation b) (spatial : n ≠ 1 → SpatialInputs a)
    (aux : n ≠ 1 → b.AffineMA)
    (tests : n ≠ 1 → ∀ g : SmoothClass b, b.PoissonTests g.val.val ν)
    (sm : ∀ i, (p i).val.Smooth)
    (density : ∀ i, b.ratio (p i).val = d.F i)
    (trace : ∀ i x, Wedge.trace (b.frame (p i).val x).w = d.trace i x) :
    CoverEstimates d p := by
  have solve (high : n ≠ 1) (i : H) : ImplicitSolvableAt (p i) :=
    .of_smooth hb (aux high) (sm i)
  have dim : 0 < Fintype.card (Fin n) := by simpa using hn
  refine ⟨trace_bounds w ν (fun h => solve (by simpa using h)) dim osc density trace,?_⟩
  by_cases one : n = 1
  · have embed : SurfaceEmbedding b ν :=
      SurfaceEmbedding.of_sobolev (w := w) (by simpa using one) hd.chartBiLip
        (by simpa using sob)
    exact (embed.analysis w).decay (by simpa using one)
  have geo : SpatialGeometry b := ⟨spatial one,b.isRiemannian_of_background hd⟩
  exact geo.decay w hd.connected (.of_smooth hb (aux one) sm) (solve one)
    density dim osc (.of_smooth hb (aux one) (tests one) sm) pi

namespace SmoothClass

variable (b : a.Potential)

/-- The ratio and trace are evaluated at the given metric, independently
of the choice of its global potential difference. -/
def family (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] : Family (SmoothClass b) X where
  F g := b.ratio g.val.val
  trace g x := Wedge.trace (b.frame g.val.val x).w
  mean f := ∫ x, f x ∂b.probability ν
  solves g u f := a.Twice u ∧ g.val.val.laplacian u = f

theorem estimates (w : a.Partition) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
    (pi : UniformMovingPoincare (b.energyFamily w ν))
    (sob : UniformMovingSobolev n (b.energyFamily w ν))
    (osc : PotentialOscillation b) (spatial : n ≠ 1 → SpatialInputs a)
    (aux : n ≠ 1 → b.AffineMA)
    (tests : n ≠ 1 → ∀ g : SmoothClass b, b.PoissonTests g.val.val ν) :
    CoverEstimates (family b ν) (fun i => i.val) :=
  .of_smooth w ν hd hb hn pi sob osc spatial aux tests (fun i => i.property)
    (fun _ => rfl) (fun _ _ => rfl)

end SmoothClass
end PCF.LCMA
