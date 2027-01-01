module

public import Kahler.PathDistance.MabuchiAcceleration
public import Kahler.PathDistance.MabuchiRiemannian
public import Kahler.PathDistance.MabuchiInterval
public import Kahler.FormConstantScalar
public import Kahler.FormProper

/-! # Static geodesic references for the smooth Mabuchi metric

These three independent specializations are used only for metric
projection onto the cscK orbit. The first gives no length estimate,
the second has no group or normalization, and the third concerns
arbitrary distance segments with smooth values. None supplies a
projection, a choice of nearest orbit element or its uniqueness.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form
open TimeIntegral Set
open scoped Manifold ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace M] [MeasurableSpace M] {a : ComplexCover ι κ M} (G : a.Form)

/-- Mabuchi, Osaka J. Math. 24 (1987), §§1.3, 2.6, 3.1, Theorem 3.5, Remark 5.3.4,
Corollary 6.2.1 and Theorem 6.3, specialized to one connected orbit.
Take the horizontal lift of the complete symmetric-space geodesic
through the two pullbacks. Only the metric tensors of the endpoints
are prescribed. The representative at time zero fixes its constant. -/
def MabuchiOrbitGeodesics : Prop :=
  letI := a.realAtlas
  CompactSpace M → ConnectedSpace M → T2Space M → BorelSpace M →
  IsManifold 𝓘(ℂ,ι → ℂ) ∞ M → 0 < Fintype.card ι → G.IsKahler → G.ConstantScalar →
  let group := connectedComponentIn a.biholomorphicMaps (ContinuousMap.id M)
  ∀ σ ∈ group, ∀ τ ∈ group, ∃ φ : ℝ → M → ℝ,
    G.SmoothPath φ ∧ G.MabuchiEquation φ ∧ G.aubinEnergy (φ 0) = 0 ∧
    (∀ t ∈ Icc (0:ℝ) 1, G.meanAt (φ t) (speed φ t) = 0) ∧
    G.pullsPerturbation (φ 0) 0 σ ∧ G.pullsPerturbation (φ 1) 0 τ ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∃ γ ∈ group, G.pullsPerturbation (φ t) 0 γ

/-- Chen, arXiv:math/0007057, §2.3 (1), Definition 5 and Corollaries 2–3.
A smooth solution of the geodesic equation has length at most that
of any smooth competitor with the same endpoints. Volume is ω^n/n!. -/
def ChenGeodesicMinimum : Prop :=
  letI := a.realAtlas
  CompactSpace M → ConnectedSpace M → T2Space M → BorelSpace M →
  IsManifold 𝓘(ℂ,ι → ℂ) ∞ M → 0 < Fintype.card ι → G.IsKahler →
  ∀ φ, G.SmoothPath φ → G.ChenEquation φ →
    ∀ ψ, G.SmoothPath ψ → ψ 0 = φ 0 → ψ 1 = φ 1 →
      G.riemannianLengthL2 φ ≤ G.riemannianLengthL2 ψ

/-- Darvas–Lu, arXiv:1810.04661, Theorems 1.1(i) and 1.2 at p = 2,
restricted to segments all of whose values are smooth potentials.
Use the ambient interval distance with probability volume. The
parametrization need not be differentiable. -/
def DarvasLuComparison : Prop :=
  letI := a.realAtlas
  ∀ [CompactSpace M] [ConnectedSpace M] [T2Space M] [BorelSpace M],
  IsManifold 𝓘(ℂ,ι → ℂ) ∞ M → 0 < Fintype.card ι → G.IsKahler →
  ∀ (h : G.LocallyKahler) (φ : ℝ → M → ℝ), (∀ t ∈ Icc (0:ℝ) 1, G.smoothPotential 1 (φ t)) →
    (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      h.intervalDistanceL2 (φ s) (φ t) = |s - t| * h.intervalDistanceL2 (φ 0) (φ 1)) →
    ∀ u, G.smoothPotential 1 u → ∀ t ∈ Icc (0:ℝ) 1,
      h.intervalDistanceL2 u (φ t) ^ 2 ≤
        (1-t) * h.intervalDistanceL2 u (φ 0) ^ 2 + t * h.intervalDistanceL2 u (φ 1) ^ 2 -
          t * (1-t) * h.intervalDistanceL2 (φ 0) (φ 1) ^ 2

/-- The three literature inputs concern geodesics, independently of the
existence of a nearest point. -/
structure GeodesicReferences : Prop where
  orbit : G.MabuchiOrbitGeodesics
  minimum : G.ChenGeodesicMinimum
  comparison : G.DarvasLuComparison

end Kahler.ComplexCover.Form
