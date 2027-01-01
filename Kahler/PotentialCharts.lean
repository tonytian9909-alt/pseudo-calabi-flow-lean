module

public import Kahler.CofactorChange
public import Kahler.OpenFlux
import Mathlib.Tactic.NormNum

/-! # Green's formula in charts with local Kähler potentials

The atlas fixes a partition, a volume and two potentials on each open
coordinate domain. One comparison of metrics per point serves every
flux. Each test supplies the scalar derivatives in these coordinates
and the compatibility of the cutoff derivatives on overlaps.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Measure ComplexHessian MatrixCalculus RealFlux Set
open scoped Matrix.Norms.Operator

variable {M E V ι κ : Type*} [MeasurableSpace M] [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [Fintype ι] [DecidableEq ι]
  {μ : Measure M} {ν : Measure V} {s : M → NormalPair ι E} {χ : M → ℝ}

/-- The two divergence-free matrix densities associated to a pair of potentials. -/
inductive CofactorKind
  | ordinary
  | mixed

def CofactorKind.field {D : Type*} (k : CofactorKind) (g h : D → Matrix ι ι ℂ) :=
  match k with
  | .ordinary => cofactor g
  | .mixed => mixedCofactor g h

namespace PotentialChart

abbrev complexify {D : Type*} (v : D → ℝ) := fun y => (v y : ℂ)

omit [MeasurableSpace V] in
theorem smooth_complexify {f : V → ℝ} {U : Set V} {m : WithTop ℕ∞}
    (hf : ContDiffOn ℝ m f U) : ContDiffOn ℝ m (complexify f) U :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn hf

end PotentialChart
open PotentialChart

/-- The target coordinates are fixed on U. Only the source frame s
is normal. The Haar measure ν includes the fixed volume convention. -/
structure PotentialChart (μ : Measure M) (ν : Measure V)
    (s : M → NormalPair ι E) (χ : M → ℝ) where
  U : Set V
  isOpen : IsOpen U
  region : Set M
  param : V → M
  cont : ContinuousOn param U
  X : ι → V
  Y : ι → V
  moving : V → ℝ
  base : V → ℝ
  smooth : ContDiffOn ℝ 4 moving U
  baseSmooth : ContDiffOn ℝ 4 base U
  change : ∀ y ∈ U, let a := s (param y)
    MetricChange (a.g a.x) (a.g₀ a.x)
      (gram X Y (complexify moving) y) (gram X Y (complexify base) y)
  volume : μ.restrict region = ((ν.restrict U).withDensity fun y =>
    ENNReal.ofReal (gram X Y (complexify moving) y).det.re).map param
  outside : ∀ x ∉ region, χ x = 0
  cutoff : ContDiffOn ℝ 1 (χ ∘ param) U
  compact : HasCompactSupport (U.indicator (χ ∘ param))
  interior : tsupport (U.indicator (χ ∘ param)) ⊆ U

namespace PotentialChart
variable (c : PotentialChart μ ν s χ)

def g := gram c.X c.Y (complexify c.moving)
def g₀ := gram c.X c.Y (complexify c.base)
def density (y : V) := (c.g y).det.re
def pull (f : M → ℝ) := complexify (f ∘ c.param)

theorem unit (y : V) (hy : y ∈ c.U) : IsUnit (c.g y).det :=
  (c.change y hy).target_unit (s (c.param y)).unit_g

theorem positive (y : V) (hy : y ∈ c.U) : 0 < c.density y :=
  (c.change y hy).density_pos (s (c.param y)).density_pos

theorem continuousAt_density (y : V) (hy : y ∈ c.U) : ContinuousAt c.density y :=
  (contDiffAt_det (contDiff_gram c.X c.Y ((smooth_complexify c.smooth).contDiffAt
    (c.isOpen.mem_nhds hy)) (m := 2) (by norm_num))).continuousAt.re

theorem measurable [BorelSpace V] : AEMeasurable c.density (ν.restrict c.U) :=
  (show ContinuousOn c.density c.U from fun y hy =>
    (c.continuousAt_density y hy).continuousWithinAt).aemeasurable c.isOpen.measurableSet

theorem densityOn (k : CofactorKind) :
    DensityOn c.X c.Y (k.field c.g c.g₀) c.U := by
  have hg := (smooth_complexify c.smooth).of_le (show (3 : WithTop ℕ∞) ≤ 4 by norm_num)
  cases k with
  | ordinary => exact DensityOn.of_cofactor c.X c.Y c.isOpen hg c.unit
  | mixed =>
    exact DensityOn.of_mixedCofactor c.X c.Y c.isOpen hg
      ((smooth_complexify c.baseSmooth).of_le (by norm_num)) c.unit

/-- Change of the Hessian of f and of the covectors ∂u and ∂̄f.
F and U are the representatives used for the pointwise calculations. -/
def Transforms (f u : M → ℝ) (F U : M → E → ℂ) : Prop :=
  ∀ y, ∀ hy : y ∈ c.U, let x := c.param y
    TestChange (c.change y hy).A (s x).X (s x).Y (F x) (U x) (s x).x
      c.X c.Y (c.pull f) (c.pull u) y

variable {f u lap pairing e : M → ℝ} {k : CofactorKind}

def cutoffPair (k : CofactorKind) (f : M → ℝ) :=
  RealFlux.pair c.X c.Y (k.field c.g c.g₀) (c.pull f) (χ ∘ c.param)

/-- Realize the flux from the two scalar contractions. The scalar f
can itself contain a weight, so the additional real multiplier is one. -/
def toOpenFlux [BorelSpace V] (hu : ContDiffOn ℝ 1 (u ∘ c.param) c.U)
    (hf : ContDiffOn ℝ 2 (f ∘ c.param) c.U)
    (hc : ∀ y ∈ c.U, Contractions c.X c.Y (k.field c.g c.g₀) (c.pull f) (c.pull u) y
      (c.density y) (lap (c.param y)) (pairing (c.param y)))
    (he : ∀ x ∉ c.region, e x = 0)
    (hd : ∀ y ∈ c.U, c.cutoffPair k f y = c.density y * e (c.param y)) :
    OpenFluxChart μ ν u lap pairing χ e (dirs c.X c.Y) := by
  refine OpenFluxChart.of_hessian c.isOpen c.region c.param c.cont c.density c.measurable
    (fun y hy => (c.positive y hy).le) c.volume (fun x hx => ⟨c.outside x hx, he x hx⟩)
    c.cutoff c.compact c.interior hu (c.densityOn k) (smooth_complexify hf)
    (contDiffOn_const (c := (1:ℝ))) ?_ ?_ ?_
  · intro y hy
    rw [one_mul, ← (hc y hy).hessian]
    simp [RealFlux.pair, dz, pull]
  · intro y hy
    rw [one_mul]
    exact (hc y hy).real_pair Filter.EventuallyEq.rfl
  · intro y hy
    rw [one_mul]
    exact hd y hy

end PotentialChart

variable [Fintype κ]

/-- The same open charts and partition of unity can be used for many tests. -/
structure PotentialAtlas (κ : Type*) [Fintype κ] (μ : Measure M) (ν : Measure V)
    (s : M → NormalPair ι E) where
  χ : κ → M → ℝ
  chart : ∀ i, PotentialChart μ ν s (χ i)
  continuous : ∀ i, Continuous (χ i)
  one : ∀ x, ∑ i, χ i x = 1

namespace PotentialAtlas
variable (a : PotentialAtlas κ μ ν s)

/-- A common curve for the action of one flux on all cutoffs. The
derivatives can differ between fluxes. Their sum will vanish by the
partition identity. No integral cancellation is assumed. -/
def Compatible (k : CofactorKind) (f : M → ℝ) : Prop :=
  ∃ e : κ → M → ℝ, (∀ i, Continuous (e i)) ∧
    (∀ i x, x ∉ (a.chart i).region → e i x = 0) ∧
    (∀ i y, y ∈ (a.chart i).U →
      (a.chart i).cutoffPair k f y = (a.chart i).density y * e i ((a.chart i).param y)) ∧
    ∀ x, ∃ γ : ℝ → M, γ 0 = x ∧ ∀ i, HasDerivAt (a.χ i ∘ γ) (e i x) 0

structure Test (k : CofactorKind) (f u : M → ℝ) (F U : M → E → ℂ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ 2 (f ∘ (a.chart i).param) (a.chart i).U
  change : ∀ i, (a.chart i).Transforms f u F U
  cutoff : a.Compatible k f

variable {a} {k : CofactorKind} {f u lap pairing : M → ℝ} {F U : M → E → ℂ}

/-- Transfer the pointwise calculation into every fixed chart, then
use the cofactor divergence and compactly supported integration. -/
theorem Test.green [BorelSpace M] [CompactSpace M] [IsFiniteMeasure μ]
    [BorelSpace V] [FiniteDimensional ℝ V] [IsAddHaarMeasure ν]
    (t : a.Test k f u F U)
    (obs : ∀ i, ContDiffOn ℝ 1 (u ∘ (a.chart i).param) (a.chart i).U)
    (h : ∀ x, Contractions (s x).X (s x).Y (k.field (s x).g (s x).g₀) (F x) (U x)
      (s x).x (s x).density (lap x) (pairing x))
    (cu : Continuous u) (cl : Continuous lap) (cp : Continuous pairing) :
    Green μ u lap pairing := by
  obtain ⟨e, ce, outside, err, curves⟩ := t.cutoff
  refine Green.of_open_charts (ν := ν) (dirs := fun i => dirs (a.chart i).X (a.chart i).Y)
    ?_ cu cl cp a.continuous ce a.one curves
  intro i
  refine (a.chart i).toOpenFlux (obs i) (t.smooth i) ?_ (outside i) (err i)
  intro y hy
  let m := (a.chart i).change y hy
  have test := t.change i y hy
  have localTest := h ((a.chart i).param y)
  cases k with
  | ordinary => exact Contractions.cofactor_change localTest m test m.density
  | mixed => exact Contractions.mixedCofactor_change localTest m test m.density

end PotentialAtlas
end Kahler
