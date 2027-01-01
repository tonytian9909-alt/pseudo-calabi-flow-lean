module

public import Kahler.PotentialCharts
public import Kahler.NormalFlux
import Mathlib.Tactic.Ring

/-! # Green identities in moving normal frames

The pressure calculation uses the normal member g₀ as the moving metric.
Only one local potential is needed. The atlas and cutoff construction
serve the ordinary fluxes and the mixed gradient flux, whose density
has nonzero row divergence.
-/
@[expose] public section
noncomputable section

namespace PCF.ContinuationEstimates.Static.Pressure
open Kahler ComplexHessian MatrixCalculus RealFlux PotentialChart MeasureTheory Measure Set
open scoped Matrix.Norms.Operator ComplexConjugate Topology

variable {ι M E V κ : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [MeasurableSpace M] [TopologicalSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {μ : Measure M} {ν : Measure V} {s : M → NormalPair ι E} {χ : M → ℝ}

/-- Coordinates are fixed on the whole open domain. Only the source
frame of the pointwise change of basis is normal. -/
structure Chart (μ : Measure M) (ν : Measure V) (s : M → NormalPair ι E) (χ : M → ℝ) where
  U : Set V
  isOpen : IsOpen U
  region : Set M
  param : V → M
  cont : ContinuousOn param U
  X : ι → V
  Y : ι → V
  moving : V → ℝ
  smooth : ContDiffOn ℝ 3 moving U
  change : ∀ y ∈ U, let a := s (param y)
    MetricChange (a.g₀ a.x) 0 (gram X Y (complexify moving) y) 0
  volume : μ.restrict region = ((ν.restrict U).withDensity fun y =>
    ENNReal.ofReal (gram X Y (complexify moving) y).det.re).map param
  outside : ∀ x ∉ region, χ x = 0
  cutoff : ContDiffOn ℝ 1 (χ ∘ param) U
  compact : HasCompactSupport (U.indicator (χ ∘ param))
  interior : tsupport (U.indicator (χ ∘ param)) ⊆ U

namespace Chart
variable (c : Chart μ ν s χ)

def g := gram c.X c.Y (complexify c.moving)
def density (y : V) := (c.g y).det.re
def pull (f : M → ℝ) := complexify (f ∘ c.param)

theorem unit (y : V) (hy : y ∈ c.U) : IsUnit (c.g y).det := by
  apply (c.change y hy).target_unit
  simp [NormalPair.g₀, (s (c.param y)).base]

theorem density_eq (y : V) (hy : y ∈ c.U) : c.density y = ‖(c.change y hy).A.det‖^2 * 1 := by
  have h : c.density y = ‖(c.change y hy).A.det‖^2 *
      ((s (c.param y)).g₀ (s (c.param y)).x).det.re := (c.change y hy).density
  simpa [NormalPair.g₀, (s (c.param y)).base] using h

theorem positive (y : V) (hy : y ∈ c.U) : 0 < c.density y := by
  rw [c.density_eq y hy, mul_one]
  exact sq_pos_of_pos (norm_pos_iff.mpr (c.change y hy).unit.ne_zero)

theorem smooth_g (y : V) (hy : y ∈ c.U) : ContDiffAt ℝ 1 c.g y :=
  contDiff_gram _ _ ((smooth_complexify c.smooth).contDiffAt (c.isOpen.mem_nhds hy)) (by norm_num)

theorem measurable [BorelSpace V] : AEMeasurable c.density (ν.restrict c.U) := by
  have h : ContinuousOn c.density c.U := fun y hy =>
    (contDiffAt_det (c.smooth_g y hy)).continuousAt.re.continuousWithinAt
  exact h.aemeasurable c.isOpen.measurableSet

theorem densityOn : DensityOn c.X c.Y (cofactor c.g) c.U :=
  DensityOn.of_cofactor c.X c.Y c.isOpen (smooth_complexify c.smooth) c.unit

def Transforms (f u : M → ℝ) (F U : M → E → ℂ) : Prop :=
  ∀ y, ∀ hy : y ∈ c.U, let x := c.param y
    TestChange (c.change y hy).A (s x).X (s x).Y (F x) (U x) (s x).x
      c.X c.Y (c.pull f) (c.pull u) y

theorem contractions {f u : M → ℝ} {F U : M → E → ℂ} (h : c.Transforms f u F U)
    (y : V) (hy : y ∈ c.U) (hf : DifferentiableAt ℝ (F (c.param y)) (s (c.param y)).x)
    (hr : ∀ᶠ z in 𝓝 (s (c.param y)).x, conj (F (c.param y) z) = F (c.param y) z) :
    let x := c.param y
    Contractions c.X c.Y (cofactor c.g) (c.pull f) (c.pull u) y (c.density y)
      ((s x).normalLap (F x)) ((s x).normalPairing (U x) (F x)) :=
  (NormalPair.base_contractions _ _ hf hr).cofactor_change (c.change y hy) (h y hy) (c.density_eq y hy)

end Chart

variable [Fintype κ]

structure Atlas (κ : Type*) [Fintype κ] (μ : Measure M) (ν : Measure V)
    (s : M → NormalPair ι E) where
  χ : κ → M → ℝ
  chart : ∀ i, Chart μ ν s (χ i)
  continuous : ∀ i, Continuous (χ i)
  one : ∀ x, ∑ i, χ i x = 1

namespace Atlas

/-- Compatibility of cutoff derivatives on overlaps. The same curve
at x differentiates every member of the partition for this flux. -/
def Compatible (a : Atlas κ μ ν s) (C : κ → V → Matrix ι ι ℂ) (f b : M → ℝ) : Prop :=
  ∃ e : κ → M → ℝ, (∀ i, Continuous (e i)) ∧
    (∀ i x, x ∉ (a.chart i).region → e i x = 0) ∧
    (∀ i y, y ∈ (a.chart i).U → let c := a.chart i
      b (c.param y) * pair c.X c.Y (C i) (c.pull f) (a.χ i ∘ c.param) y =
        c.density y * e i (c.param y)) ∧
    ∀ x, ∃ γ : ℝ → M, γ 0 = x ∧ ∀ i, HasDerivAt (a.χ i ∘ γ) (e i x) 0

variable [BorelSpace M] [CompactSpace M] [IsFiniteMeasure μ]
  [BorelSpace V] [FiniteDimensional ℝ V] [IsAddHaarMeasure ν]
  {a : Atlas κ μ ν s} {C : κ → V → Matrix ι ι ℂ} {f b u lap pairing : M → ℝ}

theorem Compatible.green (h : a.Compatible C f b)
    (obs : ∀ i, ContDiffOn ℝ 1 (u ∘ (a.chart i).param) (a.chart i).U)
    (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ (a.chart i).param) (a.chart i).U)
    (hb : ∀ i, ContDiffOn ℝ 1 (b ∘ (a.chart i).param) (a.chart i).U)
    (hc : ∀ i, ContDiffOn ℝ 1 (C i) (a.chart i).U)
    (div : ∀ i y, y ∈ (a.chart i).U → let c := a.chart i
      (∑ k, fderiv ℝ ((b ∘ c.param) * components (coeff c.X c.Y (C i) (c.pull f)) k) y
        (dirs c.X c.Y k)) = c.density y * lap (c.param y))
    (along : ∀ i y, y ∈ (a.chart i).U → let c := a.chart i
      b (c.param y) * pair c.X c.Y (C i) (c.pull f) (u ∘ c.param) y =
        c.density y * pairing (c.param y))
    (cu : Continuous u) (cl : Continuous lap) (cp : Continuous pairing) :
    Green μ u lap pairing := by
  obtain ⟨e, ce, outside, err, curves⟩ := h
  refine Green.of_open_charts (ν := ν) (dirs := fun i => dirs (a.chart i).X (a.chart i).Y)
    ?_ cu cl cp a.continuous ce a.one curves
  intro i
  let c := a.chart i
  refine {
    U := c.U
    isOpen := c.isOpen
    region := c.region
    param := c.param
    cont := c.cont
    ρ := c.density
    meas := c.measurable
    nonneg := fun y hy => (c.positive y hy).le
    volume := c.volume
    outside := fun x hx => ⟨c.outside x hx, outside i x hx⟩
    cutoff := c.cutoff
    compact := c.compact
    interior := c.interior
    observable := obs i
    V := fun k => (b ∘ c.param) * components (coeff c.X c.Y (C i) (c.pull f)) k
    smooth := ?_
    divergence := div i
    along := ?_
    error := ?_ }
  · intro k
    refine c.isOpen.contDiffOn_iff.mpr fun y hy => ?_
    have hn := c.isOpen.mem_nhds hy
    exact ((hb i).contDiffAt hn).mul (components_smooth_at
      (coeff_smooth_at c.X c.Y ((hc i).contDiffAt hn)
        ((smooth_complexify (hf i)).contDiffAt hn)) k)
  · intro y hy
    exact (along_weighted c.X c.Y (((obs i).contDiffAt (c.isOpen.mem_nhds hy)).differentiableAt
      one_ne_zero) (C i) (c.pull f) (b ∘ c.param)).trans (along i y hy)
  · intro y hy
    exact (along_weighted c.X c.Y ((c.cutoff.contDiffAt (c.isOpen.mem_nhds hy)).differentiableAt
      one_ne_zero) (C i) (c.pull f) (b ∘ c.param)).trans (err i y hy)

/-- Both the ΔU and ΔF tests use this ordinary cofactor identity. -/
theorem Compatible.ordinary {F U : M → E → ℂ}
    (h : a.Compatible (fun i => cofactor (a.chart i).g) f (fun _ => 1))
    (obs : ∀ i, ContDiffOn ℝ 1 (u ∘ (a.chart i).param) (a.chart i).U)
    (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ (a.chart i).param) (a.chart i).U)
    (tr : ∀ i, (a.chart i).Transforms f u F U)
    (dh : ∀ x, DifferentiableAt ℝ (F x) (s x).x)
    (rh : ∀ x, ∀ᶠ z in 𝓝 (s x).x, conj (F x z) = F x z)
    (cu : Continuous u) (cl : Continuous (fun x => (s x).normalLap (F x)))
    (cp : Continuous (fun x => (s x).normalPairing (U x) (F x))) :
    Green μ u (fun x => (s x).normalLap (F x)) (fun x => (s x).normalPairing (U x) (F x)) := by
  refine h.green obs hf (fun _ => contDiffOn_const)
    (fun i => (a.chart i).densityOn.smooth) ?_ ?_ cu cl cp
  · intro i y hy c
    have hh := c.contractions (tr i) y hy (dh _) (rh _)
    have he : (fun _ : M => (1:ℝ)) ∘ c.param = 1 := rfl
    simp only [he, one_mul]
    have hn := c.isOpen.mem_nhds hy
    exact (divergence_hessian_at c.X c.Y (c.densityOn.smooth.contDiffAt hn)
      ((smooth_complexify (hf i)).contDiffAt hn) (c.densityOn.zero y hy)).trans hh.hessian
  · intro i y hy c
    rw [one_mul]
    exact (c.contractions (tr i) y hy (dh _) (rh _)).real_pair Filter.EventuallyEq.rfl

end Atlas
end PCF.ContinuationEstimates.Static.Pressure
