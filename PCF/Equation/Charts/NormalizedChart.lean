module

public import PCF.Equation.Charts.CoverChart
public import Kahler.ChartMetric
public import Kahler.CoverPartition

/-! # The smooth energy slice in the canonical Hölder coordinates

States are scalar functions. The auxiliary local representatives do
not enter the equality of states. The Haar measure used to fix the
additive constant is also the one used in the energy identity.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.NormalizedChart
open Kahler MeasureTheory
open scoped ContDiff

variable {X κ : Type*} {n : ℕ} [Fintype κ]

section States
variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover (Fin n) κ X} (b : a.Potential)
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

def potentials : Set (X → ℝ) :=
  {φ | a.SmoothScalar φ ∧ ∃ u, b.Represents u φ ∧ b.aubinMabuchi ν u φ = 0}

abbrev State := ↥(potentials b ν)

def origin : State b ν :=
  ⟨0,fun _ => contDiffOn_const,b,b.represents_self,by
    simp [ComplexCover.Potential.aubinMabuchi, ComplexCover.Potential.segmentMean]⟩

instance : Nonempty (State b ν) := ⟨origin b ν⟩

end States

section Metric
variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover (Fin n) κ X} (b : a.Potential)
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

section Shift
variable {b} [CompactSpace X] [Nonempty X] (w : a.Partition) {φ : X → ℝ} {u : a.Potential}

def normalize (s : a.SmoothScalar φ) (p : b.Represents u φ) : State b ν :=
  let d := b.aubinMabuchi ν u φ
  ⟨fun x => φ x - d, fun i => (s i).sub contDiffOn_const, u.shift d, p.shift d,
    (p.aubinMabuchi_shift w ν d).trans (sub_self d)⟩

include w in
theorem unique_shift (p : b.Represents u φ) (k : ℝ)
    (hk : b.aubinMabuchi ν (u.shift k) (fun x => φ x - k) = 0) :
    k = b.aubinMabuchi ν u φ := by
  rw [p.aubinMabuchi_shift w ν] at hk
  exact (sub_eq_zero.mp hk).symm

end Shift

def family : ContinuationEstimates.CoverFamily a (State b ν) where
  b := b
  φ := Subtype.val
  u h := h.property.2.choose
  represents h := h.property.2.choose_spec.1

theorem normalized (h : State b ν) :
    b.aubinMabuchi ν ((family b ν).u h) ((family b ν).φ h) = 0 :=
  h.property.2.choose_spec.2

theorem smooth (hb : b.Smooth) (h : State b ν) : ((family b ν).u h).Smooth :=
  hb.of_represents ((family b ν).represents h) h.property.1

variable [CompactSpace X] [Nonempty X] {β : ℝ}

def chart (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
    (pos : 0 < β) (lt : β < 1) :
    CoverChart (State b ν) a (a.cutoffs.inclusion β) where
  family := family b ν
  dim := hn
  background := b.regularLogVolume_of_six fun i => (hb i).of_le (by simp)
  complete := by
    rintro φ s ⟨u,p⟩
    exact ⟨normalize ν a.cutoffs s p, b.aubinMabuchi ν u φ, rfl⟩
  faithful := Subtype.val_injective
  distance := hd
  lower := Little.Realization.canonical X pos lt
  coordinates := ComplexCover.Coordinates.canonical a.cutoffs pos lt

end Metric

/-- The metric is built from the background Kähler potential. -/
def intrinsic [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {a : ComplexCover (Fin n) κ X} (b : a.Potential)
    (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] (hb : b.Smooth) (hn : 0 < n)
    {β : ℝ} (pos : 0 < β) (lt : β < 1) :
    letI := b.chartMetric
    CoverChart (State b ν) a (a.cutoffs.inclusion β) :=
  letI := b.chartMetric
  chart b ν b.chartMetric_background hb hn pos lt

end PCF.Flow.NormalizedChart
