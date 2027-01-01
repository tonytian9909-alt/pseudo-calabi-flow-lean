module

public import Kahler.CoverWeight
public import PCF.W1pEstimate.Evolution.CoverSlice
public import PCF.W1pEstimate.Static.CoverPressureTests

/-! # The spatial flux tests for the log-density on a complex cover

The third derivative of the log ratio is needed for the weighted
gradient, while the Laplacian of the pressure needs one derivative.
The weight can be chosen separately on each branch of the argument.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure
open Kahler MeasureTheory Static.Pressure Filter
open scoped Topology

variable {n : ℕ} {κ M : Type*} [MetricSpace M] [MeasurableSpace M]
  {a : ComplexCover (Fin n) κ M} {b u : a.Potential}
  {P φ : M → ℝ} {s : Slice M}

variable (v : (coverFrame b u P).Represents s)
  (dP : ∀ i, ContDiffOn ℝ 3 (P ∘ a.e i) (a.e i).source)
  (dF : ∀ i, ContDiffOn ℝ 3 (b.ratio u ∘ a.e i) (a.e i).source)

include v in
theorem coverFrame_density : s.F = b.ratio u := by
  exact v.density.trans (globalF_frame b u)

include v in
theorem coverFrame_weighted (δ : ℝ) (x : M) :
    (coverFrame b u P).U δ x =ᶠ[𝓝 0] u.pull b (s.u δ) x := by
  have hg : s.g = fun y => ((u.frame b y).normSq (u.frame b y).reverseLogDensity 0).re :=
    funext v.gradient
  unfold Slice.u
  rw [coverFrame_density v, hg]
  exact u.weighted_germ b δ (fun i => (b.smooth_ratio u i).of_le (by norm_num))
    (b.reverse_germ u) (b.reverse_germ u) x

variable [Fintype κ] [BorelSpace M] [CompactSpace M] (h : b.Represents u φ)
  (w : a.Partition) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

include dP dF in
theorem DensityFrame.Tests.of_cover (δ : ℝ) :
    (coverFrame b u P).Tests δ
      (SmallF.coverSlice b u ν (fun i => (dP i).of_le (by norm_num))).pressureSlice
      (Atlas.of_cover h w ν) := by
  let c := coverFrame b u P
  let dp₁ := fun i => (dP i).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  let s := (SmallF.coverSlice b u ν dp₁).pressureSlice
  have rep : c.Represents s := SmallF.coverSlice_represents b u ν dp₁
  have hp (x : M) : ContDiffAt ℝ 3 (c.P x) 0 := u.smooth_pull b (by norm_num) dP x
  have hf (x : M) : ContDiffAt ℝ 3 (c.F x) 0 :=
    (u.smooth_pull b (by norm_num) dF x).congr_of_eventuallyEq (b.reverse_germ u x)
  have hu (x : M) : ContDiffAt ℝ 2 (c.U δ x) 0 :=
    (c.s x).smooth_weightedNorm δ ((hf x).of_le (by norm_num)) (hf x)
  have gp (x : M) : c.P x =ᶠ[𝓝 0] u.pull b (globalP c.s c.P) x := by
    rw [show globalP c.s c.P = P from globalP_pull u b P]
    exact EventuallyEq.rfl
  have gf (x : M) : c.F x =ᶠ[𝓝 0] u.pull b s.F x := b.reverse_germ u x
  have gu := coverFrame_weighted rep δ
  have gd (x : M) : (c.s x).complexLap (c.P x) =ᶠ[𝓝 0] u.pull b c.D x :=
    u.lap_pull_germ b (fun i => (dP i).of_le (by norm_num)) x
  have h₂ (x : M) := (hf x).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  exact ⟨Atlas.of_cover_smooth h w ν (by norm_num) hp gp,
    Atlas.of_cover_smooth h w ν (by norm_num) hu gu,
    Atlas.of_cover_smooth h w ν (by norm_num) h₂ gf,
    Atlas.of_cover_transforms h w ν hu (fun x => (hu x).of_le (by norm_num)) gu gu,
    Atlas.of_cover_transforms h w ν (fun x => (hp x).of_le (by norm_num))
      (fun x => (hu x).of_le (by norm_num)) gp gu,
    Atlas.of_cover_transforms h w ν h₂ (fun x => (hf x).of_le (by norm_num)) gf gf,
    Atlas.of_cover_transforms h w ν h₂ (u.lap_pull_smooth b dP) gf gd⟩

end PCF.ContinuationEstimates.Pressure
