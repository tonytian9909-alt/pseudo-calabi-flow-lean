module

public import Kahler.CoverWeight
public import PCF.W1pEstimate.Static.CoverPressure

/-! # Static pressure tests from a pair of potentials

In the moving-normal frame the Laplacian of P uses u and the
log-volume ratio is log det u − log det b. The four tests share the
same point charts and partition. No pressure equation, bound on K,
or evolution hypothesis is used here.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure
open Kahler MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u : a.Potential} {P Z : M → ℝ}

theorem globalP_pull (u b : a.Potential) (P : M → ℝ) :
    globalP (u.frame b) (u.pull b P) = P := by
  funext x
  change (u.pull b P x 0).re = P x
  rw [u.pull_center, Complex.ofReal_re]

theorem globalF_frame (b u : a.Potential) : globalF (u.frame b) = b.ratio u := by
  funext x
  change ((u.frame b x).reverseLogDensity 0).re = _
  rw [b.reverse_eq, Complex.ofReal_re]

/-- The local weighted gradient norm agrees with the global test on a neighbourhood. -/
theorem localU_pull (u b : a.Potential) (K : ℝ) (Z : M → ℝ)
    (hp : ∀ i, ContDiffOn ℝ 1 (P ∘ a.e i) (a.e i).source) (x : M) :
    localU (u.frame b) (u.pull b P) (u.pull b Z) K x =ᶠ[𝓝 0]
      u.pull b (fields (u.frame b) (u.pull b P) (u.pull b Z) K).U x := by
  change _ =ᶠ[𝓝 0] u.pull b (weighted K (globalP (u.frame b) (u.pull b Z))
    (fun y => ((u.frame b y).normSq (u.pull b P y) 0).re)) x
  rw [globalP_pull]
  exact u.weighted_germ b K (z := Z) (P := u.pull b P) (Z := u.pull b Z) hp
    (fun _ => EventuallyEq.rfl) (fun _ => EventuallyEq.rfl) x

namespace Atlas.Tests

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {φ : M → ℝ} (h : b.Represents u φ) (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem of_cover
    (hp : ∀ i, ContDiffOn ℝ 3 (P ∘ a.e i) (a.e i).source)
    (hz : ∀ i, ContDiffOn ℝ 2 (Z ∘ a.e i) (a.e i).source) (K : ℝ) :
    (Atlas.of_cover h w ν).Tests (u.pull b P) (u.pull b Z) K := by
  let s := u.frame b
  let p := u.pull b P
  let z := u.pull b Z
  let t := fields s p z K
  have hp₂ (i : κ) : ContDiffOn ℝ 2 (P ∘ a.e i) (a.e i).source := (hp i).of_le (by norm_num)
  have dp := u.smooth_pull b (by norm_num) hp
  have dz := u.smooth_pull b (by norm_num) hz
  have du (x : M) : ContDiffAt ℝ 2 (localU s p z K x) 0 :=
    (s x).smooth_weightedNorm K (dz x) (dp x)
  have gu (x : M) : localU s p z K x =ᶠ[𝓝 0] u.pull b t.U x :=
    localU_pull u b K Z (fun i => (hp i).of_le (by norm_num)) x
  have gd (x : M) : (s x).complexLap (p x) =ᶠ[𝓝 0] u.pull b t.D x :=
    u.lap_pull_germ b hp₂ x
  have gp : globalP s p = P := globalP_pull u b P
  have gz : t.Z = Z := globalP_pull u b Z
  have gf : globalF s = b.ratio u := globalF_frame b u
  refine (of_cover_cutoffs h w ν).tests (P := p) (Z := z) (K := K)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun x => (dp x).differentiableAt (by norm_num))
    (fun _ => Eventually.of_forall fun _ => Complex.conj_ofReal _)
  · rw [gp]
    exact hp
  · rw [gz]
    exact fun i => (hz i).of_le (by norm_num)
  · exact of_cover_smooth h w ν (by norm_num) du gu
  · rw [gf]
    exact b.smooth_ratio u
  · exact of_cover_transforms h w ν du (fun x => (du x).of_le (by norm_num)) gu gu
  · rw [gp, gz]
    exact of_cover_transforms h w ν (fun x => (dp x).of_le (by norm_num))
      (fun x => (dz x).of_le (by norm_num)) (fun _ => EventuallyEq.rfl) (fun _ => EventuallyEq.rfl)
  · rw [gp]
    exact of_cover_transforms h w ν (fun x => (dp x).of_le (by norm_num)) (u.lap_pull_smooth b hp)
      (fun _ => EventuallyEq.rfl) gd
  · rw [gf]
    exact of_cover_transforms h w ν (fun x => (s x).smooth_reverseLogDensity)
      (fun x => (du x).of_le (by norm_num)) (b.reverse_germ u) gu

/-- The bounded pressure branch takes Z = P. -/
theorem of_cover_self (hp : ∀ i, ContDiffOn ℝ 3 (P ∘ a.e i) (a.e i).source) (K : ℝ) :
    (Atlas.of_cover h w ν).Tests (u.pull b P) (u.pull b P) K :=
  of_cover h w ν hp (fun i => (hp i).of_le (by norm_num)) K

/-- In the approximation branch only two derivatives of the probe are needed. -/
theorem of_cover_sub {v : M → ℝ}
    (hp : ∀ i, ContDiffOn ℝ 3 (P ∘ a.e i) (a.e i).source)
    (hv : ∀ i, ContDiffOn ℝ 2 (v ∘ a.e i) (a.e i).source) (K : ℝ) :
    (Atlas.of_cover h w ν).Tests (u.pull b P) (u.pull b P - u.pull b v) K := by
  have he : u.pull b P - u.pull b v = u.pull b (P - v) := by
    funext x y
    exact (Complex.ofReal_sub _ _).symm
  rw [he]
  exact of_cover h w ν (Z := P - v) hp (fun i => ((hp i).of_le (by norm_num)).sub (hv i)) K

end Atlas.Tests
end PCF.ContinuationEstimates.Static.Pressure
