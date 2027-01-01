module

public import Kahler.CoverScalar
public import Kahler.CoverLaplacian

/-! # Derivatives of the Laplacian in weighted gradient tests -/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u : a.Potential) {p : M → ℝ}

theorem lap_pull_germ (hp : ∀ i, ContDiffOn ℝ 2 (p ∘ a.e i) (a.e i).source) (x : M) :
    (b.frame u x).complexLap (b.pull u p x) =ᶠ[𝓝 0]
      b.pull u (fun y => (b.frame u y).normalLap (b.pull u p y)) x := by
  simp_rw [b.frame_normalLap u hp]
  exact b.frame_complexLap u hp x

theorem lap_pull_smooth (hp : ∀ i, ContDiffOn ℝ 3 (p ∘ a.e i) (a.e i).source) (x : M) :
    ContDiffAt ℝ 1 ((b.frame u x).complexLap (b.pull u p x)) 0 := by
  have h : ∀ i, ContDiffOn ℝ (1+2) (p ∘ a.e i) (a.e i).source := by
    intro i
    exact (hp i).of_le (by norm_num)
  exact (b.smooth_pull u (by norm_num) (b.smooth_laplacian (by norm_num) h) x).congr_of_eventuallyEq
    (b.frame_complexLap u (fun i => (hp i).of_le (by norm_num)) x)

end Kahler.ComplexCover.Potential
