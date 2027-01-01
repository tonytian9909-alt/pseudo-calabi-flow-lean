module

public import Kahler.RechartConnection
public import Kahler.Covariant.CovariantSobolev
import Kahler.RechartHeat
import Kahler.TensorPullback

/-! # Exact invariance of scalar covariant derivatives under reparametrization

The two chart families may use unrelated indices and frames.
Both the integral and the pointwise norm are preserved.
-/
@[expose] public section
namespace Kahler.ComplexCover.Rechart
open Kahler.Covariant
open scoped ContDiff

variable {ι κ X J : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (r : a.Rechart J) {b : a.Potential} {φ : X → ℝ}
local notation "W" => (ι → ℂ)

theorem scalarJetNorm (hb : b.Smooth) (sf : a.SmoothScalar φ) (k : ℕ) :
    (r.pull b).scalarJetNorm φ k = b.scalarJetNorm φ k := by
  funext x
  let i := r.atlas.index x
  let y := r.atlas.point x
  have hy : y ∈ (r.atlas.e i).source := r.atlas.point_mem x
  obtain ⟨e,he⟩ := (r.pull b).exists_frame hy
  have hf : IsFrame (b.realChart (r.old i) (r.change i y))
      (fderiv ℝ (r.change i) y ∘ e) :=
    fun j l => (r.realChart b hy (e j) (e l)).symm.trans (he j l)
  rw [← r.atlas.point_eq x, Potential.scalarJetNorm_chart (r.pull_smooth hb) (r.smooth sf) hy he,
    r.apply, Potential.scalarJetNorm_chart hb sf (r.mem hy) hf]
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro p _
  refine congrArg (· ^ 2) ?_
  exact iterated_pullback (f := r.change i)
    (Γ := Kahler.christoffel ((r.pull b).realChart i))
    (S := r.atlas.scalarField φ i)
    (((r.hol i).restrict_scalars ℝ).contDiffAt.of_le (by simp))
    (contDiffAt_christoffel (b.realChart_metric (r.mem hy)).2
      ((hb.realChart_at (r.mem hy)).of_le (by simp)))
    ((scalarField_smooth sf _).contDiffAt ((a.e _).open_source.mem_nhds (r.mem hy)))
    (Filter.Eventually.of_forall fun _ _ => rfl)
    (((r.atlas.e i).open_source.eventually_mem hy).mono fun _ hz => r.christoffel b hz)
    k (e ∘ p)

theorem covariantSobolev [Fintype κ] [Fintype J] [MeasurableSpace X] [BorelSpace X]
    (hb : b.Smooth) (sf : a.SmoothScalar φ) (k : ℕ) (q : ℝ) :
    (r.pull b).covariantSobolev k q φ = b.covariantSobolev k q φ := by
  simp only [Potential.covariantSobolev, r.riemannianVolume, r.scalarJetNorm hb sf]

end Kahler.ComplexCover.Rechart
