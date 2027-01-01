module

public import Kahler.MetricChristoffel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Change of coordinates for the Christoffel symbols

Differentiating the metric pullback gives two terms involving the
second derivative of the coordinate map. In the Koszul combination
only the pairing with the second derivative in the two input slots
survives. Surjectivity is used only to pass from pairings to vectors.
-/

@[expose] public section
namespace Kahler
open Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {B : E → E →L[ℝ] E →L[ℝ] ℝ} {C : F → F →L[ℝ] F →L[ℝ] ℝ} {f : E → F} {x : E}
  (df : ContDiffAt ℝ 2 f x) (db : DifferentiableAt ℝ B x)
  (dc : DifferentiableAt ℝ C (f x))
  (pull : ∀ᶠ y in 𝓝 x, ∀ v w, B y v w = C (f y) (fderiv ℝ f y v) (fderiv ℝ f y w))

include df db dc pull

/-- The chain rule for a field of bilinear forms on constant vectors. -/
theorem fderiv_metric_pullback (u v w : E) :
    fderiv ℝ B x u v w =
      fderiv ℝ C (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) (fderiv ℝ f x w) +
      C (f x) (fderiv ℝ (fderiv ℝ f) x u v) (fderiv ℝ f x w) +
      C (f x) (fderiv ℝ f x v) (fderiv ℝ (fderiv ℝ f) x u w) := by
  have d := df.differentiableAt (by norm_num)
  have d₂ := (df.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have D (a : E) := d₂.clm_apply (differentiableAt_const a)
  have eq : (fun y => B y v w) =ᶠ[𝓝 x]
      fun y => (C ∘ f) y (fderiv ℝ f y v) (fderiv ℝ f y w) :=
    pull.mono fun _ h => h v w
  have key := DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) u
  have c := dc.comp x d
  rw [fderiv_clm_apply (db.clm_apply (differentiableAt_const v)) (differentiableAt_const w),
    fderiv_clm_apply db (differentiableAt_const v),
    fderiv_clm_apply (c.clm_apply (D v)) (D w), fderiv_clm_apply c (D v),
    fderiv_clm_apply d₂ (differentiableAt_const v),
    fderiv_clm_apply d₂ (differentiableAt_const w), fderiv_comp x dc d] at key
  simpa [add_assoc, add_comm, add_left_comm] using key

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  (hb : IsMetricAt B x) (hc : IsMetricAt C (f x))

include hb hc

/-- The paired identity holds also for the induced metric of an immersion. -/
theorem christoffel_pullback_pair (u v w : E) :
    B x w (christoffel B x u v) =
      C (f x) (fderiv ℝ f x w) (fderiv ℝ (fderiv ℝ f) x u v +
        christoffel C (f x) (fderiv ℝ f x u) (fderiv ℝ f x v)) := by
  have D := fderiv_metric_pullback df db dc pull
  have symm := df.isSymmSndFDerivAt (by simp)
  rw [christoffel_pair hb.2, map_add, christoffel_pair hc.2, D, D, D,
    symm v u, symm w u, symm w v, hc.1 _ (fderiv ℝ f x w), hc.1 _ (fderiv ℝ f x v)]
  ring

theorem christoffel_pullback (onto : Function.Surjective (fderiv ℝ f x)) (u v : E) :
    fderiv ℝ f x (christoffel B x u v) =
      fderiv ℝ (fderiv ℝ f) x u v +
      christoffel C (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  apply hc.eq_of_pair
  intro z
  obtain ⟨w,rfl⟩ := onto z
  rw [← pull.self_of_nhds]
  exact christoffel_pullback_pair df db dc pull hb hc u v w

end Kahler
