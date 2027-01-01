module

public import Kahler.MetricGradientRegular
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Christoffel symbols in a real coordinate space

The Koszul formula on constant vector fields gives a covector in its
last argument. The metric raises that index in the second slot. For
regularity only invertibility at the point of evaluation is needed.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def flipForm (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (E →L[ℝ] E →L[ℝ] F) →L[ℝ] (E →L[ℝ] E →L[ℝ] F) :=
  (ContinuousLinearMap.flipₗᵢ ℝ E E F).toContinuousLinearEquiv.toContinuousLinearMap

def christoffel (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : E →L[ℝ] E →L[ℝ] E :=
  letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let D := fderiv ℝ B x
  let K := (2 : ℝ)⁻¹ • (D + D.flip - (flipForm E ℝ).comp D.flip)
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (B x).flip.inverse).comp K

variable {B B' : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}

theorem christoffel_congr (e : B =ᶠ[𝓝 x] B') : christoffel B x = christoffel B' x := by
  simp only [christoffel, e.eq_of_nhds, e.fderiv_eq]

variable [FiniteDimensional ℝ E]

theorem christoffel_pair (pos : ∀ v : E, v ≠ 0 → 0 < B x v v) (u v w : E) :
    B x w (christoffel B x u v) =
      (fderiv ℝ B x u v w + fderiv ℝ B x v u w - fderiv ℝ B x w u v) / 2 := by
  have inv (L : E →L[ℝ] ℝ) : B x w ((B x).flip.inverse L) = L w := by
    rw [← metricGradient_eq_inverse pos]
    exact metricGradient_apply pos L w
  simp only [christoffel, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, inv]
  rw [div_eq_inv_mul]
  rfl

/-- Inverting the metric is smooth at a positive form. The only lost
derivative is the one taken in the Koszul formula. -/
theorem contDiffAt_christoffel {n : WithTop ℕ∞} (pos : ∀ v : E, v ≠ 0 → 0 < B x v v)
    (d : ContDiffAt ℝ (n+1) B x) : ContDiffAt ℝ n (christoffel B) x := by
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  have df : ContDiffAt ℝ n (fun y => (B y).flip) x :=
    (flipForm E ℝ).contDiff.contDiffAt.comp x (d.of_le le_self_add)
  have di := (metricFlip_invertible pos).contDiffAt_map_inverse.comp x df
  have dr := (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E).contDiff.contDiffAt.comp x di
  have db := d.fderiv_right (m := n) le_rfl
  have df' := (flipForm E (E →L[ℝ] ℝ)).contDiff.contDiffAt.comp x db
  have dc := (contDiffAt_const (c := flipForm E ℝ)).clm_comp df'
  exact dr.clm_comp (((db.add df').sub dc).const_smul (2 : ℝ)⁻¹)

theorem differentiableAt_christoffel
    (pos : ∀ᶠ y in 𝓝 x, ∀ v : E, v ≠ 0 → 0 < B y v v)
    (d : ContDiffAt ℝ 2 B x) : DifferentiableAt ℝ (christoffel B) x :=
  (contDiffAt_christoffel (n := 1) pos.self_of_nhds (d.of_le (by norm_num))).differentiableAt
    one_ne_zero

end Kahler
