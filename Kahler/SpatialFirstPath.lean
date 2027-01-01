module

public import Kahler.HolderSpaces.LittleHolder
public import Kahler.Parabolic.SpatialDifferenceQuotient
import Kahler.HolderSpaces.LittleBounds

/-! # Uniform first-order spatial estimates along a little Hölder path

The path records ambient derivatives on the entire compact set. Differentiability
is a separate hypothesis because `fderiv` is defined even where it fails.
-/
@[expose] public section
namespace Kahler.Little
open Metric

variable {T E : Type*} [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]

def FirstPath (α : ℝ) (K : Set E) (f : T → E → ℝ) : Prop :=
  ∃ (u : T → Space α ↥K ℝ) (g : T → Space α ↥K (E →L[ℝ] ℝ)),
    Continuous u ∧ Continuous g ∧ ∀ (t : T) (x : K),
      ev x (u t) = f t x ∧ ev x (g t) = fderiv ℝ (f t) x

namespace FirstPath
variable {α : ℝ} {K : Set E} [CompactSpace ↥K] {f : T → E → ℝ}

theorem continuous (h : FirstPath α K f) :
    Continuous (fun z : T × ↥K => f z.1 z.2) := by
  obtain ⟨u, _, cu, _, eq⟩ := h
  exact (continuous_iff.mp cu).1.congr fun z => (eq z.1 z.2).1

theorem continuous_fderiv (h : FirstPath α K f) :
    Continuous (fun z : T × ↥K => fderiv ℝ (f z.1) z.2) := by
  obtain ⟨_, g, _, cg, eq⟩ := h
  exact (continuous_iff.mp cg).1.congr fun z => (eq z.1 z.2).2

variable [CompactSpace T]

/-- One constant controls all parameters and all directions of norm at most one. -/
theorem spatial_bound (h : FirstPath α K f)
    (reg : ∀ t, ∀ x ∈ K, DifferentiableAt ℝ (f t) x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Spatial.Bound α K C 1 (f t) := by
  obtain ⟨u, g, cu, cg, eq⟩ := h
  let w : C(T, Space α ↥K ℝ × Space α ↥K (E →L[ℝ] ℝ)) := ⟨_, cu.prodMk cg⟩
  refine ⟨‖w‖, norm_nonneg w, fun t => ?_⟩
  have value := (norm_le_iff_bounds (u t) (norm_nonneg w)).mp
    ((norm_fst_le (w t)).trans (w.norm_coe_le_norm t))
  have deriv := (norm_le_iff_bounds (g t) (norm_nonneg w)).mp
    ((norm_snd_le (w t)).trans (w.norm_coe_le_norm t))
  refine ⟨⟨?_, ?_⟩, fun v hv => ⟨fun x => fderiv ℝ (f t) x v,
    fun x hx => (reg t x hx).hasFDerivAt.hasLineDerivAt v, ?_⟩⟩
  · intro x hx
    simpa only [(eq t _).1, Real.norm_eq_abs] using value.1 ⟨x,hx⟩
  · intro x hx y hy
    simpa only [(eq t _).1, Real.norm_eq_abs, Subtype.dist_eq, dist_eq_norm] using
      value.2 ⟨x,hx⟩ ⟨y,hy⟩
  have contract (L : E →L[ℝ] ℝ) : ‖L v‖ ≤ ‖L‖ :=
    (L.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  change Spatial.Zero _ _ _ _
  constructor
  · intro x hx
    simpa only [(eq t _).2, Real.norm_eq_abs] using (contract _).trans (deriv.1 ⟨x,hx⟩)
  · intro x hx y hy
    simpa only [(eq t _).2, Real.norm_eq_abs, Subtype.dist_eq, dist_eq_norm,
      sub_apply] using (contract _).trans (deriv.2 ⟨x,hx⟩ ⟨y,hy⟩)

/-- All signed displacements whose segments stay in the compact set are allowed. -/
theorem quotient_of_fits (h : FirstPath α K f)
    (reg : ∀ t, ∀ x ∈ K, DifferentiableAt ℝ (f t) x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ∀ v : E, ‖v‖ ≤ 1 → ∀ ρ : ℝ, ρ ≠ 0 →
      ∀ V : Set E, (∀ x ∈ V, Spatial.Fits K x v ρ) →
        Spatial.Zero α V (Spatial.quotient (f t) v ρ) C := by
  obtain ⟨C, hC, bound⟩ := h.spatial_bound reg
  exact ⟨C, hC, fun t _ hv _ hρ _ fits => (bound t).quotient_zero hv fits hρ⟩

theorem quotient (h : FirstPath α K f)
    (reg : ∀ t, ∀ x ∈ K, DifferentiableAt ℝ (f t) x)
    {c : E} {R : ℝ} (inside : ball c R ⊆ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ∀ v : E, ‖v‖ ≤ 1 → ∀ ρ : ℝ, ρ ≠ 0 →
      ∀ r : ℝ, r + |ρ| ≤ R → Spatial.Zero α (ball c r) (Spatial.quotient (f t) v ρ) C := by
  obtain ⟨C, hC, bound⟩ := h.quotient_of_fits reg
  refine ⟨C, hC, fun t v hv ρ hρ r room => bound t v hv ρ hρ _ ?_⟩
  intro x hx s hs
  apply inside
  rw [mem_ball, dist_eq_norm] at hx
  rw [mem_ball, dist_eq_norm, add_sub_right_comm]
  refine (norm_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le hx ?_).trans_le room)
  rw [norm_smul, Real.norm_of_nonneg hs.1]
  refine (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hv

end FirstPath
end Kahler.Little
