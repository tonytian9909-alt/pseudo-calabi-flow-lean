module

public import Kahler.Heat.HeatCoordinates
public import Kahler.Superposition

/-! # Smooth substitution with parameters and explicit time dependence

The graph of a path, together with a constant parameter, depends affinely
on the pair. Compactness of the time interval gives one neighbourhood
on which every point of the graph stays in the prescribed open set.
-/
@[expose] public section
noncomputable section
namespace Kahler.Superposition
open Parabolic Set Filter
open scoped Topology ContDiff

variable {A E F : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def timeGraph (t : ℝ) (p : A × TimePath t E) : TimePath t (A × ℝ × E) :=
  ⟨fun r => (p.1, r.val, p.2 r),
    continuous_const.prodMk (continuous_subtypeVal.prodMk p.2.continuous)⟩

theorem timeGraph_smooth (t : ℝ) :
    ContDiff ℝ ∞ (timeGraph t (A := A) (E := E)) := by
  let D : (A × TimePath t E) →ₗ[ℝ] TimePath t (A × ℝ × E) := {
    toFun p := ⟨fun r => (p.1, 0, p.2 r),
      continuous_const.prodMk (continuous_const.prodMk p.2.continuous)⟩
    map_add' := by intros; ext <;> simp
    map_smul' := by intros; ext <;> simp }
  have bound (p : A × TimePath t E) : ‖D p‖ ≤ 1 * ‖p‖ := by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg p)).mpr fun r => ?_
    change ‖(p.1, (0 : ℝ), p.2 r)‖ ≤ ‖p‖
    simp only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact max_le_max le_rfl (p.2.norm_coe_le_norm r)
  let L := D.mkContinuous 1 bound
  have eq : timeGraph t (A := A) (E := E) = fun p => L p + timeGraph t (0 : A × TimePath t E) := by
    funext p
    ext r <;> simp [L, D, timeGraph]
  rw [eq]
  exact L.contDiff.add contDiff_const

/-- Parameter-dependent substitution on the closed time interval. -/
def timeSubst (t : ℝ) (Φ : A × ℝ × E → F) (p : A × TimePath t E) : TimePath t F :=
  subst Φ (timeGraph t p)

variable {t : ℝ} {Φ : A × ℝ × E → F} {v : TimePath t E} {a : A}

theorem timeSubst_smooth (U : Set (A × ℝ × E)) (op : IsOpen U) (h : ContDiffOn ℝ ∞ Φ U)
    (into : ∀ r : Icc (0 : ℝ) t, (a, r.val, v r) ∈ U) :
    ContDiffAt ℝ ∞ (timeSubst t Φ) (a,v) :=
  (smoothAt op h (timeGraph t (a,v)) into).comp (a,v) (timeGraph_smooth t).contDiffAt

variable {U : Set (A × ℝ × E)}

theorem timeSubst_apply (h : ContDiffOn ℝ ∞ Φ U)
    (into : ∀ r : Icc (0 : ℝ) t, (a, r.val, v r) ∈ U) (s : Icc (0 : ℝ) t) :
    timeSubst t Φ (a,v) s = Φ (a, s.val, v s) :=
  subst_apply h.continuousOn (u := timeGraph t (a,v)) into s

theorem timeSubst_near (op : IsOpen U)
    (into : ∀ r : Icc (0 : ℝ) t, (a, r.val, v r) ∈ U) :
    ∀ᶠ p : A × TimePath t E in 𝓝 (a,v), ∀ r : Icc (0 : ℝ) t, (p.1, r.val, p.2 r) ∈ U :=
  (timeGraph_smooth (A := A) (E := E) t).continuous.continuousAt.preimage_mem_nhds
    (within op (timeGraph t (a,v)) into)

end Kahler.Superposition
