module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Kahler.HolderSpaces.JetFamilyAt

/-! # Uniform spatial derivative bounds near a parameter

Joint regularity is assumed only at the fixed parameter and time on
a compact spatial set. Each finite order gives its own neighborhood
of the parameter. No compactness of parameter balls is needed.
-/
@[expose] public section
namespace Kahler
open Filter Function
open scoped Topology ContDiff

variable {E W B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {x : E} {y : W} {D : Set W} {t : ℝ}

/-- Differentiating a field in the spatial variables uses one degree of
joint regularity per derivative. -/
theorem Little.spatial_iteratedFDeriv {f : E → W → B} {m n : WithTop ℕ∞} {j : ℕ}
    (h : ContDiffAt ℝ n (uncurry f) (x,y)) (le : m + j ≤ n) :
    ContDiffAt ℝ m (fun p : E × W => iteratedFDeriv ℝ j (f p.1) p.2) (x,y) := by
  induction j generalizing m with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ W B
    exact e.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp (x,y)
      (h.of_le (by simpa using le))
  | succ j ih =>
    have step := ih (m := m+1) (by
      rw [add_right_comm, add_assoc, ← Nat.cast_succ]
      exact le)
    have d := spatial_fderiv (f := fun z => iteratedFDeriv ℝ j (f z)) (m := m) step le_rfl
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => W) B
    exact e.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp (x,y) d

/-- A common bound for the spatial derivatives through order k on D,
valid for every parameter sufficiently close to x. -/
theorem spatial_interior_bounds (f : E → W → B) (hd : IsCompact D) (k : ℕ)
    (reg : ∀ y ∈ D, ContDiffAt ℝ k (uncurry f) (x,y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 x, ∀ y ∈ D, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (f z) y‖ ≤ C := by
  have all : ∀ᶠ p in ((atTop : Filter ℝ) ×ˢ 𝓝 x) ×ˢ 𝓝ˢ D, ∀ j : Fin (k+1),
      ‖iteratedFDeriv ℝ j.val (f p.1.2) p.2‖ ≤ p.1.1 := by
    apply hd.mem_prod_nhdsSet_of_forall
    intro y hy
    have proj : Tendsto (fun p : (ℝ × E) × W => (p.1.2,p.2))
        (((atTop : Filter ℝ) ×ˢ 𝓝 x) ×ˢ 𝓝 y) (𝓝 (x,y)) := by
      rw [nhds_prod_eq]
      exact tendsto_fst.snd.prodMk tendsto_snd
    refine eventually_all.mpr fun j => ?_
    have hj : (0 : WithTop ℕ∞) + j.val ≤ k := by
      rw [zero_add]
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
    have ct := (Little.spatial_iteratedFDeriv (reg y hy) hj).continuousAt.norm
    obtain ⟨C,hC⟩ := exists_gt ‖iteratedFDeriv ℝ j.val (f x) y‖
    filter_upwards [proj.eventually (ct.eventually (gt_mem_nhds hC)),
      tendsto_fst.fst.eventually (eventually_ge_atTop C)] with p hp hCp
    exact hp.le.trans hCp
  obtain ⟨C,hC,h⟩ := ((eventually_ge_atTop 0).and all.curry.curry).exists
  exact ⟨C,hC,h.mono fun _ cap y hy j hj => cap.self_of_nhdsSet y hy ⟨j,Nat.lt_succ_of_le hj⟩⟩

/-- Control a family and its time derivative on the same spatial slice.
The parameter neighborhood and constant may depend on k. -/
theorem joint_interior_bounds_of_succ (f : E → ℝ → W → B) (hd : IsCompact D) (k : ℕ)
    (smooth : ∀ y ∈ D, ContDiffAt ℝ (k+1 : ℕ)
      (fun p : E × ℝ × W => f p.1 p.2.1 p.2.2) (x,t,y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 x, ∀ y ∈ D, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (f z t) y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ j (fun u => deriv (fun s => f z s u) t) y‖ ≤ C := by
  obtain ⟨A,hA,cap⟩ := spatial_interior_bounds (x := x) (fun z => f z t) hd k
    fun y hy => ((smooth y hy).of_le (Nat.cast_le.mpr (Nat.le_succ k))).comp (x,y)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  let v := fun (z : E) (u : W) => deriv (fun s => f z s u) t
  have reg (y : W) (hy : y ∈ D) : ContDiffAt ℝ k (uncurry v) (x,y) := by
    have dv : ContDiffAt ℝ k (fun p : E × W =>
        fderiv ℝ (fun s => f p.1 s p.2) t) (x,y) := by
      apply ContDiffAt.fderiv (f := fun (p : E × W) s => f p.1 s p.2) (g := fun _ => t)
        _ contDiffAt_const (show (k : WithTop ℕ∞) + 1 ≤ ↑(k+1) by rw [Nat.cast_succ])
      exact (smooth y hy).comp ((x,y),t)
        (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd))
    exact dv.clm_apply (contDiffAt_const (c := (1 : ℝ)))
  obtain ⟨H,_,vel⟩ := spatial_interior_bounds v hd k reg
  refine ⟨max A H,hA.trans (le_max_left _ _),?_⟩
  filter_upwards [cap,vel] with z hz hv y hy j hj
  exact ⟨le_max_of_le_left (hz y hy j hj),le_max_of_le_right (hv y hy j hj)⟩

/-- Joint smoothness at the reference points suffices for every k.
There is no assumption of a common smooth neighborhood. -/
theorem joint_interior_bounds (f : E → ℝ → W → B) (hd : IsCompact D)
    (smooth : ∀ y ∈ D, ContDiffAt ℝ ∞ (fun p : E × ℝ × W => f p.1 p.2.1 p.2.2) (x,t,y))
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 x, ∀ y ∈ D, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (f z t) y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ j (fun u => deriv (fun s => f z s u) t) y‖ ≤ C :=
  joint_interior_bounds_of_succ f hd k fun y hy => (smooth y hy).of_le (by simp)

end Kahler
