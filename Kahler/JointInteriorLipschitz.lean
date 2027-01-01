module

public import Kahler.JointInteriorBounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Lipschitz dependence of spatial derivatives on a parameter

One additional joint derivative gives a uniform estimate for differences
of spatial jets. Compactness is only required in the spatial variables.
-/
@[expose] public section
namespace Kahler
open Filter Function
open scoped Topology

variable {E W B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {x : E} {D : Set W}

theorem spatial_interior_lipschitz (f : E → W → B) (hd : IsCompact D) (k : ℕ)
    (reg : ∀ y ∈ D, ContDiffAt ℝ (k+1 : ℕ) (uncurry f) (x,y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (x,x), ∀ y ∈ D, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (f z.1) y - iteratedFDeriv ℝ j (f z.2) y‖ ≤ C * ‖z.1-z.2‖ := by
  have all : ∀ᶠ p in ((atTop : Filter ℝ) ×ˢ 𝓝 (x,x)) ×ˢ 𝓝ˢ D, ∀ j : Fin (k+1),
      ‖iteratedFDeriv ℝ j.val (f p.1.2.1) p.2 - iteratedFDeriv ℝ j.val (f p.1.2.2) p.2‖ ≤
        p.1.1 * ‖p.1.2.1-p.1.2.2‖ := by
    apply hd.mem_prod_nhdsSet_of_forall
    intro y hy
    have proj (g : E × E → E) (cg : Continuous g) (eq : g (x,x) = x) :
        Tendsto (fun p : (ℝ × E × E) × W => (g p.1.2,p.2))
          (((atTop : Filter ℝ) ×ˢ 𝓝 (x,x)) ×ˢ 𝓝 y) (𝓝 (x,y)) := by
      have hg : Tendsto g (𝓝 (x,x)) (𝓝 x) := by
        simpa only [eq] using (cg.continuousAt (x := (x,x))).tendsto
      exact (hg.comp tendsto_fst.snd).prodMk_nhds tendsto_snd
    refine eventually_all.mpr fun j => ?_
    have hj : (1 : WithTop ℕ∞) + j.val ≤ ↑(k+1 : ℕ) := by
      rw [add_comm,Nat.cast_succ]
      exact add_le_add_left (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)) _
    obtain ⟨C,U,hU,lip⟩ := (Little.spatial_iteratedFDeriv (reg y hy) hj).exists_lipschitzOnWith
    filter_upwards [(proj Prod.fst continuous_fst rfl).eventually hU,
      (proj Prod.snd continuous_snd rfl).eventually hU,
      tendsto_fst.fst.eventually (eventually_ge_atTop (C : ℝ))] with p h₁ h₂ hp
    have bound := (lip.dist_le_mul _ h₁ _ h₂).trans
      (mul_le_mul_of_nonneg_right hp dist_nonneg)
    simpa only [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
      max_eq_left (norm_nonneg _)] using bound
  obtain ⟨C,hC,h⟩ := ((eventually_gt_atTop 0).and all.curry.curry).exists
  exact ⟨C,hC,h.mono fun _ cap y hy j hj => cap.self_of_nhdsSet y hy ⟨j,Nat.lt_succ_of_le hj⟩⟩

end Kahler
