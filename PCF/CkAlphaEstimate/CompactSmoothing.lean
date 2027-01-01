module

public import PCF.CkAlphaEstimate.ObservedVelocity
public import PCF.CkAlphaEstimate.JointParameter
public import PCF.ShortTime.CompactPaths
public import Kahler.JointInteriorBounds

/-! # Interior estimates uniform over compact sets of initial data

First choose a common existence time. At a fixed shorter positive time,
differentiate the jointly smooth scalar solution and bound its spatial
jets, including one time derivative. Uniqueness on the shorter closed
interval transfers the estimates to every other solution.
-/
@[expose] public section
namespace PCF.ParabolicTheory.Operator
open Set Filter
open scoped Topology ContDiff

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {G : Operator E F} {x : E} {t T : ℝ} {u : E → ℝ → E}
  {ev : W → F →L[ℝ] ℝ}

theorem Translates.joint {y : W} (tr : G.Translates ev y) (th : G.Theory)
    (sol : ∀ᶠ z in 𝓝 x, G.Solution (u z) (Icc 0 T) ∧ u z 0 = z)
    (ct : ∀ r ∈ Icc 0 T, ContinuousWithinAt (fun z : E × ℝ => u z.1 z.2)
      (univ ×ˢ Icc (0:ℝ) T) (x,r)) (ht : t ∈ Ioo 0 T) :
    ContDiffAt ℝ ∞ (fun z : E × ℝ × W => ev z.2.2 (G.ι (u z.1 z.2.1))) (x,t,y) := by
  obtain ⟨p,read⟩ := tr
  let q := fun z : E × ℝ × W => (z.1,z.2.1,z.2.2-y)
  have dq : ContDiffAt ℝ ∞ q (x,t,y) := contDiffAt_fst.prodMk
    (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.sub contDiffAt_const))
  have joint := p.joint_interior th sol ct ht
  rw [show (x,t,0) = q (x,t,y) by simp [q]] at joint
  refine (((ev y).comp G.ι).contDiff.contDiffAt.comp (x,t,y)
    (joint.comp (x,t,y) dq)).congr_of_eventuallyEq ?_
  have near := dq.snd.snd.continuousAt.tendsto
  change Tendsto (fun z : E × ℝ × W => z.2.2-y) (𝓝 (x,t,y)) (𝓝 (y-y)) at near
  rw [sub_self] at near
  filter_upwards [near.eventually read] with z hz
  simpa only [add_sub_cancel] using! (hz (u z.1 z.2.1)).symm

/-- The lifetime depends on the compact set and the evolution only.
The bound may also depend on the positive time, chart, compact spatial
piece and order, all fixed before the initial value and the solution. -/
theorem Theory.compact_smoothing (th : G.Theory) {K : Set E} (hk : IsCompact K)
    (sub : K ⊆ G.U) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Ioo 0 T, ∀ (ev : W → F →L[ℝ] ℝ) (D : Set W),
      IsCompact D → (∀ y ∈ D, G.Translates ev y) → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : ℝ → E, v 0 ∈ K → G.Solution v (Icc 0 t) → ∀ y ∈ D,
        ContDiffAt ℝ ∞ (fun z => ev z (G.velocity (v t))) y ∧
        ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun z => ev z (G.ι (v t))) y‖ ≤ C ∧
          ‖iteratedFDeriv ℝ j (fun z => ev z (G.velocity (v t))) y‖ ≤ C := by
  obtain ⟨L,hL,paths⟩ := th.compact_paths hk sub
  refine ⟨L,hL,?_⟩
  intro t ht e D hd tr k
  have cap : ∀ᶠ p in (atTop : Filter ℝ) ×ˢ 𝓝ˢ K, ∀ v : ℝ → E,
      v 0 = p.2 → G.Solution v (Icc 0 t) → ∀ y ∈ D,
        ContDiffAt ℝ ∞ (fun z => e z (G.velocity (v t))) y ∧
        ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun z => e z (G.ι (v t))) y‖ ≤ p.1 ∧
          ‖iteratedFDeriv ℝ j (fun z => e z (G.velocity (v t))) y‖ ≤ p.1 := by
    apply hk.mem_prod_nhdsSet_of_forall
    intro x hx
    obtain ⟨f,sol,ct⟩ := paths x hx
    obtain ⟨C,_,bd⟩ := Kahler.joint_interior_bounds
      (fun z s y => e y (G.ι (f z s))) hd (fun y hy => (tr y hy).joint th sol ct ht) k
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop C),
      tendsto_snd.eventually (sol.and bd)] with p cost near v init sv y hy
    obtain ⟨⟨sf,base⟩,bound⟩ := near
    have eq := th.ready.unique sv (sf.restrict (Icc_subset_Icc_right ht.2.le))
      (init.trans base.symm) (right_mem_Icc.mpr ht.1.le)
    rw [eq]
    refine ⟨(tr y hy).smooth_velocity th sf ht,fun j hj => ?_⟩
    obtain ⟨u₀,u₁⟩ := bound y hy j hj
    rw [sf.observed_deriv ht e] at u₁
    exact ⟨u₀.trans cost,u₁.trans cost⟩
  obtain ⟨C,hC,bound⟩ := ((eventually_ge_atTop 0).and cap.curry).exists
  exact ⟨C,hC,fun v hv => bound.self_of_nhdsSet _ hv v rfl⟩

end PCF.ParabolicTheory.Operator
