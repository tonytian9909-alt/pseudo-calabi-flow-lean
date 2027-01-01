module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! # Montel subsequences on complex coordinate domains

Schwarz's estimate gives a common modulus at each point of the open domain.
Arzelà–Ascoli in the compact-open topology then gives one subsequence for the
whole domain, with no bound required near its boundary.
-/

@[expose] public section
namespace Kahler
open Filter Set Topology Metric

private theorem compact_closure_of_equicontinuous {X Y I : Type*} [TopologicalSpace X]
    [CompactlyCoherentSpace X] [UniformSpace Y] [T2Space Y] (F : I → C(X, Y))
    (he : Equicontinuous (fun i => ⇑(F i)))
    (hp : ∀ x, ∃ Q, IsCompact Q ∧ ∀ i, F i x ∈ Q) :
    IsCompact (closure (range F)) := by
  have emb : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact (α := X) (β := Y)) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun g : C(X, Y) => ⇑g) (𝔖 := {K | IsCompact K}) (fun _ h => h) emb ?_ ?_
  · intro K _
    have h := he.comp (rangeSplitting F)
    simp only [Function.comp_def, apply_rangeSplitting] at h
    exact h.equicontinuousOn K
  · intro _ _ x _
    obtain ⟨Q, hQ, h⟩ := hp x
    refine ⟨Q, hQ, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact h i

/-- A locally bounded sequence of holomorphic functions admits a locally uniformly
convergent subsequence. Only the restriction of the limit to `U` is prescribed. -/
theorem holomorphic_subseq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (ho : IsOpen U) {f : ℕ → E → ℂ}
    (hf : ∀ n x, x ∈ U → ContDiffAt ℂ 2 (f n) x)
    (hb : ∀ x ∈ U, ∃ r B : ℝ, 0 < r ∧ ∀ n, ∀ y ∈ ball x r, ‖f n y‖ ≤ B) :
    ∃ g : E → ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop U := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let : LocallyCompactSpace U := ho.locallyCompactSpace
  have hc (n : ℕ) : ContinuousOn (f n) U :=
    fun x hx => (hf n x hx).continuousAt.continuousWithinAt
  let F : ℕ → C(U, ℂ) := fun n => ⟨U.domRestrict (f n), (hc n).domRestrict⟩
  have eqc : Equicontinuous (fun n => ⇑(F n)) := by
    intro x
    obtain ⟨r, B, hr, hB⟩ := hb x x.2
    obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (ball_mem_nhds x.val hr) (ho.mem_nhds x.2))
    refine Metric.equicontinuousAt_iff_right.mpr ?_
    intro ε hε
    have lim : Tendsto (fun y : U => (B+B) / s * dist y x) (𝓝 x) (𝓝 0) := by
      have cont : Continuous (fun y : U => (B+B) / s * dist y x) := by fun_prop
      simpa only [dist_self, mul_zero] using cont.tendsto x
    filter_upwards [ball_mem_nhds x hs, lim.eventually_lt_const hε] with y hy hεy n
    have hd : DifferentiableOn ℂ (f n) (ball x.val s) :=
      fun z hz => ((hf n z (hsub hz).2).differentiableAt (by decide)).differentiableWithinAt
    have hm : MapsTo (f n) (ball x.val s) (closedBall (f n x) (B+B)) := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm_sub]
      exact (norm_sub_le _ _).trans (add_le_add (hB n z (hsub hz).1) (hB n x (mem_ball_self hr)))
    rw [dist_comm]
    exact (Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm
      (show y.val ∈ ball x.val s from hy)).trans_lt hεy
  have comp : IsCompact (closure (range F)) := by
    refine compact_closure_of_equicontinuous F eqc ?_
    intro x
    obtain ⟨r, B, hr, hB⟩ := hb x x.2
    refine ⟨closedBall 0 B, isCompact_closedBall _ _, fun n => ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact hB n x (mem_ball_self hr)
  obtain ⟨g, _, φ, hφ, conv⟩ :=
    comp.tendsto_subseq (fun n => subset_closure (mem_range_self (f := F) n))
  refine ⟨Function.extend Subtype.val g 0, φ, hφ, ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe,
    Function.extend_comp Subtype.val_injective]
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp conv

end Kahler
