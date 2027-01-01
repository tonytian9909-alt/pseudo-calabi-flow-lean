module

public import Kahler.VectorLimit
public import Kahler.MetricBallNorm
import Kahler.AtlasSmooth
import Mathlib.Tactic.NormNum

/-! # Holomorphic vector fields from local strong L² limits

Local limits on inner balls agree pointwise under changes of charts.
The balls cover the manifold, so their fields uniquely determine
the components on the entire original chart domains.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Filter MeasureTheory Metric Set ComplexCoordinates
open scoped Topology ContDiff

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M]
local notation "W" => (ι → ℂ)

/-- Holomorphic tangent components in the original chart domains. -/
structure HolomorphicField (a : ComplexCover ι κ M) where
  field : κ → W → W
  smooth : ∀ i z, z ∈ (a.e i).source → ContDiffAt ℂ ∞ (field i) z
  transition : ∀ i j z, z ∈ (a.e i).source → a.e i z ∈ (a.e j).target →
    fderiv ℂ (a.tr i j) z (field i z) = field j (a.tr i j z)

variable {a : ComplexCover ι κ M} {i j k : κ} {z : ι → ℂ}

/-- The differential of a composite transition at a point of a triple overlap. -/
theorem tr_deriv_comp (hi : z ∈ (a.e i).source) (hj : a.e i z ∈ (a.e j).target)
    (hk : a.e i z ∈ (a.e k).target) (v : W) :
    fderiv ℂ (a.tr j k) (a.tr i j z) (fderiv ℂ (a.tr i j) z v) =
      fderiv ℂ (a.tr i k) z v := by
  have e : a.e j (a.tr i j z) = a.e i z := (a.tr_local hi hj).eq_of_nhds
  have hk' : a.e j (a.tr i j z) ∈ (a.e k).target := e.symm ▸ hk
  have eq : a.tr j k ∘ a.tr i j =ᶠ[𝓝 z] a.tr i k :=
    (a.tr_local hi hj).mono fun _ h => congrArg (a.e k).symm h
  have d₁ : DifferentiableAt ℂ (a.tr i j) z :=
    (a.transition _ _ _ hi hj).differentiableAt (by norm_num)
  have d₂ : DifferentiableAt ℂ (a.tr j k) (a.tr i j z) :=
    (a.transition _ _ _ (a.tr_mem hj) hk').differentiableAt (by norm_num)
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp _ d₂ d₁, eq.fderiv_eq]

namespace UnitAtlas
variable (w : a.UnitAtlas)
include w

theorem extend_field (G : κ → W → W)
    (hol : ∀ i z, z ∈ ball 0 1 → ContDiffAt ℂ 2 (G i) z)
    (coh : ∀ i j z, z ∈ ball 0 1 → a.e i z ∈ (a.e j).target →
      a.tr i j z ∈ ball 0 1 → fderiv ℂ (a.tr i j) z (G i z) = G j (a.tr i j z)) :
    ∃ Y : a.HolomorphicField, ∀ i, EqOn (Y.field i) (G i) (ball 0 1) := by
  choose J q hq eq using w.cover
  have src (x) := w.inside (J x) (ball_subset_closedBall (hq x))
  have targ (x) : x ∈ (a.e (J x)).target := by
    simpa only [eq] using (a.e _).map_source (src x)
  let Y (i : κ) (z : W) :=
    let x := a.e i z
    fderiv ℂ (a.tr (J x) i) (q x) (G (J x) (q x))
  have rep (i : κ) (z : W) (hi : z ∈ (a.e i).source) :
      a.tr (J (a.e i z)) i (q (a.e i z)) = z := by
    rw [tr, Function.comp_apply, eq, (a.e i).left_inv hi]
  have same (i) : EqOn (Y i) (G i) (ball 0 1) := by
    intro z hz
    have hi := w.inside i (ball_subset_closedBall hz)
    have e := rep i z hi
    have tgt : a.e (J (a.e i z)) (q (a.e i z)) ∈ (a.e i).target := by
      rw [eq]
      exact (a.e i).map_source hi
    exact (coh _ _ _ (hq _) tgt (e.symm ▸ hz)).trans (congrArg (G i) e)
  have compat (i j z) (hi : z ∈ (a.e i).source) (hj : a.e i z ∈ (a.e j).target) :
      fderiv ℂ (a.tr i j) z (Y i z) = Y j (a.tr i j z) := by
    have right : a.e j (a.tr i j z) = a.e i z := (a.tr_local hi hj).eq_of_nhds
    have ti : a.e (J (a.e i z)) (q (a.e i z)) ∈ (a.e i).target := by
      rw [eq]
      exact (a.e i).map_source hi
    have tj : a.e (J (a.e i z)) (q (a.e i z)) ∈ (a.e j).target := by rwa [eq]
    have cmp := tr_deriv_comp (src _) ti tj (G (J (a.e i z)) (q (a.e i z)))
    rw [rep i z hi] at cmp
    simp only [Y,right]
    exact cmp
  refine ⟨⟨Y,?_,compat⟩,same⟩
  intro i z hi
  refine (holomorphic_smooth (a.e i).open_source ?_).contDiffAt
    ((a.e i).open_source.mem_nhds hi)
  intro u hu
  let j := J (a.e i u)
  have hj : a.e i u ∈ (a.e j).target := targ _
  have inside : a.tr i j u ∈ ball 0 1 := by
    have t : a.tr i j u = q (a.e i u) := by
      have left := (a.e j).left_inv (src (a.e i u))
      rw [eq] at left
      exact left
    exact t.symm ▸ hq _
  have go : ContDiffAt ℂ 4 (a.tr i j) u := a.transition i j _ hu hj
  have back : ContDiffAt ℂ 4 (a.tr j i) (a.tr i j u) := by
    apply a.transition _ _ _ (a.tr_mem hj)
    rw [show a.e j (a.tr i j u) = a.e i u from (a.tr_local hu hj).eq_of_nhds]
    exact (a.e i).map_source hu
  have reg := ((back.fderiv_right (m := 1) (by norm_num)).clm_apply
    ((hol j _ inside).of_le (by norm_num))).comp u (go.of_le (by norm_num))
  apply ContDiffAt.contDiffWithinAt
  refine reg.congr_of_eventuallyEq ?_
  filter_upwards [(a.e i).open_source.mem_nhds hu,go.continuousAt (isOpen_ball.mem_nhds inside),
    (a.tr_local hu hj)] with y hy hy' e
  have h : a.e j (a.tr i j y) = a.e i y := e
  have inJ := w.inside j (ball_subset_closedBall hy')
  have inI : a.e j (a.tr i j y) ∈ (a.e i).target := by rw [h]; exact (a.e i).map_source hy
  have c := compat j i _ inJ inI
  have t : a.tr j i (a.tr i j y) = y := by rw [tr, Function.comp_apply, h, (a.e i).left_inv hy]
  rw [same j hy', t] at c
  exact c.symm


variable [DecidableEq ι] [Finite κ] {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

/-- Local strong L² limits of approximately holomorphic vector fields
on a common finite atlas fit into one global holomorphic field. -/
theorem holomorphic_subseq (solve : BallDbar ν) (hn : 0 < Fintype.card ι)
    {B : κ → ι → ℝ} {F : κ → ℕ → W → W}
    (sm : ∀ i n x, x ∈ closedBall 0 1 → ContDiffAt ℝ 1 (F i n) x)
    (coh : ∀ i j z, z ∈ (a.e i).source → a.e i z ∈ (a.e j).target →
      ∀ n, fderiv ℂ (a.tr i j) z (F i n z) = F j n (a.tr i j z))
    (cap : ∀ i j n, (∫ x in ball 0 1, ‖F i n x j‖^2 ∂ν) ≤ B i j)
    (small : ∀ i j, Tendsto (fun n => ∫ x in ball 0 1,
      dbarMass (fun y => F i n y j) x ∂ν) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ Y : a.HolomorphicField,
      ∀ i, ∀ K ⊆ ball 0 1, IsCompact K →
        Tendsto (fun n => ∫ x in K, ‖F i (φ n) x - Y.field i x‖^2 ∂ν) atTop (𝓝 0) := by
  obtain ⟨φ,mono,G,hol,conv⟩ := solve.holomorphic_vector_subseq hn
    (z := fun _ => 0) (R := fun _ => 1) (fun _ => one_pos) sm cap small
  have cg (i) : ContinuousOn (G i) (ball 0 1) :=
    fun x hx => (hol i x hx).continuousAt.continuousWithinAt
  have cf (i n) : ContinuousOn (F i n) (ball 0 1) :=
    fun x hx => (sm i n x (ball_subset_closedBall hx)).continuousAt.continuousWithinAt
  obtain ⟨Y,eq⟩ := w.extend_field G hol (by
    intro i j z hz hj h'
    have hi := w.inside i (ball_subset_closedBall hz)
    let t : LocalBiholomorphism (a.tr i j) z :=
      localBiholomorphism (a.transition i j z hi hj) (a.tr_unit hi hj)
    refine t.vector_limit_at (isOpen_ball.mem_nhds hz) (isOpen_ball.mem_nhds h')
      (cg i) (cg j) (fun n => cf i (φ n)) (fun n => cf j (φ n)) ?_ (conv i) (conv j)
    filter_upwards [(a.e i).open_source.mem_nhds hi,
      ((a.e i).continuousAt hi).eventually ((a.e j).open_target.mem_nhds hj)] with y hy hyj
    exact fun n => coh i j y hy hyj (φ n))
  refine ⟨φ,mono,Y,fun i K sub hk => (conv i K sub hk).congr fun n => ?_⟩
  exact setIntegral_congr_fun hk.measurableSet fun x hx => by rw [eq i (sub hx)]

end UnitAtlas
end Kahler.ComplexCover
