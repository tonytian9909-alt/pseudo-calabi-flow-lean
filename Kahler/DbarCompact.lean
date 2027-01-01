module

public import Kahler.BallDbar
public import Kahler.HolomorphicL2
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Local L² compactness of almost holomorphic functions

The ∂̄ estimate and a coordinate ball are fixed before the sequence.
Only the L² mass of the functions is bounded, and the antiholomorphic
derivatives converge to zero in L². No holomorphicity of the original
functions or strong convergence of any other derivatives is assumed.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric Filter Topology Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {z : ι → ℂ} {R B : ℝ} {F : ℕ → (ι → ℂ) → ℂ}

/-- A sequence of approximately holomorphic scalar functions admits
a strongly convergent subsequence on each compact subset. -/
theorem BallDbar.holomorphic_subseq (solve : BallDbar ν)
    (hn : 0 < Fintype.card ι) (hr : 0 < R)
    (lip : ∀ n, LocallyLipschitzOn (ball z R) (F n))
    (int : ∀ n, IntegrableOn (fun x => ‖F n x‖^2) (ball z R) ν)
    (cap : ∀ n, (∫ x in ball z R, ‖F n x‖^2 ∂ν) ≤ B)
    (grad : ∀ n, IntegrableOn (dbarMass (F n)) (ball z R) ν)
    (small : Tendsto (fun n => ∫ x in ball z R, dbarMass (F n) x ∂ν) atTop (𝓝 0)) :
    ∃ g : (ι → ℂ) → ℂ, (∀ x ∈ ball z R, ContDiffAt ℂ 2 g x) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ K ⊆ ball z R, IsCompact K →
        Tendsto (fun n => ∫ x in K, ‖F (φ n) x - g x‖^2 ∂ν) atTop (𝓝 0) := by
  have := Fintype.card_pos_iff.mp hn
  obtain ⟨C,_,approx⟩ := solve
  choose u hol err bound using fun n => approx hr (lip n) (grad n)
  apply holomorphic_subseq_of_approximation isOpen_ball (fun n => (lip n).continuousOn)
    int cap hol err
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) bound ?_
  simpa only [mul_zero] using small.const_mul (C * R^2)


/-- On a ball compactly inside the chart the continuity and
integrability assumptions follow from just one real derivative. -/
theorem BallDbar.holomorphic_subseq_of_smooth (solve : BallDbar ν)
    (hn : 0 < Fintype.card ι) (hr : 0 < R)
    (smooth : ∀ n x, x ∈ closedBall z R → ContDiffAt ℝ 1 (F n) x)
    (cap : ∀ n, (∫ x in ball z R, ‖F n x‖^2 ∂ν) ≤ B)
    (small : Tendsto (fun n => ∫ x in ball z R, dbarMass (F n) x ∂ν) atTop (𝓝 0)) :
    ∃ g : (ι → ℂ) → ℂ, (∀ x ∈ ball z R, ContDiffAt ℂ 2 g x) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ K ⊆ ball z R, IsCompact K →
        Tendsto (fun n => ∫ x in K, ‖F (φ n) x - g x‖^2 ∂ν) atTop (𝓝 0) := by
  have diff (n) : ContDiffOn ℝ 1 (F n) (closedBall z R) :=
    fun x hx => (smooth n x hx).contDiffWithinAt
  have db (n) : ContinuousOn (dbarMass (F n)) (closedBall z R) := by
    apply continuousOn_finsetSum
    intro i _
    exact fun x hx => ((ComplexHessian.contDiff_dbar _ _ (smooth n x hx) (m := 0)
      (by simp)).continuousAt.norm.pow 2).continuousWithinAt
  exact solve.holomorphic_subseq hn hr
    (fun n => ((diff n).mono ball_subset_closedBall).locallyLipschitzOn (convex_ball z R))
    (fun n => (((diff n).continuousOn.norm.pow 2).integrableOn_compact
      (isCompact_closedBall z R)).mono_set ball_subset_closedBall)
    cap (fun n => ((db n).integrableOn_compact
      (isCompact_closedBall z R)).mono_set ball_subset_closedBall) small

/-- Finite diagonal selection for properties preserved by extraction. -/
theorem common_subsequence {κ : Type*} [Finite κ] (Q : κ → (ℕ → ℕ) → Prop)
    (stable : ∀ i φ ψ, Q i φ → StrictMono ψ → Q i (φ ∘ ψ))
    (extract : ∀ i (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Q i (φ ∘ ψ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, Q i φ := by
  classical
  let := Fintype.ofFinite κ
  suffices ∀ S : Finset κ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ S, Q i φ by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨φ,mono,hφ⟩ := ih
    obtain ⟨ψ,inc,hψ⟩ := extract i φ mono
    refine ⟨φ ∘ ψ,mono.comp inc,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | h
    · exact hψ
    · exact stable _ _ _ (hφ j h) inc

/-- One extraction for all charts and all vector components. The radii
and L² bounds may be chosen independently for each component. -/
theorem BallDbar.holomorphic_subseq_family (solve : BallDbar ν)
    (hn : 0 < Fintype.card ι) {κ : Type*} [Finite κ]
    {z : κ → ι → ℂ} {R B : κ → ℝ} {F : κ → ℕ → (ι → ℂ) → ℂ}
    (hr : ∀ j, 0 < R j)
    (smooth : ∀ j n x, x ∈ closedBall (z j) (R j) → ContDiffAt ℝ 1 (F j n) x)
    (cap : ∀ j n, (∫ x in ball (z j) (R j), ‖F j n x‖^2 ∂ν) ≤ B j)
    (small : ∀ j, Tendsto (fun n => ∫ x in ball (z j) (R j), dbarMass (F j n) x ∂ν)
      atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ g : κ → (ι → ℂ) → ℂ,
      (∀ j x, x ∈ ball (z j) (R j) → ContDiffAt ℂ 2 (g j) x) ∧
      ∀ j, ∀ K ⊆ ball (z j) (R j), IsCompact K →
        Tendsto (fun n => ∫ x in K, ‖F j (φ n) x - g j x‖^2 ∂ν) atTop (𝓝 0) := by
  let Q (j : κ) (φ : ℕ → ℕ) := ∃ g : (ι → ℂ) → ℂ,
    (∀ x ∈ ball (z j) (R j), ContDiffAt ℂ 2 g x) ∧
    ∀ K ⊆ ball (z j) (R j), IsCompact K →
      Tendsto (fun n => ∫ x in K, ‖F j (φ n) x - g x‖^2 ∂ν) atTop (𝓝 0)
  have stable : ∀ i φ ψ, Q i φ → StrictMono ψ → Q i (φ ∘ ψ) := by
    rintro i φ ψ ⟨g,dg,conv⟩ inc
    exact ⟨g,dg,fun K sub hk => (conv K sub hk).comp inc.tendsto_atTop⟩
  obtain ⟨φ,mono,hφ⟩ := common_subsequence Q stable (by
    intro j φ inc
    obtain ⟨g,dg,ψ,hψ,lim⟩ := solve.holomorphic_subseq_of_smooth hn (hr j)
      (F := F j ∘ φ) (fun n => smooth j (φ n)) (fun n => cap j (φ n))
      ((small j).comp inc.tendsto_atTop)
    exact ⟨ψ,hψ,g,dg,lim⟩)
  unfold Q at hφ
  choose g dg lim using hφ
  exact ⟨φ,mono,g,dg,lim⟩

end Kahler
