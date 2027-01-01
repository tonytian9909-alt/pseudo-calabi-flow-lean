module

public import Kahler.BallDbar
public import Kahler.WeakDbar
import Kahler.TestDbar
import Kahler.WeakL2Dual
import Kahler.Dbar.FlatDbarTest
import Kahler.LipschitzDbar
import Kahler.WeylDbar
import Mathlib.Tactic.NormNum

/-! # An unweighted ∂̄ solve for one component

Only one coefficient can be prescribed by the duality argument below.
On a curve this is the full equation. In higher dimensions this result
alone gives no simultaneous solution to a system of equations.
-/
@[expose] public section
namespace Kahler
open TopologicalSpace MeasureTheory Metric ComplexCoordinates ComplexHessian
open scoped ContDiff Distributions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : Measure (ι → ℂ)}
  [ν.IsAddHaarMeasure] {z : ι → ℂ} {R : ℝ}

/-- A right inverse estimate for a single Wirtinger derivative.
The input is only L² on the open polydisc. -/
theorem exists_weak_dbar_component (j : ι) (hr : 0 < R)
    {f : (ι → ℂ) → ℂ} (hf : MemLp f 2 (ν.restrict (ball z R))) :
    ∃ u : (ι → ℂ) → ℂ, MemLp u 2 (ν.restrict (ball z R)) ∧
      (∫ x in ball z R, ‖u x‖ ^ 2 ∂ν) ≤ (4 * R)^2 * (∫ x in ball z R, ‖f x‖ ^ 2 ∂ν) ∧
      ∀ ψ : (ι → ℂ) → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball z R →
        (∫ x in ball z R, f x * ψ x ∂ν) =
          -(∫ x in ball z R, u x * dbar (X j) (Y j) ψ x ∂ν) := by
  let Ω : Opens (ι → ℂ) := ⟨ball z R,isOpen_ball⟩
  let μ := ν.restrict (ball z R)
  let B : 𝓓(Ω, ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) :=
    ⟨⟨fun ψ => ψ,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let A := B.comp (testDbar j)
  have hB (ψ) : MemLp (B ψ) 2 μ :=
    ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have hA (ψ) : MemLp (A ψ) 2 μ := hB (testDbar j ψ)
  have eq (ψ : 𝓓(Ω, ℂ)) (x) : A ψ x = dbar (X j) (Y j) ψ x := testDbar_apply j ψ x
  have bound (ψ) : (∫ x, ‖B ψ x‖^2 ∂μ) ≤ (4 * R)^2 * ∫ x, ‖A ψ x‖^2 ∂μ := by
    simp only [eq]
    exact dbar_test_poincare ν j hr ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset
  obtain ⟨v,hv,cap,eval⟩ := exists_l2_weak_solution_of_linear μ (A := A) (B := B) hA hB
    (mul_pos (by norm_num) hr).le bound hf
  refine ⟨-v,hv.neg,?_,?_⟩
  · simpa only [Pi.neg_apply, norm_neg] using cap
  intro ψ sm cp sub
  let φ : 𝓓(Ω, ℂ) := ⟨ψ,sm,cp,sub⟩
  have e := (eval φ).symm
  simp only [eq] at e
  simp only [Pi.neg_apply, neg_mul, integral_neg, neg_neg]
  exact e

/-- In dimension one the single equation accounts for every test. -/
theorem exists_weak_dbar_curve (one : Fintype.card ι = 1) (hr : 0 < R)
    {G : (ι → ℂ) → ι → ℂ} (hg : ∀ j, MemLp (fun y => G y j) 2 (ν.restrict (ball z R))) :
    ∃ u : (ι → ℂ) → ℂ, HasWeakDbar ν (ball z R) u G ∧
      IntegrableOn (fun y => ‖u y‖^2) (ball z R) ν ∧
      (∫ y in ball z R, ‖u y‖^2 ∂ν) ≤
        (4 * R)^2 * ∫ y in ball z R, ∑ j, ‖G y j‖^2 ∂ν := by
  obtain ⟨inst⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp one
  obtain ⟨u,hu,cap,eq⟩ := exists_weak_dbar_component default hr (hg default)
  have loc {f : (ι → ℂ) → ℂ} (h : MemLp f 2 (ν.restrict (ball z R))) :
      LocallyIntegrableOn f (ball z R) ν :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (h.locallyIntegrable (by norm_num))
  refine ⟨u,⟨loc hu,fun j => loc (hg j),?_⟩,
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu,?_⟩
  · intro j
    rw [Subsingleton.elim j default]
    exact eq
  simpa only [Fintype.sum_unique] using cap

/-- Flat approximation on a disc. The constant 16 in squared norm
works simultaneously for all radii, centers, and Haar units. -/
theorem ballDbar_curve (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (one : Fintype.card ι = 1) : BallDbar ν := by
  refine ⟨16, by norm_num, ?_⟩
  intro z R hr F lip int
  have d := lipschitz_weak_dbar ν isOpen_ball lip
  have hg (j : ι) : MemLp (dbar (X j) (Y j) F) 2 (ν.restrict (ball z R)) := by
    apply (memLp_two_iff_integrable_sq_norm (d.2.1 j).aestronglyMeasurable).mpr
    obtain ⟨inst⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp one
    rw [Subsingleton.elim j default]
    change IntegrableOn (fun x => ∑ i, ‖dbar (X i) (Y i) F x‖^2) (ball z R) ν at int
    simp only [Fintype.sum_unique] at int
    exact int
  obtain ⟨u,w,sq,cap⟩ := exists_weak_dbar_curve one hr
    (ν := ν) (G := fun y j => dbar (X j) (Y j) F y) hg
  obtain ⟨g,dg,ae⟩ := (d.sub w).representative isOpen_ball (by rw [one]; decide)
  have eq : (fun y => ‖F y - g y‖^2) =ᵐ[ν.restrict (ball z R)] (fun y => ‖u y‖^2) := by
    filter_upwards [ae] with y hy
    rw [hy, Pi.sub_apply, sub_sub_cancel]
  refine ⟨g,dg,sq.congr eq.symm,(integral_congr_ae eq).trans_le ?_⟩
  rw [mul_pow, show (4:ℝ)^2 = 16 by norm_num] at cap
  exact cap

end Kahler
