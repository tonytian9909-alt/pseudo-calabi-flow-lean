module

public import Kahler.HorizontalHessian
public import Kahler.WeightedFiber
public import Kahler.CutoffMixed
public import Kahler.ChartWedgeMeasure
import Kahler.CoverShift
import Mathlib.Tactic.Ring

/-! # Testing projected fiber energy against a Monge–Ampère density

Tian–Zheng (5.30). First integrate along each vertical line. The
horizontal determinant then selects a single coefficient of the
ambient pencil. A factorial and a power of two convert the horizontal
determinant to a genuine top exterior power.
-/
@[expose] public section
noncomputable section
namespace Kahler
open ComplexCoordinates ComplexHessian MatrixCalculus MeasureTheory Set Filter
open scoped Matrix.Norms.Operator Topology ComplexOrder ContDiff

namespace LocalMixed
variable {m : ℕ}
local notation "W" => (Fin (m+1) → ℂ)
local notation "B" => (Fin m → ℂ)

/-- The shift makes the pulled back test nonpositive. -/
def horizontal (v : B → ℝ) (z : W) : ℝ := v (planeSplit m z).1 - 1

theorem horizontal_form {v : B → ℝ} {z : W}
    (reg : ContDiffAt ℝ 2 v (planeSplit m z).1) :
    form (horizontal v) z = fiberLift (form v (planeSplit m z).1) := by
  unfold form horizontal
  rw [gram_complexify_sub_const,gram_projection reg]

theorem horizontal_coeff {v : B → ℝ} {z : W} (G : Matrix (Fin (m+1)) (Fin (m+1)) ℂ)
    (reg : ContDiffAt ℝ 2 v (planeSplit m z).1)
    (pos : (form v (planeSplit m z).1).PosSemidef) :
    (pencil G (form (horizontal v) z)).coeff m =
      (G 0 0).re * (form v (planeSplit m z).1).det.re := by
  rw [horizontal_form reg]
  exact det_fiber_pencil_coeff G pos (fun t _ => eval_pencil _ _ t)

/-- Full exterior powers use the unnormalized complex orientation. -/
def wedgeFactor (m : ℕ) : ℝ := (m.factorial : ℝ) * 2^m

theorem wedgeFactor_pos (m : ℕ) : 0 < wedgeFactor m :=
  mul_pos (by exact_mod_cast Nat.factorial_pos m) (pow_pos zero_lt_two _)

theorem integral_wedge {b v : B → ℝ} (pos : ∀ y ∈ tsupport b, (form v y).PosSemidef) :
    (∫ y, b y * topWedgeDensity (form v y)) =
      wedgeFactor m * ∫ y, b y * (form v y).det.re := by
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  by_cases hy : y ∈ tsupport b
  · rw [topWedgeDensity_eq (pos y hy),Fintype.card_fin,wedgeFactor,mul_left_comm]
  · rw [image_eq_zero_of_notMem_tsupport hy,zero_mul,zero_mul,mul_zero]

end LocalMixed

namespace ComplexCover
open LocalMixed
variable {m : ℕ} {κ M : Type*} [MetricSpace M] [CompactSpace M]
  {a : ComplexCover (Fin (m+1)) κ M} {χ : M → ℝ} {i : κ} {L : ℝ} {g : a.Potential}
local notation "W" => (Fin (m+1) → ℂ)
local notation "B" => (Fin m → ℂ)
local notation "f" => a.planeTest i χ
local notation "π₀" => a.planeProjection i

theorem planeTest_projection (sm : a.SmoothScalar χ)
    (src : tsupport χ ⊆ (a.e i).target) :
    Prod.fst '' tsupport (f) ⊆ (π₀) '' tsupport χ := by
  obtain ⟨_,_,inc⟩ := planeTest_regular sm (Subset.refl _) src
  rintro _ ⟨z,hz,rfl⟩
  have coord := inc hz
  exact ⟨a.planeParam i z,coord.2,congrArg Prod.fst ((a.planeParam i).left_inv coord.1)⟩

/-- Vertical energy integrated against a smooth horizontal test. Inequality
in determinant units, before restoring the factor m! 2^m. -/
theorem Potential.fiber_mixed (hm : 0 < m) (sm : a.SmoothScalar χ)
    (src : tsupport χ ⊆ (a.e i).target) (nn : ∀ x, 0 ≤ χ x)
    (hess : ∀ x, g.HessianUpperAt (fun y => -χ y) L x) {v : B → ℝ}
    (reg : ∀ y ∈ (π₀) '' tsupport χ, ContDiffAt ℝ 2 v y)
    (pos : ∀ y ∈ (π₀) '' tsupport χ, (form v y).PosSemidef) :
    (m:ℝ) * (∫ y, complexFiberEnergy (f) (m+1) y * (form v y).det.re) ≤
      L * ∫ z, LocalMixed.moment (g.v i) (horizontal v) ((f) ∘ planeSplit m) m z := by
  obtain ⟨smooth,comp,inc⟩ := planeTest_regular sm (Subset.refl _) src
  have proj := planeTest_projection sm src
  let A := fun p : B × ℂ => L * (g.metric i ((planeSplit m).symm p) 0 0).re
  let ρ := fun y => (form v y).det.re
  have ca (p : B × ℂ) (hp : p ∈ tsupport (f)) : ContinuousAt A p := by
    have hz : (planeSplit m).symm p ∈ (a.e i).source := (inc hp).1
    have d := contDiffAt_entries.mp
      (contDiff_gram X Y (g.smooth_at hz) (m := 0) (by norm_num)) 0 0
    exact continuousAt_const.mul (d.continuousAt.re.comp (planeSplit m).symm.continuous.continuousAt)
  have cr (y : B) (hy : y ∈ Prod.fst '' tsupport (f)) : ContinuousAt ρ y :=
    (contDiffAt_det (contDiff_gram X Y (contDiff_ofReal (reg y (proj hy)))
      (m := 0) (by norm_num))).continuousAt.re
  have pw (y : B) (hy : y ∈ Prod.fst '' tsupport (f)) : 0 ≤ ρ y :=
    (Complex.nonneg_iff.mp (pos y (proj hy)).det_nonneg).1
  have twice : a.Twice χ := fun j => (sm j).of_le (by simp)
  refine (weighted_fiber_bound (ν := MeasureTheory.volume) hm smooth comp (planeTest_nonneg nn) ca cr pw
    (fun p h => Potential.HessianUpperAt.plane twice (inc h).1 (hess _))).trans_eq ?_
  rw [← (measurePreserving_planeSplit m).integral_comp
    (planeSplit m).toHomeomorph.toMeasurableEquiv.measurableEmbedding,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [A,ρ,ContinuousLinearEquiv.symm_apply_apply,LocalMixed.moment,Function.comp_apply]
  by_cases hz : planeSplit m z ∈ tsupport (f)
  · have y := proj (mem_image_of_mem Prod.fst hz)
    rw [horizontal_coeff _ (reg _ y) (pos _ y)]
    change _ = L * ((f) (planeSplit m z) ^ m * ((g.metric i z 0 0).re * _))
    ring
  · simp only [image_eq_zero_of_notMem_tsupport hz,zero_pow hm.ne',zero_mul,mul_zero]

end ComplexCover
end Kahler
