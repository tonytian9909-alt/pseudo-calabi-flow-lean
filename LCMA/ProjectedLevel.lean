module

public import LCMA.ProjectedMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The projected level and the inner-ball comparison of Claim 5.16

A regularized relative extremal only needs to have a negative value
on the outer ball and to equal -1 on the high-energy fibers. The
complex Hessian bound for its negative is used on that ball alone.
-/
@[expose] public section
noncomputable section
namespace LCMA.ProjectionStep
open Kahler ComplexCover Set MeasureTheory
open scoped ContDiff

variable {m : ℕ} {κ X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [Fintype κ] {a : ComplexCover (Fin (m+1)) κ X}
  {b g : a.Potential} {i : κ} {d χ : X → ℝ} {r I M A R L C τ c : ℝ}
  (step : ProjectionStep b g i d r I M A R L C τ c χ)
local notation "Y" => (Fin m → ℂ)
local notation "E" => projectedEnergy a i χ
local notation "π₀" => a.planeProjection i
local notation "μ₀" => b.probability MeasureTheory.volume
include step

/-- The compact set in (5.28) lies in the projection of the support
used in the integrated Hessian estimate. -/
theorem level (ht : 0 < τ) (src : {x | d x < A} ⊆ (a.e i).target) :
    ContDiff ℝ ∞ (E) ∧ (∀ y, 0 ≤ (E) y) ∧
      IsCompact {y | τ/2 ≤ (E) y} ∧ {y | τ/2 ≤ (E) y} ⊆ (π₀) '' tsupport χ := by
  have sub := step.cutoff.support.trans src
  obtain ⟨reg,comp,_⟩ := planeTest_regular step.cutoff.smooth (Subset.refl _) sub
  obtain ⟨sm,nn,support,compact⟩ := complexFiberEnergy_properties reg comp
    (planeTest_nonneg (fun x => (step.cutoff.range x).1)) (m+1) (half_pos ht)
  refine ⟨sm,nn,compact,?_⟩
  intro y hy
  exact planeTest_projection step.cutoff.smooth sub
    (support (subset_tsupport _ ((half_pos ht).trans_le hy).ne'))

/-- The compact level has nonempty interior. This uses positive
volume for the very same middle ball used in the density estimate. -/
theorem interior_nonempty (ht : 0 < τ) (src : {x | d x < A} ⊆ (a.e i).target)
    (pos : 0 < (μ₀).real {y | d y < M}) :
    (interior {y | τ/2 ≤ (E) y}).Nonempty := by
  have high := (mul_pos (by norm_num : (0:ℝ) < 3/4) pos).trans_le step.mass
  obtain ⟨y,hy⟩ := nonempty_of_measureReal_ne_zero high.ne'
  have lt : τ/2 < (E) ((π₀) y) := (half_lt_self ht).trans hy.2
  refine ⟨(π₀) y,mem_interior_iff_mem_nhds.mpr ?_⟩
  exact ((step.level ht src).1.continuous.continuousAt.eventually
    (lt_mem_nhds lt)).mono (fun _ h => le_of_lt h)

/-- A local regularization suffices. The operator condition is needed
only over the middle ball enlarged by a factor of eight. -/
theorem inner_bound [Nonempty X] (hr : 0 < r) (hi : I < M) (hm : 0 < M)
    (hd : Continuous d) {U : Set X} (opU : IsOpen U) (inc : {x | d x ≤ 8*M} ⊆ U)
    {v : Y → ℝ} (reg : a.TwiceOn U (fun x => -v ((π₀) x)))
    (neg : ∀ x, d x < 8*M → v ((π₀) x) < 0)
    (psh : ∀ x, d x < 8*M → g.HessianUpperAt (fun y => -v ((π₀) y)) 0 x)
    (contact : ∀ y, τ < (E) y → v y ≤ -(1/2)) :
    ∀ y ∈ (π₀) '' {x | d x < I}, v y ≤ -c := by
  obtain ⟨w,tw,eq⟩ := a.local_extension opU
    (isClosed_le hd (continuous_const (y := 8*M))) inc reg
  have mid : M < 8*M := by linarith
  have val (x : X) (hx : d x < 8*M) : w x = -v ((π₀) x) := (eq x hx.le).eq_of_nhds
  have pos (x : X) (hx : d x < 8*M) : 0 < w x := (val x hx).symm ▸ neg_pos.mpr (neg x hx)
  have op (x : X) (hx : d x < 8*M) :
      r * (Real.exp (b.ratio g x) * g.laplacian w x) ≤ w x := by
    have lap := ((psh x hx).congr (eq x hx.le)).laplacian g
    rw [zero_mul] at lap
    exact (mul_nonpos_of_nonneg_of_nonpos hr.le
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le lap)).trans (pos x hx).le
  have mass : (μ₀).real {x | d x < M} ≤ 2 * (μ₀).real
      ({x | d x < M} ∩ {x | (1:ℝ)/2 ≤ w x}) := by
    have sub : ({x | d x < M} ∩ {x | τ < (E) ((π₀) x)}) ⊆
        ({x | d x < M} ∩ {x | (1:ℝ)/2 ≤ w x}) := by
      intro x hx
      refine ⟨hx.1,?_⟩
      change 1/2 ≤ w x
      rw [val x (lt_trans hx.1 mid)]
      exact le_neg.mpr (contact _ hx.2)
    linarith only [step.mass.trans (measureReal_mono sub), measureReal_nonneg (μ := μ₀)
      (s := {x | d x < M})]
  rintro _ ⟨x,hx,rfl⟩
  have bound := step.gain w tw pos op mass x hx
  rw [val x (lt_trans hx (hi.trans mid))] at bound
  exact le_neg.mpr bound

end LCMA.ProjectionStep
