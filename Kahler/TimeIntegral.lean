module

public import Kahler.Density
public import Kahler.Moment
public import Kahler.IntegrationByParts
public import Kahler.IntegralGram
public import Kahler.CompactIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Differentiation of moments in a moving volume

The compact space carries a fixed finite measure. Joint continuity on
compact time subintervals gives the local domination needed by the
parametric integral theorem. The estimates do not use a bound on the
time derivatives uniform up to the ends of the time interval.
-/
@[expose] public section
noncomputable section
namespace Kahler.TimeIntegral
open MeasureTheory Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {I : Set ℝ} {t p : ℝ}
  {u F : ℝ → X → ℝ}

variable [MeasurableSpace X] [CompactSpace X] [OpensMeasurableSpace X]
  {ν : Measure X} [IsFiniteMeasure ν] {μ : ℝ → Measure X}

/-- Regularity of values only. At a left endpoint no derivatives are needed. -/
structure Family (ν : Measure X) (μ : ℝ → Measure X) (u F : ℝ → X → ℝ) (I : Set ℝ) : Prop where
  density : ∀ r ∈ I, μ r = ν.withDensity (fun x => ENNReal.ofReal (Real.exp (F r x)))
  values : ContinuousOn (Function.uncurry u) (I ×ˢ univ)
  logs : ContinuousOn (Function.uncurry F) (I ×ˢ univ)

/-- Joint continuity of the two velocities is needed only in the interior. -/
structure Moving (ν : Measure X) (μ : ℝ → Measure X) (u F : ℝ → X → ℝ) (I : Set ℝ)
    : Prop extends Family ν μ u F I where
  velocity : ContinuousOn (Function.uncurry (speed u)) (interior I ×ˢ univ)
  variation : ContinuousOn (Function.uncurry (speed F)) (interior I ×ˢ univ)
  diff : ∀ r ∈ interior I, ∀ x, DifferentiableAt ℝ (fun j => u j x) r
  diffLog : ∀ r ∈ interior I, ∀ x, DifferentiableAt ℝ (fun j => F j x) r

def rate (μ : Measure X) (p : ℝ) (u du dF : X → ℝ) :=
  p * (∫ x, u x ^ (p-1) * du x ∂μ) + ∫ x, u x ^ p * dF x ∂μ

namespace Family
variable (a : Family ν μ u F I) (p : ℝ)

def integrand (r : ℝ) (x : X) := Real.exp (F r x) * u r x ^ p

omit [CompactSpace X] [IsFiniteMeasure ν] in
include a in
theorem equal (ht : t ∈ I) :
    moment (μ t) p (u t) = ∫ x, integrand (u := u) (F := F) p t x ∂ν := by
  rw [moment, a.density t ht, integral_exp_density (slice a.logs ht)]
  rfl

omit [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure ν] in
include a in
theorem continuous_integrand (hp : 0 ≤ p) :
    ContinuousOn (Function.uncurry (integrand (u := u) (F := F) p)) (I ×ˢ univ) :=
  a.logs.rexp.mul (a.values.rpow_const fun _ _ => .inr hp)

include a in
theorem continuous_moment (hp : 0 ≤ p) :
    ContinuousOn (fun r => moment (μ r) p (u r)) I :=
  (continuousOn_integral_of_compact_support (μ := ν) isCompact_univ
    (a.continuous_integrand p hp) (fun _ x _ hx => absurd (mem_univ x) hx)).congr
    fun _ ht => a.equal p ht

end Family

namespace Moving
variable (a : Moving ν μ u F I)
include a

/-- The explicit differential of ∫uᵖ exp F. Both velocities are evaluated
before integration. The rpow chain rule covers u = 0 for p ≥ 1. -/
theorem moment_deriv (hp : 1 ≤ p) (ht : t ∈ interior I) :
    HasDerivAt (fun j => moment (μ j) p (u j))
      (rate (μ t) p (u t) (speed u t) (speed F t)) t := by
  let g (r : ℝ) (x : X) := Real.exp (F r x) *
    (p * (u r x ^ (p-1) * speed u r x) + u r x ^ p * speed F r x)
  have hp₀ := zero_le_one.trans hp
  have hu := a.values.mono (prod_mono interior_subset (Subset.rfl : (univ : Set X) ⊆ univ))
  have hf := a.logs.mono (prod_mono interior_subset (Subset.rfl : (univ : Set X) ⊆ univ))
  have hg : ContinuousOn (Function.uncurry g) (interior I ×ˢ univ) :=
    hf.rexp.mul ((continuousOn_const.mul
      ((hu.rpow_const fun _ _ => .inr (sub_nonneg.mpr hp)).mul a.velocity)).add
        ((hu.rpow_const fun _ _ => .inr hp₀).mul a.variation))
  have hd (r : ℝ) (hr : r ∈ interior I) (x : X) :
      HasDerivAt (fun j => Family.integrand (u := u) (F := F) p j x) (g r x) r := by
    have h := ((a.diffLog r hr x).hasDerivAt.exp).mul
      ((a.diff r hr x).hasDerivAt.rpow_const (.inr hp))
    convert h using 1
    · rfl
    · unfold g speed
      ring
  have h := integral_deriv (ν := ν) (a.toFamily.continuous_integrand p hp₀) hg hd ht
  have hc := slice a.logs (interior_subset ht)
  have hv := slice hu ht
  have h₁ : Continuous (fun x => u t x ^ (p-1) * speed u t x) := ((hv.rpow_const (p := p-1) fun _ => .inr (sub_nonneg.mpr hp)).mul
    (slice a.velocity ht))
  have h₂ : Continuous (fun x => u t x ^ p * speed F t x) := ((hv.rpow_const (p := p) fun _ => .inr hp₀).mul (slice a.variation ht))
  have hr : rate (μ t) p (u t) (speed u t) (speed F t) = ∫ x, g t x ∂ν := by
    have hv' : IsFiniteMeasure (μ t) := by
      rw [a.density t (interior_subset ht)]
      exact isFiniteMeasure_withDensity_ofReal
        (hc.rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2
    have ii {f : X → ℝ} (cf : Continuous f) : Integrable f (μ t) :=
      cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold rate
    rw [← integral_const_mul, ← integral_add ((ii h₁).const_mul p) (ii h₂),
      a.density t (interior_subset ht), integral_exp_density hc]
  rw [hr]
  exact h.congr_of_eventuallyEq (by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with r hr'
    exact a.toFamily.equal p hr')

end Moving

variable {m : Measure X} [IsFiniteMeasure m] {v L D A B J : X → ℝ}

/-- Spatial data for two applications of Green's identity. L and D
denote Δu and ΔF. A, B and J are the squares and signed pairing of
their first derivatives. -/
structure Spatial (m : Measure X) (v L D A B J : X → ℝ) : Prop where
  values : Continuous v
  nonneg : ∀ x, 0 ≤ v x
  lap : Continuous L
  lapLog : Continuous D
  grad : Continuous A
  gradLog : Continuous B
  pair : Continuous J
  energy : ∀ x, 0 ≤ A x
  energyLog : ∀ x, 0 ≤ B x
  gram : ∀ x, J x ^ 2 ≤ A x * B x
  green : Green m v L A
  logGreen : Green m v D J

namespace Spatial
variable (a : Spatial m v L D A B J)
include a

/-- The signed flux from the volume variation costs one Cauchy–Schwarz
inequality, with no dimension-dependent factor. -/
theorem flux (hp : 1 < p) (hv : (∀ x, 0 < v x) ∨ 2 ≤ p) :
    (∫ x, v x ^ (p-1) * J x ∂m)^2 ≤
      (∫ x, v x ^ (p-2) * A x ∂m) * (∫ x, v x ^ p * B x ∂m) := by
  have cp (r : ℝ) (h : p-2 ≤ r) : Continuous (fun x => v x ^ r) :=
    a.values.rpow_const fun x => hv.imp (fun ht => (ht x).ne') (fun hq => by linarith)
  have hi {f : X → ℝ} (hf : Continuous f) : Integrable f m :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine integral_gram (hi ((cp _ le_rfl).mul a.grad)) (hi ((cp p (by linarith)).mul a.gradLog))
    (hi ((cp (p-1) (by linarith)).mul a.pair))
    (fun x => mul_nonneg (Real.rpow_nonneg (a.nonneg x) _) (a.energy x))
    (fun x => mul_nonneg (Real.rpow_nonneg (a.nonneg x) _) (a.energyLog x)) ?_
  intro x
  rw [mul_pow, mul_mul_mul_comm (v x ^ (p-2)), ← Real.rpow_add' (a.nonneg x)
    (by linarith : p-2+p ≠ 0), show p-2+p = (p-1)+(p-1) by ring,
    Real.rpow_add' (a.nonneg x) (by linarith : p-1+(p-1) ≠ 0), ← sq]
  exact mul_le_mul_of_nonneg_left (a.gram x) (sq_nonneg _)

/-- The two signed integrations by parts. For strictly positive tests
p > 1 suffices. At zeros no singular continuity is assumed for p < 2. -/
theorem balance {du dF : X → ℝ} (hp : 1 < p) (hv : (∀ x, 0 < v x) ∨ 2 ≤ p)
    (cu : Continuous du) (cf : Continuous dF) :
    rate m p v du dF / p = -(p-1) * (∫ x, v x ^ (p-2) * A x ∂m) +
      (∫ x, v x ^ (p-1) * (du x - L x) ∂m) -
      (∫ x, v x ^ (p-1) * J x ∂m) + (∫ x, v x ^ p * (dF x - D x) ∂m)/p := by
  have h₁ : (∫ x, v x ^ (p-1) * L x ∂m) = -(p-1) * ∫ x, v x ^ (p-2) * A x ∂m := by
    rcases hv with h | h
    · simpa only [show p-1-1 = p-2 by ring] using a.green.rpow a.values h (p-1)
    · linarith only [a.green.power a.values h]
  have h₂ : (∫ x, v x ^ p * D x ∂m) = -p * ∫ x, v x ^ (p-1) * J x ∂m := by
    have h := a.logGreen.power a.values (show 2 ≤ p+1 by linarith)
    rw [add_sub_cancel_right, show p+1-2 = p-1 by ring] at h
    linarith only [h]
  have hi (r : ℝ) (hr : 0 ≤ r) {f : X → ℝ} (hf : Continuous f) :
      Integrable (fun x => v x ^ r * f x) m :=
    ((a.values.rpow_const (p := r) fun _ => .inr hr).mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₀ := zero_lt_one.trans hp
  have h₃ := sub_nonneg.mpr hp.le
  simp only [mul_sub, rate]
  rw [integral_sub (hi _ h₃ cu) (hi _ h₃ a.lap),
    integral_sub (hi _ h₀.le cf) (hi _ h₀.le a.lapLog), h₁, h₂,
    add_div, sub_div, mul_div_cancel_left₀ _ h₀.ne', neg_mul p, neg_div,
    mul_div_cancel_left₀ _ h₀.ne']
  ring

/-- Undivided identity for nonnegative energy tests, including the
points where u vanishes. -/
theorem undivided {du dF : X → ℝ} (hp : 2 ≤ p) (cu : Continuous du) (cf : Continuous dF) :
    rate m p v du dF + (∫ x, p*(p-1)*v x ^ (p-2)*A x ∂m) =
      ∫ x, p*v x ^ (p-1)*(du x - L x - J x) + v x ^ p*(dF x - D x) ∂m := by
  have h₁ : 1 < p := by linarith
  have h₀ := zero_lt_one.trans h₁
  have hb := a.balance h₁ (.inr hp) cu cf
  have h := (div_eq_iff h₀.ne').mp hb
  have hi (r : ℝ) (hr : 0 ≤ r) {f : X → ℝ} (hf : Continuous f) :
      Integrable (fun x => v x ^ r * f x) m :=
    ((a.values.rpow_const (p := r) fun _ => .inr hr).mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h' := sub_nonneg.mpr h₁.le
  have ia := hi _ h' (cu.sub a.lap)
  have ij := hi _ h' a.pair
  have ib := hi _ h₀.le (cf.sub a.lapLog)
  simp only [Pi.sub_apply] at ia ib
  simp only [mul_assoc, integral_const_mul]
  rw [integral_add, integral_const_mul]
  · simp only [mul_sub (v _ ^ (p-1)) (_ - _) (J _)]
    rw [integral_sub ia ij, h, add_mul, div_mul_cancel₀ _ h₀.ne']
    ring
  · simp only [mul_sub (v _ ^ (p-1)) (_ - _) (J _)]
    exact (ia.sub ij).const_mul p
  · exact ib

end Spatial

end Kahler.TimeIntegral
