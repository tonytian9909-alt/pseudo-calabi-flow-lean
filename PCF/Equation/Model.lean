module

public import PCF.Equation.Pressure
public import PCF.Continuation.PressureModulus
public import PCF.C0Estimate.Weighted
public import PCF.C0Estimate.MomentOrder
import Mathlib.Tactic.Linarith

/-!
# Normalized solutions and the common finite-time estimates

H represents potentials normalized by E = 0. X is the background manifold.
Theorem 6.2 is uniform over solutions for each real p > 1. The
waiting-time estimate and Proposition 6.7 use its p = 2 specialization.
-/

@[expose] public section
noncomputable section
namespace PCF.Flow
open Set

structure Model (H X : Type*) extends Pressure H X where
  potential : H → X → ℝ
  smooth : (ℝ → H) → Set ℝ → Prop
  mabuchi : H → ℝ
  A : ℝ
  positive : 0 < A

namespace Model
variable {H X : Type*} (m : Model H X)

/-- Moving probability average. -/
def moving (h : H) (f : X → ℝ) : ℝ :=
  m.mean (fun x => Real.exp (m.F h x) * f x)

/-- Entropy with V = 1. -/
def entropy (h : H) : ℝ := m.mean (fun x => Real.exp (m.F h x) * m.F h x)
/-- J + entropy in the E = 0 normalization. -/
def S (h : H) : ℝ := m.mean (m.potential h) + m.entropy h

/-- (6.2), valid only at times in the specified interval. -/
def Solution (φ : ℝ → H) (I : Set ℝ) : Prop :=
  m.smooth φ I ∧ ∀ t ∈ I, ∀ x,
    HasDerivWithinAt (fun s => m.potential (φ s) x)
      (PCF.velocity (m.F (φ t) x) (m.P (φ t) x) (m.entropy (φ t))) I t

/-- Unweighted integral in (6.13). -/
def momentAt (p : ℝ) (h : H) : ℝ := m.mean (fun x => Real.exp (p * m.F h x))

def weightDensity (p : ℝ) (h : H) (x : X) : ℝ :=
  Real.exp (momentExponent m.A p (m.F h x) (m.potential h x))

/-- I_p in (6.14), always measured in the background probability volume. -/
def weightedAt (p : ℝ) (h : H) : ℝ := m.mean (m.weightDensity p h)

def logIAt (p : ℝ) (h : H) : ℝ := Real.log (m.weightedAt p h)

/-- The continuation and change of coordinates use only the second moment. -/
def moment := m.momentAt 2
def weighted := m.weightedAt 2
def logI := m.logIAt 2

def FBound (U : Set H) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ h ∈ U, ∀ x, |m.F h x| ≤ B

/-- Union of [j+a, j+2) in the respective pulled-back coordinates. -/
def late (ψ : ℕ → ℝ → H) (a : ℝ) : Set H :=
  {h | ∃ j : ℕ, ∃ t : ℝ, (j : ℝ) + a ≤ t ∧ t < (j : ℝ) + 2 ∧ ψ j t = h}

end Model
open Model
variable {H X : Type*} {m : Model H X}

/-- General compact case of arXiv:2610.34340v1, Proposition 3.2. -/
def Waiting (m : Model H X) : Prop :=
  ∀ B L δ : ℝ, 0 < B → 0 < δ → δ < L →
    ∃ K : ℝ, ∀ φ I, m.Solution φ I → ∀ s, Icc s (s+L) ⊆ I →
      (∀ t ∈ Icc s (s+L), m.moment (φ t) ≤ B) →
        ∀ t ∈ Icc (s+δ) (s+L), ∀ x, |m.F (φ t) x| ≤ K

/-- Estimates through (6.25) for one order. No waiting-time or
continuation theorem is needed to control the density moments. -/
structure MomentEstimates (m : Model H X) (p : ℝ) where
  order : 1 < p
  Y : H → ℝ
  C : ℝ
  cpos : 0 < C
  lower : ∀ h, 0 ≤ m.S h
  compare : ∀ h, 1 + m.S h ≤ Y h ∧ Y h ≤ C * (1 + m.S h)
  growth : ∀ φ I, m.Solution φ I → ∀ s t, Icc s t ⊆ I →
    ContinuousOn (Y ∘ φ) (Icc s t) ∧
      ∀ r ∈ Ioo s t, ∃ d, HasDerivAt (Y ∘ φ) d r ∧ d ≤ C * Y (φ r)
  /-- Weighted differential inequality (6.25), including the difficult (6.19). -/
  differential : ∀ B : ℝ, ∃ K : ℝ, ∀ φ I, m.Solution φ I →
    ∀ s t, Icc s t ⊆ I → (∀ r ∈ Icc s t, m.S (φ r) ≤ B) →
      ContinuousOn (m.logIAt p ∘ φ) (Icc s t) ∧ ∀ r ∈ Ioo s t,
        ∃ d, HasDerivAt (m.logIAt p ∘ φ) d r ∧ d ≤ K - m.A * m.logIAt p (φ r)
  /-- Integral comparison via sup φ ≤ J + C and nonnegative entropy. -/
  unweight : ∀ h, m.momentAt p h ≤ Real.exp (p * m.A * (m.S h + C)) * m.weightedAt p h

/-- Both long-time theorems require only the second moment. -/
structure Estimates (m : Model H X) extends MomentEstimates m 2 where
  waiting : Waiting m

namespace MomentEstimates
variable {p : ℝ}

theorem growth_bound (e : MomentEstimates m p) {φ : ℝ → H} {I : Set ℝ}
    (hφ : m.Solution φ I) {s t L b : ℝ} (hst : s ≤ t) (hI : Icc s t ⊆ I)
    (hlen : t - s ≤ L) (hs : m.S (φ s) ≤ b) :
    m.S (φ t) ≤ e.C * Real.exp (e.C * L) * (1 + b) := by
  obtain ⟨hc, hd⟩ := e.growth φ I hφ s t hI
  have h := entropy_growth_of_deriv (m.S ∘ φ) (e.Y ∘ φ) hst hc hd
    (e.compare (φ s)).2 (e.compare (φ t)).1
  have hp := e.cpos.le
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlen hp)) hp)
    (by simpa using hs) (add_nonneg zero_le_one (e.lower (φ s)))
    (mul_nonneg hp (Real.exp_pos _).le))

theorem decay (e : MomentEstimates m p) (B : ℝ) :
    ∃ C : ℝ, ∀ φ I, m.Solution φ I → ∀ s t, s ≤ t → Icc s t ⊆ I →
      (∀ r ∈ Icc s t, m.S (φ r) ≤ B) →
        m.logIAt p (φ t) ≤ Real.exp (-m.A * (t-s)) * m.logIAt p (φ s) +
          C * (1 - Real.exp (-m.A * (t-s))) := by
  obtain ⟨K, h⟩ := e.differential B
  refine ⟨K / m.A, ?_⟩
  intro φ I sol s t hst hi hb
  obtain ⟨hc, hd⟩ := h φ I sol s t hi hb
  exact logMoment_decay_of_deriv (m.logIAt p ∘ φ) m.positive hst hc hd

theorem moment_bound (e : MomentEstimates m p) {B D : ℝ} {h : H}
    (hs : m.S h ≤ B) (hl : m.logIAt p h ≤ D) :
    m.momentAt p h ≤ Real.exp (p * m.A * (B + e.C)) * Real.exp D := by
  apply (e.unweight h).trans
  have hw : m.weightedAt p h ≤ Real.exp D := Real.le_exp_of_log_le hl
  apply (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by simpa using hs)
    (mul_nonneg (zero_le_one.trans e.order.le) m.positive.le))

/-- Theorem 6.2, (6.13), uniformly over all intervals of length
at most T and all initial states with S ≤ b and log I_p ≤ D.
Neither the origin nor the endpoint needs to be fixed in advance. -/
theorem finite_bound (e : MomentEstimates m p) (T b D : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ φ I, m.Solution φ I → ∀ s t, s ≤ t → Icc s t ⊆ I →
      t - s ≤ T → m.S (φ s) ≤ b → m.logIAt p (φ s) ≤ D → m.momentAt p (φ t) ≤ K := by
  let B := e.C * Real.exp (e.C * T) * (1 + b)
  obtain ⟨C,hC⟩ := e.decay B
  refine ⟨Real.exp (p * m.A * (B + e.C)) * Real.exp (max D C),
    mul_pos (Real.exp_pos _) (Real.exp_pos _), ?_⟩
  intro φ I sol s t hst sub len hs hd
  have bound (r : ℝ) (hr : r ∈ Icc s t) : m.S (φ r) ≤ B :=
    e.growth_bound sol hr.1 ((Icc_subset_Icc_right hr.2).trans sub)
      ((sub_le_sub hr.2 (le_refl s)).trans len) hs
  apply e.moment_bound (bound t (right_mem_Icc.mpr hst))
  exact (hC φ I sol s t hst sub bound).trans
    (PCF.Estimates.decay_le_of_le m.positive (sub_nonneg.mpr hst)
      (hd.trans (le_max_left _ _)) (le_max_right _ _))

end MomentEstimates
end PCF.Flow
