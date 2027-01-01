module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Uniform spatial Hölder estimates and signed difference quotients

A coordinate bound controls the function and each ordered directional
derivative, using unit or shorter vectors. Hölder continuity in space
is included at every order. This pointwise formulation is convenient
for passing to limits without a loss of exponent in the bound.
-/
@[expose] public section
noncomputable section
namespace Kahler.Spatial
open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U V : Set E} {α K L ρ : ℝ} {v x y : E} {f g : E → ℝ} {k : ℕ}

/-- The advantage of using this representative over a different mean
value point at each base point is that spatial differences commute. -/
def quotient (f : E → ℝ) (v : E) (ρ : ℝ) (x : E) :=
  ρ⁻¹ * (f (x + ρ • v) - f x)

structure Zero (α : ℝ) (U : Set E) (f : E → ℝ) (K : ℝ) : Prop where
  sup : ∀ x ∈ U, |f x| ≤ K
  holder : ∀ x ∈ U, ∀ y ∈ U, |f x - f y| ≤ K * ‖x-y‖ ^ α

def Bound (α : ℝ) (U : Set E) (K : ℝ) : ℕ → (E → ℝ) → Prop
  | 0, f => Zero α U f K
  | k+1, f => Zero α U f K ∧ ∀ v : E, ‖v‖ ≤ 1 → ∃ g : E → ℝ,
      (∀ x ∈ U, HasLineDerivAt ℝ f (g x) x v) ∧ Bound α U K k g

theorem Bound.zero (h : Bound α U K k f) : Zero α U f K := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

omit [NormedSpace ℝ E] in
theorem Zero.mono (h : Zero α U f K) (sub : V ⊆ U) (le : K ≤ L) : Zero α V f L :=
  ⟨fun _ hx => (h.sup _ (sub hx)).trans le,
    fun _ hx _ hy => (h.holder _ (sub hx) _ (sub hy)).trans
      (mul_le_mul_of_nonneg_right le (Real.rpow_nonneg (norm_nonneg _) _))⟩

theorem Bound.mono (h : Bound α U K k f) (sub : V ⊆ U) (le : K ≤ L) :
    Bound α V L k f := by
  induction k generalizing f with
  | zero => exact h.zero.mono sub le
  | succ k ih =>
    refine ⟨h.zero.mono sub le, fun v hv => ?_⟩
    obtain ⟨g, hg, hb⟩ := h.2 v hv
    exact ⟨g, fun x hx => hg _ (sub hx), ih hb⟩

/-- A displacement is allowed only if the full line segment remains
in the coordinate region. -/
def Fits (U : Set E) (x v : E) (ρ : ℝ) : Prop :=
  ∀ r ∈ Icc (0:ℝ) 1, x + r • (ρ • v) ∈ U

theorem Fits.start (h : Fits U x v ρ) : x ∈ U := by
  simpa only [zero_smul, add_zero] using h 0 (left_mem_Icc.mpr zero_le_one)

theorem Fits.stop (h : Fits U x v ρ) : x + ρ • v ∈ U := by
  simpa only [one_smul] using h 1 (right_mem_Icc.mpr zero_le_one)

theorem segment_derivative {r : ℝ} (d : HasLineDerivAt ℝ f (g (x + r • (ρ • v)))
    (x + r • (ρ • v)) v) :
    HasDerivAt (fun s : ℝ => f (x + s • (ρ • v))) (ρ * g (x + r • (ρ • v))) r := by
  have h : HasDerivAt (fun s : ℝ => f (x + r • (ρ • v) + s • (ρ • v)))
      (ρ * g (x + r • (ρ • v))) (r - r) := by
    rw [sub_self]
    exact d.smul ρ
  simpa only [add_assoc, ← add_smul, add_sub_cancel] using! h.comp_sub_const r r

theorem mean (d : ∀ z ∈ U, HasLineDerivAt ℝ f (g z) z v)
    (h : Fits U x v ρ) (hρ : ρ ≠ 0) :
    ∃ r ∈ Ioo (0:ℝ) 1, quotient f v ρ x = g (x + r • (ρ • v)) := by
  have dh (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) := segment_derivative (d _ (h r hr))
  obtain ⟨r, hr, e⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun r hr => (dh r hr).continuousAt.continuousWithinAt) (fun r hr => dh r (Ioo_subset_Icc_self hr))
  simp only [one_smul, zero_smul, add_zero, sub_zero, div_one] at e
  exact ⟨r, hr, by rw [quotient, ← e, inv_mul_cancel_left₀ hρ]⟩

/-- The two base points use the same displacement and mean-value parameter. -/
theorem mean_sub (d : ∀ z ∈ U, HasLineDerivAt ℝ f (g z) z v)
    (hx : Fits U x v ρ) (hy : Fits U y v ρ) (hρ : ρ ≠ 0) :
    ∃ r ∈ Ioo (0:ℝ) 1, quotient f v ρ x - quotient f v ρ y =
      g (x + r • (ρ • v)) - g (y + r • (ρ • v)) := by
  let G (s : ℝ) := f (x + s • (ρ • v)) - f (y + s • (ρ • v))
  have dh (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      HasDerivAt G (ρ * (g (x + r • (ρ • v)) - g (y + r • (ρ • v)))) r := by
    rw [mul_sub]
    exact (segment_derivative (d _ (hx r hr))).sub (segment_derivative (d _ (hy r hr)))
  obtain ⟨r, hr, e⟩ := exists_hasDerivAt_eq_slope G _ zero_lt_one
    (fun r hr => (dh r hr).continuousAt.continuousWithinAt) (fun r hr => dh r (Ioo_subset_Icc_self hr))
  simp only [G, one_smul, zero_smul, add_zero, sub_zero, div_one] at e
  rw [sub_sub_sub_comm] at e
  exact ⟨r, hr, by rw [quotient, quotient, ← mul_sub, ← e, inv_mul_cancel_left₀ hρ]⟩

theorem Zero.quotient_bound (h : Zero α U g K)
    (d : ∀ z ∈ U, HasLineDerivAt ℝ f (g z) z v)
    (fits : ∀ x ∈ V, Fits U x v ρ) (hρ : ρ ≠ 0) :
    Zero α V (quotient f v ρ) K := by
  constructor
  · intro x hx
    obtain ⟨r, hr, e⟩ := mean d (fits x hx) hρ
    exact (congrArg abs e).le.trans (h.sup _ (fits x hx r (Ioo_subset_Icc_self hr)))
  · intro x hx y hy
    obtain ⟨r, hr, e⟩ := mean_sub d (fits x hx) (fits y hy) hρ
    have h' := h.holder _ (fits x hx r (Ioo_subset_Icc_self hr)) _
      (fits y hy r (Ioo_subset_Icc_self hr))
    rwa [← e, add_sub_add_right_eq_sub] at h'

theorem Bound.quotient_bound (h : Bound α U K (k+1) f) (hv : ‖v‖ ≤ 1)
    (fits : ∀ x ∈ V, Fits U x v ρ) (hρ : ρ ≠ 0) :
    Bound α V K k (quotient f v ρ) := by
  induction k generalizing f with
  | zero =>
    obtain ⟨g, d, b⟩ := h.2 v hv
    exact b.zero.quotient_bound d fits hρ
  | succ k ih =>
    obtain ⟨g, d, b⟩ := h.2 v hv
    refine ⟨b.zero.quotient_bound d fits hρ, fun w hw => ?_⟩
    obtain ⟨u, du, bu⟩ := h.2 w hw
    refine ⟨quotient u v ρ, fun x hx => ?_, ih bu⟩
    have l := du _ (fits x hx).start
    have r := du _ (fits x hx).stop
    unfold HasLineDerivAt at l r ⊢
    simpa only [quotient, Pi.sub_apply, add_right_comm x (ρ • v)] using!
      ((r.sub l).const_mul ρ⁻¹)

theorem Bound.shift (h : Bound α U K k f) (d : E) (maps : ∀ x ∈ V, x + d ∈ U) :
    Bound α V K k (fun x => f (x + d)) := by
  have shift₀ (u : E → ℝ) (hu : Zero α U u K) : Zero α V (fun x => u (x+d)) K := by
    refine ⟨fun x hx => hu.sup _ (maps x hx), fun x hx y hy => ?_⟩
    simpa only [add_sub_add_right_eq_sub] using hu.holder _ (maps x hx) _ (maps y hy)
  induction k generalizing f with
  | zero => exact shift₀ _ h.zero
  | succ k ih =>
    refine ⟨shift₀ _ h.zero, fun v hv => ?_⟩
    obtain ⟨g, dg, bg⟩ := h.2 v hv
    refine ⟨_, fun x hx => ?_, ih bg⟩
    simpa only [HasLineDerivAt, add_right_comm x d] using dg _ (maps x hx)

theorem Bound.quotient_zero (h : Bound α U K (k+1) f) (hv : ‖v‖ ≤ 1)
    (fits : ∀ x ∈ V, Fits U x v ρ) (hρ : ρ ≠ 0) :
    Zero α V (quotient f v ρ) K := by
  obtain ⟨g, d, b⟩ := h.2 v hv
  exact b.zero.quotient_bound d fits hρ

end Kahler.Spatial
