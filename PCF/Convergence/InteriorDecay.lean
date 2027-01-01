module

public import PCF.Convergence.SmoothSubsequence
public import PCF.CkAlphaEstimate.Regularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One exponential rate after every positive waiting time

The first half of the waiting time supplies the gradient bound, the
second half supplies higher regularity. This fills the interval between
any positive cutoff and the beginning of the tail from local stability.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.ParabolicTheory
open Set

variable {H X G V Z : Type*} {m : Model H X} {q : Observables H X}
  {err : Errors H} {φ : ℝ → H} {y : H} {r s : ℝ}

/-- The exponent is uniform in the cutoff as well as the order. -/
def PositiveExponential (err : Errors H) (φ : ℝ → H) (y : H) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, r ≤ t →
    err.total k (φ t) y ≤ C * Real.exp (-δ * t)

theorem TailRate.positive (h : TailRate err φ y s)
    (early : ∀ r : ℝ, 0 < r → ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Icc r s, err.total k (φ t) y ≤ B) :
    PositiveExponential err φ y := by
  obtain ⟨δ, hd, late⟩ := h
  refine ⟨δ, hd, fun r hr k => ?_⟩
  obtain ⟨B, hb, first⟩ := early r hr k
  obtain ⟨C, _, last⟩ := late k
  obtain ⟨K, hk, both⟩ := extend_rate (f := fun t => err.total k (φ (t+r)) y)
    (s := s-r) (C := C) hd hb (fun t ht hs => first _ ⟨by linarith, by linarith⟩)
    (fun t ht => by
      rw [show t - (s-r) = t+r-s by ring]
      exact last _ (by linarith))
  refine ⟨K * Real.exp (δ*r), mul_nonneg hk (Real.exp_pos _).le, fun t ht => ?_⟩
  rw [mul_assoc, ← Real.exp_add, show δ * r + -δ * t = -δ * (t-r) by ring]
  simpa only [sub_add_cancel] using both (t-r) (sub_nonneg.mpr ht)

/-- A bounded first unit of time suffices for smooth initial data. -/
theorem PositiveExponential.exponential (h : PositiveExponential err φ y)
    (early : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 1, err.total k (φ t) y ≤ B) :
    Exponential err φ y := by
  obtain ⟨δ, hd, rate⟩ := h
  refine ⟨δ, hd, fun k => ?_⟩
  obtain ⟨B, hb, first⟩ := early k
  obtain ⟨C, hc, last⟩ := rate 1 one_pos k
  apply extend_rate (C := C) hd hb (fun t ht hs => first _ ⟨ht, hs⟩)
  intro t ht
  exact (last _ ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (sub_le_self _ zero_le_one) (neg_nonpos.mpr hd.le))) hc)

variable [PseudoMetricSpace X]

/-- Finite-time geometry on a regularized interval, with no demand on
smoothness of the data at the initial instant. -/
theorem interior_geometry (e : Estimates m) (ext : Continuation m)
    (hr : LCMA.TraceEstimate m.toFamily) (c : CriterionInputs m)
    (high : ContinuationEstimates.Higher m.criterionEquation c.norms q.size q.ellipticity)
    (sol : m.Solution φ (Ici 0)) (pos : 0 < r) (hs : 0 < s) :
    UniformGeometry q (φ '' Icc r s) := by
  let T := s + r + 1
  have ht : 0 < T := by unfold T; linarith
  have sub : Ico 0 T ⊆ Ici 0 := fun _ h => h.1
  have short := solution_restrict c.cauchy sol sub
  obtain ⟨B, hb, hf⟩ := e.finite_density ht short (ext.initialBound _ _ ht short)
  obtain ⟨_,_,_,_,_,_,smooth⟩ := c.window hr high B hb
  obtain ⟨D,W,A,R,K,est⟩ := smooth T r pos (by unfold T; linarith)
  have tail := est φ _ sol 0 (by rw [zero_add]; exact sub)
    (fun t h => hf _ ⟨t, by simpa only [zero_add] using h, rfl⟩)
  simp only [zero_add] at tail
  have bound (x) (hx : x ∈ φ '' Icc r s) : c.controlled q D W A R K x := by
    obtain ⟨t,h,rfl⟩ := hx
    exact tail t ⟨h.1, by unfold T; linarith [h.2]⟩
  exact ⟨fun k => ⟨K k,fun x hx => (bound x hx).2.2.2.2 k⟩,
    R,fun x hx => (bound x hx).2.2.2.1⟩

/-- Interior geometry controls both errors relative to a fixed cscK state.
Only the high-order bound and the pointwise metric comparison enter. -/
theorem Limits.interior_error [TopologicalSpace H] (limits : Limits m q err) (cmp : Comparison m q err)
    (e : Estimates m) (ext : Continuation m)
    (hr : LCMA.TraceEstimate m.toFamily) (c : CriterionInputs m)
    (high : ContinuationEstimates.Higher m.criterionEquation c.norms q.size q.ellipticity)
    (sol : m.Solution φ (Ici 0)) (hy : IsCscK m q y) (pos : 0 < r) (hs : 0 < s)
    (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc r s, err.total k (φ t) y ≤ B := by
  have inside : φ '' Icc r s ⊆ regular m := by
    rintro _ ⟨t,h,rfl⟩
    exact ⟨φ,_,t,sol,by rw [interior_Ici, mem_Ioi]; exact pos.trans_le h.1,rfl⟩
  have reg := interior_geometry (q := q) e ext hr c high sol pos hs
  obtain ⟨B,hb,bound⟩ := limits.high _ inside reg y hy (k+2)
  obtain ⟨K,hk,compare⟩ := cmp.metric k
  refine ⟨B + K * B,add_nonneg hb (mul_nonneg hk hb),fun t ht => ?_⟩
  have mem := mem_image_of_mem φ ht
  have h := bound _ mem
  exact add_le_add h ((compare _ (inside mem) _ hy).trans (mul_le_mul_of_nonneg_left h hk))

variable [Group G] [MulAction G H]

theorem StrongInputs.positive (a : StrongInputs G V Z m q err)
    (e : Estimates m) (ext : Continuation m)
    (hr : LCMA.TraceEstimate m.toFamily) (c : CriterionInputs m)
    (high : ContinuationEstimates.Higher m.criterionEquation c.norms q.size q.ellipticity)
    (sol : m.Solution φ (Ici 0)) (hy : IsCscK m q y) (hs : 0 < s)
    (rate : TailRate err φ y s) : PositiveExponential err φ y := by
  let := a.topology
  exact rate.positive fun _ pos => a.limits.interior_error a.compare e ext hr c high sol hy pos hs

end PCF.Flow.ParabolicTheory
