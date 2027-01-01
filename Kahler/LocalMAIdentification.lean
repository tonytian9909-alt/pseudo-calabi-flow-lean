module

public import Kahler.CapacityAffine
public import Kahler.LocalMACapacity
public import Kahler.LocalMAAffine
import Kahler.LocalMeasureExt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniqueness and affine covariance of the local operator

Identify measures by compactly supported smooth tests. The common
approximating sequence is constructed separately near each support.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open Set MeasureTheory Filter
open scoped ContDiff Topology

variable {m : ℕ} {Ω : Set (Fin m → ℂ)} {v : Ω → ℝ} {μ ν : Measure Ω}
  {MA MB : (Ω → ℝ) → Measure Ω}

theorem IsLocalMA.affine (a : IsLocalMA v μ) (op : IsOpen Ω) (hv : CapacityTest (psh Ω) v)
    {s d : ℝ} (hs : 0 < s) (b : IsLocalMA (fun x => s * v x + d) ν) :
    ν = ENNReal.ofReal (s^m) • μ := by
  let := a.locallyFinite
  let := b.locallyFinite
  let := μ.isLocallyFiniteMeasure_smul (ENNReal.ofReal_ne_top (r := s^m))
  apply local_measure_ext op
  intro f reg cp supp
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  obtain ⟨K,ck,near,sub⟩ := exists_compact_between cp op supp
  obtain ⟨g,t,ok,lim⟩ := hv.decreasing volume op ck sub
  refine a.affine_pairing hs b ck sub (fun j x => g j x + t j)
    (fun j => (ok j).1.add contDiff_const) (fun j => ?_) ?_ reg near
  · simpa only [one_mul] using (ok j).2.1.const_mul_add zero_lt_one (t j)
  · intro x hx
    exact ⟨(lim x (interior_subset hx)).1.antitone,(lim x (interior_subset hx)).2⟩

theorem LocalOperator.affineScaling (ma : LocalOperator Ω MA) (op : IsOpen Ω) :
    AffineScaling (psh Ω) MA m := by
  intro v hv s d hs
  obtain ⟨p,bd⟩ := hv.affine hs d
  exact (ma.test v hv).affine op hv hs (ma _ p bd)

theorem IsLocalMA.unique (a : IsLocalMA v μ) (op : IsOpen Ω) (hv : CapacityTest (psh Ω) v)
    (b : IsLocalMA v ν) : μ = ν := by
  let := a.locallyFinite
  let := b.locallyFinite
  apply local_measure_ext op
  intro f reg cp supp
  obtain ⟨K,ck,near,sub⟩ := exists_compact_between cp op supp
  obtain ⟨_,_,lim⟩ := hv.smooth_pairings op ck sub
  exact tendsto_nhds_unique (lim μ a f reg near) (lim ν b f reg near)

/-- A symmetric bound of positive radius gives a unit-interval test.
The same normalization is used in identification and on sets of zero capacity. -/
theorem psh.normalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {f : U → ℝ} {C : ℝ} (p : psh U f)
    (pos : 0 < C) (bound : ∀ x, |f x| ≤ C) :
    CapacityTest (psh U) (fun x => (f x + C) / (2*C)) := by
  have hs := mul_pos zero_lt_two pos
  constructor
  · simp_rw [div_eq_inv_mul, mul_add]
    exact p.const_mul_add bound (inv_pos.mpr hs).le _
  intro x
  obtain ⟨lo,hi⟩ := abs_le.mp (bound x)
  exact ⟨div_nonneg (by linarith only [lo]) hs.le,
    (div_le_one hs).mpr (by linarith only [hi])⟩

/-- Values on functions outside the bounded PSH class are immaterial. -/
theorem LocalOperator.congr (ma : LocalOperator Ω MA) (mb : LocalOperator Ω MB)
    (op : IsOpen Ω) (p : psh Ω v) (bd : ∃ C : ℝ, ∀ x, |v x| ≤ C) : MA v = MB v := by
  obtain ⟨C,hC⟩ := bd
  let R := |C| + 1
  have hr : 0 < R := by unfold R; positivity
  have hs : 0 < 2*R := by positivity
  let u : Ω → ℝ := fun x => (v x + R) / (2*R)
  have hu : CapacityTest (psh Ω) u :=
    p.normalize hr (fun x => (hC x).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))
  have eq := (ma.test u hu).unique op hu (mb.test u hu)
  have recover : (fun x => 2*R * u x + -R) = v := by
    funext x
    unfold u
    rw [mul_div_cancel₀ _ hs.ne', add_neg_cancel_right]
  have shift (mc : (Ω → ℝ) → Measure Ω) (h : LocalOperator Ω mc) :
      mc v = ENNReal.ofReal ((2*R)^m) • mc u := by
    simpa only [recover] using h.affineScaling op u hu _ (-R) hs
  rw [shift MA ma,shift MB mb,eq]

theorem LocalOperator.capacity_eq (ma : LocalOperator Ω MA) (mb : LocalOperator Ω MB)
    (op : IsOpen Ω) (F : Set Ω) :
    relativeCapacity (psh Ω) MA F = relativeCapacity (psh Ω) MB F := by
  have eq (v : Ω → ℝ) (hv : CapacityTest (psh Ω) v) :=
    (ma.test v hv).unique op hv (mb.test v hv)
  unfold relativeCapacity
  congr 1
  ext c
  exact exists_congr fun v => and_congr_right fun hv => by rw [eq v hv]

end Kahler.InverseCapacity
