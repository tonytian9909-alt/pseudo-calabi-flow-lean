module

public import Kahler.ChartSobolev
public import Kahler.ShrinkIntegral
import Kahler.DirectionalSobolev
import Mathlib.Tactic.Choose

/-! # From a finite sum of coordinate moments to the covariant Sobolev norm

There is no division by a coordinate derivative or by the volume of a
chart. The bound works for every positive exponent, including q below
one where neither expression need be a norm.
-/
@[expose] public section
namespace Kahler.ComplexCover.Shrink
open MeasureTheory Set Kahler.Covariant
open scoped ContDiff

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [TopologicalSpace X] [CompactSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} (r : a.Shrink)
  {q : ℝ}
local notation "W" => (ι → ℂ)

theorem scalarJetNorm_power (hb : b.Smooth) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q → ∀ φ, a.SmoothScalar φ → ∀ i,
    ∀ y ∈ closure (r.atlas.e i).source, ∀ j ≤ k, b.scalarJetNorm φ j (a.e i y) ^ q ≤
      C ^ q * ∑ l ∈ Finset.range (k+1), ‖iteratedFDeriv ℝ l (φ ∘ a.e i) y‖ ^ q := by
  choose B _ cap using fun i =>
    normInFrame_through (a.e i).open_source
      (show ContDiffOn ℝ ∞ (b.realChart i) (a.e i).source from
        fun _ hy => (hb.realChart_at hy).contDiffWithinAt)
      (fun _ hy => (b.realChart_metric hy).2)
      (r.compact_source i).1 (r.compact_source i).2 (scalarTensor W) k
  obtain ⟨D,le⟩ := (finite_range B).bddAbove
  let C := max 0 D
  have nn : 0 ≤ C := le_max_left _ _
  refine ⟨C,nn,fun q hq φ sf i y hy j hj => ?_⟩
  let Z := fun l => ‖iteratedFDeriv ℝ l (φ ∘ a.e i) y‖ ^ q
  let S := ∑ l ∈ Finset.range (k+1), Z l
  have nonneg (l) (_ : l ∈ Finset.range (k+1)) : 0 ≤ Z l :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hs : 0 ≤ S := Finset.sum_nonneg nonneg
  have bound : DerivativeBoundAt (φ ∘ a.e i) k y (S ^ q⁻¹) :=
    fun l hl => (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) hs hq).mpr
      (Finset.single_le_sum nonneg (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))
  have mem := (r.compact_source i).2 hy
  obtain ⟨e,he⟩ := b.exists_frame mem
  have cmp := (Potential.scalarJetNorm_chart hb sf mem he j).trans_le
    ((cap i _ (sf i) y hy _ bound _ he j hj).trans
      (mul_le_mul_of_nonneg_right ((le (mem_range_self i)).trans (le_max_right 0 D)) bound.nonneg))
  exact (Real.rpow_le_rpow (b.scalarJetNorm_nonneg _ _ _) cmp hq.le).trans_eq (by
    rw [Real.mul_rpow nn bound.nonneg, Real.rpow_inv_rpow hs hq.ne'])

variable [MeasurableSpace X] [BorelSpace X]
local notation "μ" => (MeasureTheory.volume : Measure W)

theorem moment_le_chart_sum (hb : b.Smooth) (k : ℕ) (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ, a.SmoothScalar φ → ∀ j ≤ k,
      moment b.riemannianVolume q (b.scalarJetNorm φ j) ≤ C * r.jetMoment μ k q φ := by
  obtain ⟨D,hd,compare⟩ := r.integral_le_chart_sum b
  obtain ⟨A,ha,power⟩ := r.scalarJetNorm_power hb k
  refine ⟨D * A ^ q, mul_nonneg hd (Real.rpow_nonneg ha _),fun φ sf j hj => ?_⟩
  have est := compare (fun x => b.scalarJetNorm φ j x ^ q)
    ((Potential.continuous_scalarJetNorm hb sf j).rpow_const fun _ => .inr hq.le)
    (fun _ => Real.rpow_nonneg (b.scalarJetNorm_nonneg _ _ _) _)
  refine est.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hd
  unfold jetMoment
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨compact,sub⟩ := r.compact_source i
  let g := fun l y => ‖iteratedFDeriv ℝ l (φ ∘ a.e i) y‖ ^ q
  have int (l) (_ : l ∈ Finset.range (k+1)) :
      Integrable (g l) ((μ).restrict (closure (r.atlas.e i).source)) :=
    smooth_moment_integrable μ (a.e i).open_source compact sub hq (sf i) l
  rw [← integral_finsetSum _ int, ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ =>
    Real.rpow_nonneg (b.scalarJetNorm_nonneg _ _ _) _)
    ((integrable_finsetSum _ int).const_mul _) ((ae_restrict_mem compact.measurableSet).mono
      fun y hy => power q hq φ sf i y hy j hj)

theorem covariant_le_jetMoment (hb : b.Smooth) (k : ℕ) (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ, a.SmoothScalar φ →
      b.covariantSobolev k q φ ≤ C * (r.jetMoment μ k q φ) ^ q⁻¹ := by
  obtain ⟨A,ha,cap⟩ := r.moment_le_chart_sum hb k hq
  refine ⟨((k+1 : ℕ) : ℝ) * A ^ q⁻¹,
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg ha _),fun φ sf => ?_⟩
  have nn : 0 ≤ r.jetMoment μ k q φ := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have single (j) (hj : j ∈ Finset.range (k+1)) :=
    Real.rpow_le_rpow (moment_nonneg _ _ (b.scalarJetNorm_nonneg _ _))
      (cap φ sf j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (inv_nonneg.mpr hq.le)
  exact (Finset.sum_le_sum single).trans_eq (by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.mul_rpow ha nn, mul_assoc])

end Kahler.ComplexCover.Shrink
