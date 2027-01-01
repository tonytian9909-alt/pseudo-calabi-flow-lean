module

public import Kahler.Energy.CoverAubin
public import Kahler.CoverPressureTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Control of the Ricci term in the Mabuchi functional

The form bound is fixed before choosing a potential. The integral of
the trace against the potential is computed by parts, so no uniform
equivalence of the two metrics is needed.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u v : a.Potential} {φ ψ : M → ℝ}

theorem Represents.trace_segment (h : b.Represents u φ) {t : ℝ} (ht : t ∈ Icc 0 1)
    (x : M) :
    Wedge.trace (b.frame (b.segment u t) x).w =
      (Fintype.card ι : ℝ) - t * (b.segment u t).laplacian φ x := by
  let v := b.segment u t
  have hp : a.Twice φ := fun i => (h.smooth i).of_le (by norm_num)
  have e : v.laplacian (t • φ) x = t * v.laplacian φ x := by
    simpa only [zero_mul, add_zero] using! v.laplacian_linear hp hp t 0 x
  have z := (h.segment ht).laplacian x
  have val : (b.frame v x).T 0 = (Wedge.trace (b.frame v x).w : ℂ) := (b.frame v x).value
  rw [val, Complex.ofReal_re] at z
  rw [← e, z, sub_sub_cancel]

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- The Ricci form is that of b, even when integrating from u to v. -/
def ricciPrimitive (b u v : a.Potential) (φ : M → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ x, φ x * (b.frame (u.segment v t) x).traceRicci
    ∂(u.segment v t).probability ν

include w

theorem Represents.trace_integral (h : b.Represents u φ)
    {t : ℝ} (ht : t ∈ Icc 0 1) (D : ℝ) :
    (∫ x, (D - φ x) * Wedge.trace (b.frame (b.segment u t) x).w
      ∂(b.segment u t).probability ν) =
    (Fintype.card ι : ℝ) * (D - b.segmentMean ν u φ t) -
      t * (b.segment u t).dirichlet ν φ := by
  let v := b.segment u t
  let n : ℝ := Fintype.card ι
  have hp : a.Twice φ := fun i => (h.smooth i).of_le (by norm_num)
  have i {f : M → ℝ} (hf : Continuous f) : Integrable f (v.probability ν) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cp := a.continuous_test hp
  have cl := v.continuous_laplacian hp
  have ip : Integrable (fun x => D - φ x) (v.probability ν) :=
    i (continuous_const.sub cp)
  have il : Integrable (fun x => φ x * v.laplacian φ x) (v.probability ν) := i (cp.mul cl)
  have iz : Integrable (fun x => D * v.laplacian φ x - φ x * v.laplacian φ x)
      (v.probability ν) := ((i cl).const_mul D).sub il
  have e (x : M) : (D - φ x) * Wedge.trace (b.frame (b.segment u t) x).w =
      n * (D - φ x) - t * (D * v.laplacian φ x - φ x * v.laplacian φ x) := by
    rw [h.trace_segment ht]
    unfold n v
    ring
  simp_rw [e]
  rw [integral_sub (ip.const_mul n) (iz.const_mul t), integral_const_mul, integral_const_mul,
    integral_sub (integrable_const _) (i cp), integral_const, probReal_univ, one_smul,
    integral_sub ((i cl).const_mul D) il, integral_const_mul, v.mean_lap w ν hp, mul_zero,
    zero_sub, ← v.pairing_self w ν hp]
  rfl

omit w in
private theorem unit_bound {z : ℝ → ℝ} {C : ℝ} (h : ∀ t ∈ Icc 0 1, ‖z t‖ ≤ C) :
    |∫ t in (0 : ℝ)..1, z t| ≤ C := by
  have p : ∀ t ∈ uIoc (0 : ℝ) 1, ‖z t‖ ≤ C := by
    rw [uIoc_of_le zero_le_one]
    exact fun t ht => h t (Ioc_subset_Icc_self ht)
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const p

theorem Represents.ricciPrimitive_bound (h : b.Represents u φ) {L S : ℝ} (hl : 0 ≤ L)
    (ric : ∀ (v : a.Potential) x,
      |(b.frame v x).traceRicci| ≤ L * Wedge.trace (b.frame v x).w)
    (hs : 0 ≤ S) (sup : ∀ x, φ x ≤ S) :
    |b.ricciPrimitive ν b u φ| ≤ L * (Fintype.card ι : ℝ) *
      (2 * S - ∫ x, φ x ∂u.probability ν) := by
  have hp : a.Twice φ := fun i => (h.smooth i).of_le (by norm_num)
  apply unit_bound
  intro t it
  let v := b.segment u t
  have ct : Continuous (fun x => Wedge.trace (b.frame v x).w) := by
    unfold v
    simp_rw [h.trace_segment it]
    exact continuous_const.sub (continuous_const.mul (v.continuous_laplacian hp))
  have iz : Integrable (fun x => (2 * S - φ x) * Wedge.trace (b.frame v x).w)
      (v.probability ν) :=
    ((continuous_const.sub (a.continuous_test hp)).mul ct).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (norm_integral_le_of_norm_le (iz.const_mul L) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, mul_left_comm L]
    have hp' : |φ x| ≤ 2 * S - φ x := abs_le.mpr
      ⟨by linarith only [hs], by linarith only [sup x]⟩
    exact mul_le_mul hp' (ric v x) (abs_nonneg _) ((abs_nonneg _).trans hp')
  · unfold v
    rw [integral_const_mul, h.trace_integral w ν it, mul_assoc L]
    have z := (h.segmentMean_antitone w ν).2 it (right_mem_Icc.mpr zero_le_one) it.2
    simp only [segmentMean, segment_one] at z
    apply mul_le_mul_of_nonneg_left _ hl
    exact (sub_le_self _ (mul_nonneg it.1 (v.dirichlet_nonneg ν φ))).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left z _) (Nat.cast_nonneg _))

omit w [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M] in
theorem Represents.between (h : b.Represents u φ) (k : b.Represents v ψ)
    {r : ℝ} (hr : r ∈ Icc 0 1) :
    b.Represents (u.segment v r) ((1 - r) • φ + r • ψ) := by
  intro i y hy
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ← h i _ hy, ← k i _ hy, u.segment_v v hr]
  ring

theorem Represents.ricci_test_bound {z : a.Potential} {χ f : M → ℝ} (kz : b.Represents z χ)
    {L S : ℝ} (ric : ∀ (g : a.Potential) x,
      |(b.frame g x).traceRicci| ≤ L * Wedge.trace (b.frame g x).w)
    (hs : 0 ≤ S) (sup : ∀ x, |f x| ≤ S) :
    ‖∫ x, f x * (b.frame z x).traceRicci ∂z.probability ν‖ ≤ L * (Fintype.card ι : ℝ) * S := by
  have hp : a.Twice χ := fun i => (kz.smooth i).of_le (by norm_num)
  have e (x) : Wedge.trace (b.frame z x).w =
      (Fintype.card ι : ℝ) - z.laplacian χ x := by
    have val : (b.frame z x).T 0 = (Wedge.trace (b.frame z x).w : ℂ) := (b.frame z x).value
    rw [kz.laplacian, val, Complex.ofReal_re, sub_sub_cancel]
  have il : Integrable (z.laplacian χ) (z.probability ν) :=
    (z.continuous_laplacian hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iz : Integrable (fun x => Wedge.trace (b.frame z x).w) (z.probability ν) := by
    simp_rw [e]
    exact (integrable_const _).sub il
  refine (norm_integral_le_of_norm_le ((iz.const_mul L).const_mul S) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (sup x) (ric z x) (abs_nonneg _) hs
  · rw [integral_const_mul, integral_const_mul]
    simp_rw [e]
    rw [integral_sub (integrable_const _) il, integral_const, probReal_univ, one_smul,
      z.mean_lap w ν hp, sub_zero, mul_comm S]

theorem Represents.ricciPrimitive_lipschitz (h : b.Represents u φ) (k : b.Represents v ψ)
    {L S : ℝ} (ric : ∀ (z : a.Potential) x,
      |(b.frame z x).traceRicci| ≤ L * Wedge.trace (b.frame z x).w)
    (hs : 0 ≤ S) (sup : ∀ x, |ψ x - φ x| ≤ S) :
    |b.ricciPrimitive ν u v (ψ - φ)| ≤ L * (Fintype.card ι : ℝ) * S :=
  unit_bound fun _ ht => (h.between k ht).ricci_test_bound w ν ric hs sup

end Kahler.ComplexCover.Potential
