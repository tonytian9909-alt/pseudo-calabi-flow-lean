module

public import LCMA.ResolventPeak
public import LCMA.BlockNeighborhood
public import LCMA.ResolventBlocks
public import LCMA.ShiftTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The critical estimate for the actual weak shift by positive blocks

The short-scale remainder is bounded by m rⱼ times the source bound.
The cost of all earlier blocks is given by the averaged volumes at a
single pole. Localization precedes testing the weak solution. Neither
a uniform lower bound at one scale nor a heat expansion is required.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler ComplexCover MeasureTheory Set
open scoped Topology ENNReal

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (P : SlicePoisson g E Y) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)

local notation "μ" => b.probability ν
local notation "T" => fun i : ℕ => continuousResolvent w ν P (hr i)

namespace ResolventBlocks

private theorem sum_mass {f : C(X,ℝ)} (unit : (∫ y, f y ∂μ) = 1) (i m : ℕ) :
    (∫ y, resolventSum ((T) i) (r i) m f y ∂μ) = m * r i := by
  simp_rw [resolventSum,smul_apply,smul_eq_mul,DiscreteBlock.eval_sum]
  rw [integral_const_mul,integral_finsetSum _ (f := fun k y => ((T) i ^ (k+1)) f y)
    (fun k _ => (((T) i ^ (k+1)) f).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  simp only [continuousResolvent_pow_mass,unit,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

/-- Test against the original source. Only the last piece of the
telescoping identity needs its essential supremum. -/
theorem initial_pairing {f : C(X,ℝ)} {m J : ℕ} {M : ℝ} {h : Lp ℝ 2 μ}
    (hm : 0 < m) (pos : 0 ≤ f) (unit : (∫ y, f y ∂μ) = 1)
    (nn : 0 ≤ h) (size : ∀ᵐ x ∂μ, h x ≤ M) :
    r 0 * (∫ y, h y * (T) 0 f y ∂μ) ≤
      m * r J * M + ∫ y, h y * total w ν P hr m f J y ∂μ := by
  let Z := resolventSum ((T) J) (r J) m f
  let Y := total w ν P hr m f J
  have lo (i : ℕ) := (continuousResolvent_pair w ν P (hr i) (hr i) le_rfl).majorizes hm pos
  have pz := continuousResolvent_pow_nonneg w ν P (hr J) pos 1
  rw [pow_one] at pz
  have nz : 0 ≤ Z := le_trans
    (show 0 ≤ r J • (T) J f from fun y => mul_nonneg (hr J).le
      (pz y)) (lo J)
  have cap : r 0 • (T) 0 f ≤ Z + Y := by
    unfold Y Z
    rw [total_eq,add_sub_cancel]
    exact lo 0
  have prod (u : C(X,ℝ)) : Integrable (fun x => h x * u x) μ :=
    (Lp.memLp h).integrable_mul
      (show MemLp u 2 μ from u.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have iz : Integrable (fun y => Z y * M) μ := (Z.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).mul_const M
  rw [← integral_const_mul,← sum_mass w ν P hr unit J m,← integral_mul_const,
    ← integral_add iz (prod Y)]
  apply integral_mono_ae ((prod ((T) 0 f)).const_mul _) (iz.add (prod Y))
  filter_upwards [(Lp.coeFn_nonneg _).mpr nn,size] with y hy bd
  have le : r 0 * (T) 0 f y ≤ Z y + Y y := cap y
  calc
    _ = h y * (r 0 * (T) 0 f y) := mul_left_comm _ _ _
    _ ≤ h y * (Z y + Y y) := mul_le_mul_of_nonneg_left le hy
    _ ≤ Z y * M + h y * Y y := by
      rw [mul_add,mul_comm (Z y)]
      exact add_le_add_left (mul_le_mul_of_nonneg_right bd (nz y)) _

end ResolventBlocks

variable {d : Family H X} {p : H → b.SameClass} {B : ℝ} {δ : H → ℝ → X → X → ℝ}

/-- The scale average in (5.22) is taken at each pole separately. -/
def VolumeAverage (ν₀ : Measure X) (D : ℝ → X → X → ℝ) (r : ℕ → ℝ)
    (n : ℕ) (L : ℝ) (J : ℕ) : Prop :=
  ∀ z, (∑ i ∈ Finset.range J, (r i ^ n / blockVolumes ν₀ D r z i) ^ ((n:ℝ)-1)⁻¹) ≤ L * J

open ResolventBlocks in
include w in
/-- For the actual weak equation, the only remaining scale estimate
is the geometric volume average. The source need only be bounded, nonnegative and measurable.
The constants precede the scale ratio and the number of steps. -/
theorem SpatialControl.discrete_shift (c : SpatialControl d p μ B δ)
    (density : ∀ h, b.ratio (p h).val = d.F h) :
    ∃ (m : ℕ) (S K : ℝ), 0 < m ∧ 0 < S ∧ S ≤ 1 ∧ 0 < K ∧
    ∀ h, (∀ x, |d.F h x| ≤ B) →
    ∀ {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    SlicePoisson (p h) E Y →
    ∀ {n J : ℕ} {α L M t : ℝ} {r : ℕ → ℝ} {u : X → ℝ} {v : Lp ℝ 2 μ},
      2 ≤ n → 0 < α → α < 1 → (∀ i, 0 < r i) → r 0 ≤ S →
      (∀ i, r (i+1) = α * r i) → 0 ≤ L → VolumeAverage μ (δ h) r n L J →
      ∀ hu : MemLp u 2 μ, MemLp u n μ → (∀ x, 0 ≤ u x) → (∀ x, u x ≤ M) →
      0 < t → t ≤ 1 → WeakApprox ν (p h) t (hu.toLp u) v →
      eLpNorm (⇑(t • v)) ∞ μ ≤ ENNReal.ofReal
        ((m * r J * M + lateConstant n m α K L * lpNorm u n μ *
          (J:ℝ)^(((n:ℝ)-1)/n)) / r 0) := by
  obtain ⟨m,S,C,hm,hs,si,hc,power⟩ := c.resolvent_power w ν density
  obtain ⟨D,hd,shift⟩ := c.growth.shift c.comparison.metric 1 le_rfl
  refine ⟨m,S,C*D,hm,hs,si,mul_pos hc hd,?_⟩
  intro h hb E Y _ _ _ _ _ _ P n J α L M t r u v hn ha ha₁ hr rS step hl avg
    hu mem pos size ht hi sol
  have dec : Antitone r := antitone_nat_of_succ_le fun i =>
    (step i).trans_le (mul_le_of_le_one_left (hr i).le ha₁.le)
  have small (i) := (dec (Nat.zero_le i)).trans (rS.trans si)
  have nn := (Lp.coeFn_nonneg _).mp
    (hu.coeFn_toLp.mono fun x hx => (pos x).trans_eq hx.symm)
  have sup := hu.coeFn_toLp.mono (fun x hx => hx.trans_le (size x))
  apply sol.sup_of_local_resolvent w ν P nn ht hi (hr 0) (small 0)
    (c.blockNeighborhood_mem hb hr small J)
  rintro φ nnφ mass ⟨z,supp⟩
  let f := a.test4ToContinuousMap φ
  let V := blockVolumes μ (δ h) r z
  have reg : a.Twice f := fun i => (φ.property i).of_le (by norm_num)
  have hv (i : ℕ) : 0 < V i := c.unitMass_pos hb (hr i) (small i) z
  have cap : OnSupport w ν P hr m f V (C*D) J := by
    intro i ij g hg ng mg x hx
    have near := supp (subset_tsupport φ.val hx) i ij
    have cmp : V i ≤ D * unitMass μ (δ h) (r i) x :=
      shift h hb _ (hr i) (small i) z x near
    refine (power h hb P _ (hr i) ((dec (Nat.zero_le i)).trans rS) g hg ng mg x).trans ?_
    rw [div_le_div_iff₀ (c.unitMass_pos hb (hr i) (small i) x) (hv i),mul_assoc]
    exact mul_le_mul_of_nonneg_left cmp hc.le
  have early := initial_pairing w ν P hr (f := f) (J := J) hm nnφ mass nn sup
  have last := late w ν P hr hm ha ha₁ step hn hv (mul_pos hc hd) hl reg nnφ mass cap (avg z) mem
  have eq : (∫ y, hu.toLp u y * total w ν P hr m f J y ∂μ) =
      ∫ y, u y * total w ν P hr m f J y ∂μ :=
    integral_congr_ae (hu.coeFn_toLp.mono fun _ e => congrArg (· * _) e)
  rw [le_div_iff₀' (hr 0)]
  exact early.trans (add_le_add le_rfl (eq.trans_le ((le_abs_self _).trans last)))

end LCMA
