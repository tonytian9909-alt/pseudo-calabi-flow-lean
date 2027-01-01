module

public import LCMA.PeakMass
import Kahler.HalfSup
import Kahler.SpectralProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Tian–Zheng, Claim 5.20

Use the projection kernel at an approximate maximum of the diagonal
times the unit-ball volume. This needs neither continuity of ball
volumes nor completeness of the chosen orthonormal family.
-/
@[expose] public section
namespace LCMA
open Kahler Kahler.HeatSpectral ComplexCover MeasureTheory Set

private theorem kernel_superlevel {I X : Type*} [DecidableEq I] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (s : Finset I) (e : I → X → ℝ)
    (mem : ∀ i ∈ s, MemLp (e i) 2 μ)
    (ortho : ∀ i ∈ s, ∀ j ∈ s, (∫ z, e i z * e j z ∂μ) = if i = j then 1 else 0)
    (x : X) (hs : 0 < diagonal s e x) :
    diagonal s e x * μ.real {z | 1/2 ≤ kernel s e x z / diagonal s e x} ≤ 4 := by
  let S := diagonal s e x
  have markov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
    (kernel_memLp s e mem x).integrable_sq ((S/2)^2)
  rw [kernel_sq_integral s e mem ortho] at markov
  have mass : (S/2)^2 * μ.real {z | 1/2 ≤ kernel s e x z / S} ≤ S := by
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _)) markov
    intro z hz
    apply pow_le_pow_left₀ (half_pos hs).le
    simpa only [one_div, inv_mul_eq_div] using (le_div_iff₀ hs).mp hz
  apply (mul_le_mul_iff_right₀ hs).mp
  change S * (S * μ.real {z | 1/2 ≤ kernel s e x z / S}) ≤ S * 4
  linarith only [mass]

private theorem normalized_le {S U D z : ℝ} (hs : 0 < S)
    (hu : U ≤ 2 * D * S) (hz : z^2 ≤ S * U) : z / S ≤ Real.sqrt (2 * D) := by
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hs)]
  exact (hz.trans (mul_le_mul_of_nonneg_left hu hs.le)).trans_eq (by ring)

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential}

/-- Linearity on C² tests determines the sign and scale of the source. -/
private theorem projection_test {I : Type*} (s : Finset I) (e : I → a.Test) (L : I → ℝ)
    (g : b.SameClass) (eig : ∀ i ∈ s, ∀ z, b.lcmaTest g.val (e i) z = -L i * (e i).val z)
    (x : X) (S : ℝ) :
    ∃ v : a.Test, (∀ y, v.val y = kernel s (fun i => (e i).val) x y / S) ∧
      ∀ y, b.lcmaTest g.val v y = -(multiplier s (fun i => (e i).val) L x y / S) := by
  refine ⟨S⁻¹ • ∑ i ∈ s, (e i).val x • e i, ?_, ?_⟩
  · intro y
    simp only [Submodule.coe_smul, Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, inv_mul_eq_div, kernel]
  · intro y
    simp only [map_smul, map_sum, _root_.smul_apply, _root_.sum_apply, smul_eq_mul,
      inv_mul_eq_div, multiplier, ← neg_div, ← Finset.sum_neg_distrib]
    refine congrArg (· / S) (Finset.sum_congr rfl fun i hi => ?_)
    rw [eig i hi]
    ring

variable [MeasurableSpace X] {d : Family H X} {p : H → b.SameClass} {μ : Measure X}
  {B : ℝ} {δ : H → ℝ → X → X → ℝ}

/-- The constants precede the choice of metric, cutoff, index type, and
finite family. Only finiteness and full support of the measure are needed. -/
theorem SpatialControl.spectral_cutoff [BorelSpace X] [CompactSpace X] [Nonempty X]
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (c : SpatialControl d p μ B δ)
    (density : ∀ h, b.ratio (p h).val = d.F h) :
    ∃ T C : ℝ, 0 < T ∧ T ≤ 1 ∧ 0 < C ∧
      ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ r, 0 < r → r ≤ T →
      ∀ (I : Type*) [DecidableEq I] (s : Finset I) (e : I → a.Test) (L : I → ℝ),
      (∀ i ∈ s, ∀ j ∈ s, (∫ z, (e i).val z * (e j).val z ∂μ) = if i = j then 1 else 0) →
      (∀ i ∈ s, 0 ≤ L i) → (∀ i ∈ s, L i ≤ 1/r) →
      (∀ i ∈ s, ∀ z, b.lcmaTest (p h).val (e i) z = -L i * (e i).val z) →
      ∀ x, (∑ i ∈ s, (e i).val x ^ 2) ≤ C / unitMass μ (δ h) r x := by
  obtain ⟨A,D,_,hd,shift,scale⟩ := c.peak_mass density
  obtain ⟨T,η,ht,ht₁,he,peak⟩ := scale (Real.sqrt (2 * D)) (by positivity)
  refine ⟨T,8/η,ht,ht₁,by positivity,?_⟩
  intro h hf r hr rt I inst s e L ortho hl hu eig z
  let E (i : I) := (e i).val
  let S := diagonal s E
  let V := unitMass μ (δ h) r
  have hi := rt.trans ht₁
  have pos (y) : 0 < V y := c.unitMass_pos hf hr hi y
  change S z ≤ 8 / η / V z
  rw [le_div_iff₀ (pos z)]
  by_cases hz : 0 < S z * V z
  · have cont : Continuous S := continuous_finsetSum s fun i _ => (a.continuous_val (e i)).pow 2
    obtain ⟨K,hK⟩ := (isCompact_range cont).bddAbove
    have bdd : BddAbove (range fun y => S y * V y) := by
      refine ⟨K * μ.real univ, ?_⟩
      rintro _ ⟨y,rfl⟩
      exact mul_le_mul (hK (mem_range_self y)) (measureReal_mono (subset_univ _))
        (pos y).le ((diagonal_nonneg s E y).trans (hK (mem_range_self y)))
    obtain ⟨x,hx,maximal⟩ := exists_half_sup (fun y => S y * V y) bdd (z := z) hz
    have hs : 0 < S x := pos_of_mul_pos_left hx (pos x).le
    obtain ⟨v,val,src⟩ := projection_test s e L (p h) eig x (S x)
    have center : 1 ≤ v.val x := by rw [val, kernel_self, div_self hs.ne']
    have mass : η * V x ≤ μ.real {y | 1/2 ≤ v.val y} := by
      apply peak h hf r hr rt x v center
      intro y hy
      have local_cap : S y ≤ 2 * D * S x := by
        apply (mul_le_mul_iff_left₀ (pos x)).mp
        calc
          S y * V x ≤ S y * (D * V y) :=
            mul_le_mul_of_nonneg_left (shift h hf r hr hi x y hy) (diagonal_nonneg s E y)
          _ = D * (S y * V y) := mul_left_comm _ _ _
          _ ≤ D * (2 * (S x * V x)) := mul_le_mul_of_nonneg_left (maximal y) hd.le
          _ = (2 * D * S x) * V x := by ring
      rw [val, src, mul_neg, neg_le_neg_iff, ← mul_div_assoc]
      constructor
      · apply normalized_le hs local_cap
        simpa only [sq_abs] using kernel_sq_le s E x y
      · apply normalized_le hs local_cap
        simpa only [mul_pow, sq_abs] using multiplier_sq_le s E L hr hl hu x y
    have mem : ∀ i ∈ s, MemLp (E i) 2 μ := fun i _ =>
      (a.continuous_val (e i)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [val] at mass
    have bound : S x * (η * V x) ≤ 4 :=
      (mul_le_mul_of_nonneg_left mass hs.le).trans (kernel_superlevel s E mem ortho x hs)
    refine (maximal z).trans ((le_div_iff₀ he).mpr ?_)
    change 2 * (S x * V x) * η ≤ 8
    linarith only [bound]
  · exact (le_of_not_gt hz).trans (by positivity)

end LCMA
