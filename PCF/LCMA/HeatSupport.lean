module

public import PCF.LCMA.HeatEnergy
public import PCF.LCMA.HeatMass
public import Kahler.SmallSupportTransfer
import Kahler.HeatPairing
import Kahler.CoverAubinCocycleSegment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A heat proof of the small-support estimate in Lemma 4.1

Split z into its half-time heat average q and z − q. Harnack controls
q on the support of z. To transfer the estimate for z − q, use the
mean-zero source exp(Fₖ)(z − q) in the background probability.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler ComplexCover MeasureTheory Set

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b k u : a.Potential} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {s D B M : ℝ} {ψ : X → ℝ} {Q : ℝ → Markov X}

theorem HeatEquation.half_bound (heat : HeatEquation Q k s) (w : a.Partition)
    (hk : b.Represents k ψ) (fk : ∀ x, |b.ratio k x| ≤ B)
    (z : C(X, ℝ)) (hz : a.Twice z) (hm : 0 < M) {S : Set X}
    (meas : MeasurableSet S) (pos : 0 < (b.probability ν).real S)
    (x : X) (har : ∀ y ∈ S, ∀ f : C(X, ℝ), (∀ w, 0 ≤ f w) →
      (Q (1/2)).op f x ≤ M * (Q 1).op f y) :
    ((Q (1/2)).op z x)^2 ≤
      (Real.exp B * M * ∫ y, z y ^ 2 ∂k.probability ν) * ((b.probability ν).real S)⁻¹ := by
  have upper := heat.pointwise w ν z hz hm.le meas x har
  have vol := measureReal_exp_density_le (b.continuous_ratio k).neg
    (exp_density_inv (b.continuous_ratio k) (hk.probability_ratio w ν))
    (fun y => (neg_le_abs _).trans (fk y)) meas
  rw [← div_eq_mul_inv, le_div_iff₀ pos, mul_comm]
  refine (mul_le_mul_of_nonneg_right vol (sq_nonneg _)).trans ?_
  rw [mul_right_comm, mul_comm _ (Real.exp B), mul_assoc]
  exact mul_le_mul_of_nonneg_left upper (Real.exp_pos _).le

/-- The time-one Harnack comparison only enters in the bound for q.
The dual estimate is applied to arbitrary C² tests. -/
theorem HeatEquation.support (heat : HeatEquation Q k s) (w : a.Partition)
    (hk : b.Represents k ψ) (fk : ∀ x, |b.ratio k x| ≤ B)
    (hs : 0 < s) (hd : 0 ≤ D) (cmp : k.GreenComparison u ν (b.probability ν) (D*s))
    (z : C(X, ℝ)) (hz : a.Twice z) (hm : 0 < M)
    {V : X → ℝ} {A : Set X} (ha : MeasurableSet A)
    (hi : IntegrableOn (fun x => (V x)⁻¹) A (b.probability ν))
    (small : (∫ x in A, (V x)⁻¹ ∂b.probability ν) ≤ (4 * Real.exp B * M)⁻¹)
    (supp : Function.support z ⊆ A)
    (low : ∀ x, ((Q (1/2)).op z x)^2 ≤ (M * ∫ y, z y ^ 2 ∂k.probability ν) * (V x)⁻¹) :
    (∫ x, z x ^ 2 ∂b.probability ν) ≤ 4 * Real.exp B * (1 + D * (4 * Real.exp B)) *
      (s * ∫ x, (u.length z x)^2 ∂u.probability ν) := by
  let q := (Q (1/2)).op z
  let f := fun x => Real.exp (b.ratio k x) * (z x - q x)
  have ht : (1/2 : ℝ) ∈ Ioc 0 1 := by constructor <;> norm_num
  have cf := b.continuous_ratio k
  have hf : Continuous f := cf.rexp.mul (z.continuous.sub q.continuous)
  have ratio := hk.probability_ratio w ν
  have up := fun x => (abs_le.mp (fk x)).2
  have zero : (∫ x, f x ∂b.probability ν) = 0 := by
    have eq : (∫ x, z x - q x ∂k.probability ν) = 0 := by
      rw [integral_sub
        (z.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      exact sub_eq_zero.mpr (heat.mass w ν z hz ht).symm
    rw [ratio, integral_exp_density cf] at eq
    exact eq
  have change (v : X → ℝ) : (∫ x, f x * v x ∂b.probability ν) =
      ∫ x, (z x - q x) * v x ∂k.probability ν := by
    rw [ratio, integral_exp_density cf]
    simp only [f, mul_assoc]
  refine cmp.support_bound w hk hs hd fk hz hf zero ?_
    (heat_source_sq cf ratio up z.continuous q.continuous (heat.square w ν z hz ht)) ?_
  · intro v hv
    rw [change]
    simpa only [Potential.length_energy, Potential.dirichlet] using heat.dual w ν hs z hz hv
  · rw [change]
    exact heat_pairing cf ratio up hm ha hi small z.continuous q.continuous supp low

variable {d : Family H X} {p : H → b.SameClass} {δ : H → ℝ → X → X → ℝ}

/-- Comparison on the implicit steps, with coefficient linear in the
step size. The constant is fixed before choosing the slice or s. -/
def UniformGreen (d : Family H X) (p : H → b.SameClass)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (B : ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ s, 0 < s → s ≤ 1 →
    ∀ k : a.Potential, k.Represents (p h).val (fun x => -s * b.ratio k x) →
      k.GreenComparison (p h).val ν (b.probability ν) (D * s)

theorem AuxiliaryHeat.smallSupport (heat : AuxiliaryHeat d p B δ)
    (w : a.Partition) (balls : AuxiliaryBalls d p ν B δ)
    (solve : ∀ h, ImplicitSolvableAt (p h)) (density : ∀ h, b.ratio (p h).val = d.F h)
    (dist : ∀ h, (∀ x, |d.F h x| ≤ B) → HeatDistance (δ h) 1)
    (green : UniformGreen d p ν B) : UniformSmallSupport d p ν B δ := by
  obtain ⟨Q,eq,har⟩ := heat
  obtain ⟨M,hm,near⟩ := har 1 le_rfl
  obtain ⟨D,hd,cmp⟩ := green
  refine ⟨1,(4 * Real.exp B * (Real.exp B * M))⁻¹,
    4 * Real.exp B * (1 + D * (4 * Real.exp B)),zero_lt_one,by positivity,by positivity,?_⟩
  intro h hf s hs one A ha hi small z hz supp
  obtain ⟨k,hk⟩ := solve h s hs one
  obtain ⟨_,rep⟩ := (p h).property
  have key := rep.symm.diff hk.symm
  have fu : ∀ x, |b.ratio (p h).val x| ≤ B := by rw [density]; exact hf
  have fk := hk.implicit_density hs fu
  let v : C(X, ℝ) := ⟨z,a.continuous_test hz⟩
  have sol := eq h hf s hs one k hk
  refine sol.support w key fk hs hd (cmp h hf s hs one k hk) v hz
    (mul_pos (Real.exp_pos B) hm) ha hi small supp ?_
  intro x
  have opened := balls.opened h hf s hs one x 1
  have center := ((dist h hf).diag s hs one x).trans_lt zero_lt_one
  have pos := ENNReal.toReal_pos (opened.measure_pos (b.probability ν) ⟨x,center⟩).ne'
    (measure_ne_top _ _)
  exact sol.half_bound w key fk v hz hm opened.measurableSet pos x
    (fun y hy => near h hf s hs one x y (le_of_lt hy))

end PCF.LCMA
