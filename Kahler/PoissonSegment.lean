module

public import Kahler.DualEnergy
public import Kahler.LinearizedTest
public import Kahler.CoverApproximation
import Kahler.Energy.CoverAubinCocycleSegment
import Kahler.DirichletApproximation
import Kahler.ChartMollify
import Kahler.SegmentDensity
import Kahler.SupportingSlope
import Mathlib.Tactic.Linarith

/-! # Inverse energy along a Kähler segment

Only the scalar pairing needs to vary continuously. Freeze the
optimizer at each interior parameter and vary its Dirichlet integral.
The resulting lower support controls the increment of the dual energy
without a parameter derivative of the Poisson solution.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]

section Pairing
variable [TopologicalSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] {a : ComplexCover ι κ X}

/-- The scalar continuity condition is derived from pointwise solvability
and Poincaré. The source is fixed in the background volume. -/
def SegmentPoisson (b k u : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] : Prop :=
  ∀ f : a.Test4, (∫ x, f.val x ∂b.probability ν) = 0 →
    ∃ y : ℝ → a.Test,
      ContinuousOn (fun t => ∫ x, f.val x * (y t).val x ∂b.probability ν) (Icc 0 1) ∧
      (∫ x, (y 0).val x ∂b.probability ν) = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
        -(Real.exp (b.ratio (k.segment u t) x) * (k.segment u t).laplacian (y t).val x) = f.val x

variable [CompactSpace X] [Nonempty X] {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {b k u : a.Potential} {f y ψ : X → ℝ} (w : a.Partition)
include w

omit [Nonempty X] in
theorem Represents.pairing_reference (hk : b.Represents k ψ) (v y : X → ℝ) :
    k.pairing ν v y =
      ∫ x, -(Real.exp (b.ratio k x) * k.laplacian y x) * v x ∂b.probability ν := by
  rw [pairing,hk.probability_ratio w ν,integral_exp_density (b.continuous_ratio k),
    ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp; ring)

/-- The solution attains the optimal bound on the whole C² test domain. -/
theorem Represents.poisson_dual (hk : b.Represents k ψ) (hy : a.Twice y)
    (eq : ∀ x, -(Real.exp (b.ratio k x) * k.laplacian y x) = f x) :
    (∫ x, f x * y x ∂b.probability ν) = k.dirichlet ν y ∧
      k.DualBound ν (b.probability ν) f (∫ x, f x * y x ∂b.probability ν) := by
  have test (v : X → ℝ) : (∫ x, f x * v x ∂b.probability ν) = k.pairing ν v y := by
    simp only [hk.pairing_reference w, eq]
  rw [test y,k.pairing_self w ν hy]
  refine ⟨rfl,?_⟩
  intro v hv
  rw [test]
  exact two_mul_le_add_of_sq_le_mul (k.dirichlet_nonneg ν v) (k.dirichlet_nonneg ν y)
    (k.pairing_sq_le w ν hv hy)

end Pairing

variable [MetricSpace X] [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] {a : ComplexCover ι κ X}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {b k u : a.Potential} {φ ψ : X → ℝ} {L B : ℝ} (w : a.Partition)
include w

/-- One side of the comparison in Tian–Zheng (2.2a) for C⁴ sources.
The initial solution is retained for approximation in the source. -/
theorem SegmentPoisson.smooth_bound (solve : b.SegmentPoisson k u ν)
    (hk : b.Represents k ψ) (hu : k.Represents u φ)
    (lowK : ∀ x, -B ≤ b.ratio k x) (lowU : ∀ x, -B ≤ b.ratio u x)
    (cap : ∀ x, |φ x| ≤ L) (hl : 0 ≤ L) (f : a.Test4)
    (zero : (∫ x, f.val x ∂b.probability ν) = 0) :
    ∃ v, a.Twice v ∧ (∫ x, v x ∂b.probability ν) = 0 ∧
      (∫ x, f.val x * v x ∂b.probability ν) = k.dirichlet ν v ∧
      u.DualBound ν (b.probability ν) f.val
        (k.dirichlet ν v + 2 * Real.exp B * L * ∫ x, f.val x ^ 2 ∂b.probability ν) := by
  obtain ⟨y,cont,mean,eq⟩ := solve f zero
  let V := fun t => ∫ x, f.val x * (y t).val x ∂b.probability ν
  have reg (t : ℝ) : a.Twice (y t).val := (y t).property
  have rep (t) (ht : t ∈ Icc (0 : ℝ) 1) := hk.symm.diff (hu.segment ht)
  have opt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      V t = (k.segment u t).dirichlet ν (y t).val ∧
        (k.segment u t).DualBound ν (b.probability ν) f.val (V t) :=
    (rep t ht).poisson_dual w (reg t) (eq t ht)
  have rise : V 1 ≤ V 0 + 2 * Real.exp B * L * ∫ x, f.val x ^ 2 ∂b.probability ν := by
    apply slope_of_lower_support cont
    intro t ht
    have hi := Ioo_subset_Icc_self ht
    obtain ⟨l,hd,bound⟩ := hu.dirichlet_slope_le w ν
      (by intro J _ gs v hv ε he; exact a.approximate_laplacians gs hv he)
      (rep t hi) (fun x => b.ratio_segment_lower k u hi x (lowK x) (lowU x))
      cap hl ht (reg t) (eq t hi)
    have der := hd.const_sub (2 * V t)
    rw [neg_neg] at der
    refine ⟨fun s => 2 * V t - (k.segment u s).dirichlet ν (y t).val,_,?_,?_,der,?_⟩
    · simp only [← (opt t hi).1]; ring
    · intro s hs
      exact sub_le_iff_le_add'.mpr ((opt s hs).2 _ (reg t))
    · exact bound
  have first := (opt 0 (left_mem_Icc.mpr zero_le_one)).1
  have last := (opt 1 (right_mem_Icc.mpr zero_le_one)).2
  rw [segment_zero] at first
  rw [segment_one] at last
  refine ⟨_,reg 0,mean,first,?_⟩
  rw [← first]
  exact fun v hv => (last v hv).trans (add_le_add le_rfl rise)

end Kahler.ComplexCover.Potential
