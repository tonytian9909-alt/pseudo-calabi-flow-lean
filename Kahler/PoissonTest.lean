module

public import Kahler.PoissonSegment
import Kahler.CoverShift
import Kahler.Energy.CoverAubinCocycleSegment

/-! # Fixed-metric Poisson tests in a common reference volume

Solvability is used only on fourth-order data. A potential representative
can be chosen independently at each metric. The additive constant is
fixed after the solve.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] {a : ComplexCover ι κ X}

def PoissonTests (b k : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] : Prop :=
  ∀ f : a.Test4, (∫ x, f.val x ∂b.probability ν) = 0 → ∃ y : a.Test,
    ∀ x, -(Real.exp (b.ratio k x) * k.laplacian y.val x) = f.val x

variable [CompactSpace X] [Nonempty X] {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {b k : a.Potential} {ψ y v f : X → ℝ} (w : a.Partition)

theorem PoissonTests.centered (solve : b.PoissonTests k ν) (f : a.Test4)
    (zero : (∫ x, f.val x ∂b.probability ν) = 0) :
    ∃ y : a.Test, (∫ x, y.val x ∂b.probability ν) = 0 ∧
      ∀ x, -(Real.exp (b.ratio k x) * k.laplacian y.val x) = f.val x := by
  obtain ⟨v,eq⟩ := solve f zero
  let c := ∫ x, v.val x ∂b.probability ν
  refine ⟨⟨fun x => v.val x - c, fun i => (v.property i).sub contDiffOn_const⟩,?_,?_⟩
  · have cv : Continuous v.val := a.continuous_val v
    change (∫ x, v.val x - c ∂b.probability ν) = 0
    rw [integral_sub (cv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _)]
    simp [c]
  · intro x
    change -(Real.exp _ * k.laplacian (fun x => v.val x - c) x) = _
    rw [k.laplacian_sub_const,eq]

include w in
theorem Represents.background_poincare (hk : b.Represents k ψ)
    {B P : ℝ} (poin : ∀ i, (∀ x, |(b.energyFamily w ν i).F x| ≤ B) →
      ∀ v, (b.energyFamily w ν i).Admissible v → (∫ x, v x ∂b.probability ν) = 0 →
        (∫ x, v x ^ 2 ∂b.probability ν) ≤ P * (b.energyFamily w ν i).energy v)
    (bound : ∀ x, |b.ratio k x| ≤ B)
    (v : X → ℝ) (hv : a.Twice v) (mean : (∫ x, v x ∂b.probability ν) = 0) :
    (∫ x, v x ^ 2 ∂b.probability ν) ≤ P * k.dirichlet ν v := by
  have vol : (b.energyFamily w ν hk.member).volume = k.probability ν :=
    b.energy_volume w ν hk.member
  have h1 (i) : ContDiffOn ℝ 1 (v ∘ a.e i) (a.e i).source := (hv i).of_le (by norm_num)
  have adm : (b.energyFamily w ν hk.member).Admissible v := by
    refine ⟨h1,a.continuous_test hv,?_⟩
    rw [vol]
    exact ((k.continuous_length h1).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have sq := poin hk.member bound v adm mean
  rw [MovingSlice.energy,vol] at sq
  change _ ≤ P * ∫ x, (k.length v x)^2 ∂k.probability ν at sq
  simpa only [length_energy,dirichlet] using sq

include w in
/-- Pair the residual of a fixed test v with a solution at the current
metric. Only the fixed test is differentiated by the varying operator. -/
theorem Represents.poisson_remainder (hk : b.Represents k ψ) (hy : a.Twice y)
    (eq : ∀ x, -(Real.exp (b.ratio k x) * k.laplacian y x) = f x)
    (cf : Continuous f) (hv : a.Twice v) :
    (∫ x, f x * y x ∂b.probability ν) - (∫ x, f x * v x ∂b.probability ν) =
      ∫ x, (f x + Real.exp (b.ratio k x) * k.laplacian v x) * y x ∂b.probability ν := by
  have cg := (b.continuous_ratio k).rexp.mul (k.continuous_laplacian hv)
  have pair := k.pairing_comm w ν hv hy
  rw [hk.pairing_reference w,hk.pairing_reference w] at pair
  simp only [eq,neg_mul,integral_neg] at pair
  rw [pair, sub_neg_eq_add]
  have cy := a.continuous_test hy
  simp only [add_mul]
  exact (integral_add ((cf.mul cy).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
    ((cg.mul cy).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

end Kahler.ComplexCover.Potential
