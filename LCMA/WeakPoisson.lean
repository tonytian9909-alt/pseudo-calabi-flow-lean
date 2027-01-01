module

public import LCMA.PoissonUniqueness
public import LCMA.PoissonSmoothing
public import LCMA.HolderLimit
import Kahler.CenteredTestLp
import Kahler.Heat.HeatLinearity

/-! # Passing the Poisson estimate to bounded weighted sources

C⁴ approximants retain both zero mean and the exact essential bound.
Only the values of the solutions converge, so all derivatives in the
limit equation stay on the tests.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open Filter Topology
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "H" => Lp ℝ 2 (b.probability ν)

local notation "J" => ContinuousMap.toLp 2 (b.probability ν) ℝ

private theorem mean_limit {v : ℕ → H} {u : H} (lim : Tendsto v atTop (𝓝 u))
    (mean : ∀ n, (∫ x, v n x ∂b.probability ν) = 0) :
    (∫ x, u x ∂b.probability ν) = 0 := by
  have eq (f : H) : ⟪b.testL2 ν (a.constant 1), f⟫ = ∫ x, f x ∂b.probability ν := by
    change testPairing b ν f (a.constant 1) = _
    simp [testPairing_apply, ComplexCover.constant]
  have le := (tendsto_const_nhds (x := b.testL2 ν (a.constant 1))).inner (𝕜 := ℝ) lim
  simp_rw [eq, mean] at le
  exact tendsto_nhds_unique le tendsto_const_nhds

theorem distributionL_limit {v h : ℕ → H} {u F : H}
    (sol : ∀ n, -distributionL ν g (v n) = testPairing b ν (h n))
    (lv : Tendsto v atTop (𝓝 u)) (lh : Tendsto h atTop (𝓝 F)) :
    -distributionL ν g u = testPairing b ν F := by
  refine LinearMap.ext fun ξ => ?_
  have l := ((tendsto_const_nhds (x := b.lcmaL2 g.val ν ξ)).inner (𝕜 := ℝ) lv).neg
  have r := (tendsto_const_nhds (x := b.testL2 ν ξ)).inner (𝕜 := ℝ) lh
  exact tendsto_nhds_unique_of_eventuallyEq l r
    (Eventually.of_forall fun n => DFunLike.congr_fun (sol n) ξ)

include w in
/-- The bounded source is measured in the background volume. The bound
is preserved in the approximation, even for the zero source. -/
theorem PoissonHolder.weak {α D : ℝ} (smooth : PoissonHolder ν g α D)
    (ha : 0 < α) (solve : b.PoissonTests g.val ν) {u F : H}
    (zero : (∫ x, u x ∂b.probability ν) = 0)
    (eq : -distributionL ν g u = testPairing b ν F)
    {K : ℝ} (hK : 0 ≤ K) (bound : ∀ᵐ x ∂b.probability ν, |F x| ≤ K) :
    ∃ v : C(X, ℝ), J v = u ∧ (∀ x, |v x| ≤ D*K) ∧ HolderBound α (D*K) v := by
  have mean : (∫ x, F x ∂b.probability ν) = 0 := by
    have z := DFunLike.congr_fun eq (a.constant 1)
    rw [LinearMap.neg_apply, distributionL_apply, testPairing_apply] at z
    simpa [ComplexCover.constant, g.val.laplacian_const] using z.symm
  obtain ⟨f, mf, cap, lf⟩ := a.approximate_centered_test4ToLp (b.probability ν) hK mean bound
  choose y my sol using fun n => solve.centered (f n) (mf n)
  let v (n : ℕ) : C(X, ℝ) := ⟨(y n).val, a.continuous_val (y n)⟩
  obtain ⟨V, φ, mono, lim, sup, semi⟩ := holder_subseq ha v (M := D*K)
    (fun n => smooth (f n) (y n) (mf n) (my n) (sol n) K hK (cap n))
  have lv : Tendsto (fun n => b.testL2 ν (y (φ n))) atTop (𝓝 (J V)) :=
    ((J).continuous.tendsto V).comp lim
  have m := mean_limit ν lv (fun n =>
    (integral_congr_ae (b.testL2_ae ν _)).trans (my (φ n)))
  have leq := distributionL_limit ν (g := g) (fun n =>
    neg_distributionL_classical w ν (g := g) (y (φ n)) (f (φ n)) (sol (φ n)))
    lv (lf.comp mono.tendsto_atTop)
  exact ⟨V, distributionL_unique ν (g := g) solve (m.trans zero.symm)
    (neg_injective (leq.trans eq.symm)), sup, semi⟩

end LCMA
