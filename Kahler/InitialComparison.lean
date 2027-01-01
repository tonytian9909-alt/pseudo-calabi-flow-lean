module

public import Kahler.CoverResolvent
import Kahler.Heat.SubheatEnergy
import Kahler.InitialEnergy
import Kahler.LevelPrimitive

/-! # Comparing subsolutions using only an initial L² upper error

The test is the primitive of a smooth increasing level function. Its
growth is at most quadratic, so convergence in mean square suffices to
exclude a positive level at any later point.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Filter Set
open scoped Topology
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} (k : a.Potential) (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include w in
theorem subheat_nonpos {v D b : ℝ → X → ℝ}
    (hc : ContinuousOn (Function.uncurry v) (Ioi 0 ×ˢ univ))
    (dc : ContinuousOn (Function.uncurry D) (Ioi 0 ×ˢ univ))
    (hv : ∀ t, 0 < t → a.Twice (v t))
    (hd : ∀ t, 0 < t → ∀ x, HasDerivAt (fun r => v r x) (D t x) t)
    (op : ∀ t, 0 < t → ∀ x, D t x ≤ 2 * k.laplacian (v t) x)
    (cb : ∀ t, 0 < t → Continuous (b t))
    (ini : Tendsto (fun t => ∫ x, (b t x)^2 ∂k.probability ν) (𝓝[>] 0) (𝓝 0))
    (le : ∀ t, 0 < t → ∀ x, v t x ≤ b t x)
    {t : ℝ} (ht : 0 < t) (x : X) : v t x ≤ 0 := by
  by_contra! pos
  obtain ⟨f,F,reg,slope,nn,der,low,up,gt⟩ := level_primitive pos
  have cont : Continuous F := continuous_iff_continuousAt.mpr fun y => (der y).continuousAt
  have it {g : X → ℝ} (h : Continuous g) : Integrable g (k.probability ν) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have en (s : ℝ) (hs : 0 < s) :
      (∫ y, f (v s y) * D s y ∂k.probability ν) ≤ 0 := by
    have cd : Continuous (D s) := continuousOn_univ.mp
      (dc.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨hs,mem_univ _⟩))
    have cf := reg.continuous.comp (a.continuous_test (hv s hs))
    have cmp := integral_mono (it (cf.mul cd))
      (it (continuous_const.mul (cf.mul (k.continuous_laplacian (hv s hs)))))
      (fun y => show f (v s y) * D s y ≤ 2 * (f (v s y) * k.laplacian (v s) y) by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (op s hs y) (nn _))
    simp only [Pi.mul_apply,Function.comp_apply,integral_const_mul] at cmp
    exact cmp.trans (mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (k.subheat_energy w ν (hv s hs) reg slope))
  exact gt.not_ge (nonpos_of_initial (μ := k.probability ν)
    (fun s y => F (v s y)) (fun s y => f (v s y) * D s y)
    (cont.comp_continuousOn hc) ((reg.continuous.comp_continuousOn hc).mul dc)
    (fun s hs y => (der _).comp s (hd s hs y)) en (fun _ _ _ => low _) ini
    (fun s hs => integral_mono (it (cont.comp (a.continuous_test (hv s hs))))
      (it ((cb s hs).pow 2)) (fun y => up _ _ (le s hs y))) ht x)

end Kahler.ComplexCover.Potential
