module

public import PCF.Equation.Poisson.CanonicalLaplacian
public import Kahler.Heat.HeatPath
public import Kahler.Parabolic.ParabolicResponse
import PCF.Equation.Poisson.AnchoredLaplacian
import Kahler.JointStrong
import Kahler.DerivativeEval
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Classical heat orbits in strong coordinates

The Riemannian generator is twice the complex Laplacian. After halving
time, the continuous strong lift has the prescribed weak derivative by
separation of evaluations. No trace in the strong norm at zero is used.
-/
@[expose] public section
namespace PCF.Flow.CoverChart
open Kahler Set
open scoped Topology

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)

theorem lap_zero_apply (v : E) (x : X) :
    c.ev x (c.lap 0 v) = c.family.b.laplacian (c.scalar (ι v)) x := by
  apply c.lap_represents c.zero_domain
  rw [map_zero, map_zero]
  exact c.family.b.represents_self

theorem heat_orbit {u : ℝ → C(X,ℝ)} (hu : c.family.b.HeatEvolution u) :
    ∃ v : ℝ → E, ContinuousOn v (Ioi 0) ∧
      (∀ t, 0 < t → c.scalar (ι (v t)) = u (t/2)) ∧
      ∀ t, 0 < t → HasDerivAt (fun s => ι (v s)) (c.lap 0 (v t)) t := by
  let := c.completeWeak
  have reg (i : κ) :
      ContDiffOn ℝ 3 (fun p : ℝ × (Fin n → ℂ) => u (p.1/2) (a.e i p.2))
        (Ioi 0 ×ˢ (a.e i).source) :=
    ((hu.inChart i).of_le (by simp)).comp
      ((contDiffOn_fst.div_const 2).prodMk contDiffOn_snd)
      (fun _ hp => ⟨half_pos hp.1,hp.2⟩)
  obtain ⟨v,cv,e⟩ := c.coordinates.lift_joint c.distance.chartBiLip isOpen_Ioi
    (f := fun t x => u (t/2) x) reg
  have eq (t : ℝ) (ht : 0 < t) : c.scalar (ι (v t)) = u (t/2) :=
    ContinuousMap.ext (e t ht)
  refine ⟨v,cv,eq,fun t ht => ?_⟩
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hasFDerivAt_of_eval_on c.ev c.lower.sep isOpen_Ioi
    ((StrongDual.smulRightL ℝ ℝ F 1).continuous.comp_continuousOn
      ((c.lap 0).continuous.comp_continuousOn cv)) ?_ ht
  intro s hs x
  rw [hasFDerivAt_iff_hasDerivAt, ContinuousLinearMap.comp_apply]
  change HasDerivAt _ (c.ev x ((1 : ℝ) • c.lap 0 (v s))) s
  rw [one_smul, c.lap_zero_apply, eq s hs]
  have d : HasDerivAt (fun r => u (r/2) x) (c.family.b.laplacian (u (s/2)) x) s := by
    simpa only [Function.comp_def, id_eq, mul_one_div, mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
      using (hu.time _ (half_pos hs) x).comp s ((hasDerivAt_id' s).div_const 2)
  exact d.congr_of_eventuallyEq ((isOpen_Ioi.eventually_mem hs).mono fun r hr => e r hr x)

end PCF.Flow.CoverChart
