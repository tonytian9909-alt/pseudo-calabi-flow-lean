module

public import Kahler.Heat.HeatPath
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Linear combinations of heat paths

All identities involving spatial derivatives are used only at positive
times. The initial values need only be continuous.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {k : a.Potential} {u v : ℝ → C(X, ℝ)}

theorem laplacian_const (k : a.Potential) (c : ℝ) (x : X) :
    k.laplacian (fun _ => c) x = 0 := by
  have h : ComplexHessian.gram ComplexCoordinates.X ComplexCoordinates.Y
      (PotentialChart.complexify ((fun _ : X => c) ∘ a.e (a.index x))) (a.point x) = 0 := by
    ext i j : 1
    have hd : ComplexHessian.dbar (ComplexCoordinates.X j) (ComplexCoordinates.Y j)
        (fun _ : ι → ℂ => (c : ℂ)) = 0 := by
      funext z
      simp [ComplexHessian.dbar]
    change ComplexHessian.metric ComplexCoordinates.X ComplexCoordinates.Y
      (fun _ => (c : ℂ)) i j (a.point x) = 0
    simp [ComplexHessian.metric, hd, ComplexHessian.dz]
  rw [laplacian, chartLap, h, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]

namespace HeatEvolution

theorem linear (hu : k.HeatEvolution u) (hv : k.HeatEvolution v) (c d : ℝ) :
    k.HeatEvolution (c • u + d • v) := by
  have lap (t : ℝ) (ht : 0 < t) (x : X) :
      k.laplacian ((c • u + d • v) t) x =
        c * k.laplacian (u t) x + d * k.laplacian (v t) x :=
    k.laplacian_linear (hu.space t ht) (hv.space t ht) c d x
  refine ⟨(a.joint_contMDiffOn_iff le_rfl (Set.Ioi 0)
    (fun p => (c • u + d • v) p.1 p.2)).mpr ?_, ?_⟩
  · exact fun i => (contDiffOn_const.mul (hu.inChart i)).add (contDiffOn_const.mul (hv.inChart i))
  intro t ht x
  have reg : a.Twice ((c • u + d • v) t) := (hu.space t ht).linear (hv.space t ht) c d
  rw [k.leviCivitaLaplacian_eq reg, lap t ht, mul_add, mul_left_comm _ c, mul_left_comm _ d]
  exact ((hu.time t ht x).const_mul c).add ((hv.time t ht x).const_mul d)

theorem add (hu : k.HeatEvolution u) (hv : k.HeatEvolution v) : k.HeatEvolution (u + v) := by
  simpa only [one_smul] using hu.linear hv 1 1

theorem const (k : a.Potential) (c : ℝ) :
    k.HeatEvolution (fun _ => ContinuousMap.const X c) := by
  let := a.realAtlas
  refine ⟨contMDiffOn_const, ?_⟩
  intro t _ x
  change HasDerivAt (fun _ => c) (k.leviCivitaLaplacian (fun _ => c) x) t
  have reg : a.Twice (fun _ => c) := fun _ => contDiffOn_const
  rw [k.leviCivitaLaplacian_eq reg, k.laplacian_const, mul_zero]
  exact hasDerivAt_const _ _

end HeatEvolution

namespace HeatPath

theorem linear (hu : k.HeatPath u) (hv : k.HeatPath v) (c d : ℝ) :
    k.HeatPath (c • u + d • v) :=
  ⟨hu.toHeatEvolution.linear hv.toHeatEvolution c d,
    (continuousOn_const.mul hu.cont).add (continuousOn_const.mul hv.cont)⟩

theorem add (hu : k.HeatPath u) (hv : k.HeatPath v) : k.HeatPath (u + v) := by
  simpa only [one_smul] using hu.linear hv 1 1

theorem sub (hu : k.HeatPath u) (hv : k.HeatPath v) : k.HeatPath (u - v) := by
  simpa only [one_smul, neg_one_smul, sub_eq_add_neg] using hu.linear hv 1 (-1)

theorem smul (hu : k.HeatPath u) (c : ℝ) : k.HeatPath (c • u) := by
  simpa only [zero_smul, add_zero] using hu.linear hu c 0

theorem const (k : a.Potential) (c : ℝ) :
    k.HeatPath (fun _ => ContinuousMap.const X c) :=
  ⟨HeatEvolution.const k c, continuousOn_const⟩

theorem one (k : a.Potential) : k.HeatPath 1 := const k 1

end HeatPath
end Kahler.ComplexCover.Potential
