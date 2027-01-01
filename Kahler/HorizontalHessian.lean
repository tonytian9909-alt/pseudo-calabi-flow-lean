module

public import Kahler.PlaneHessian
public import Kahler.FiberPencil

/-! # Horizontal Hessian of a pullback by the coordinate projection

The affine chain rule has no surjectivity hypothesis. The null vertical
direction is retained when inserting the Hessian into a determinant.
-/
@[expose] public section
namespace Kahler.ComplexCoordinates
open ComplexHessian MatrixCalculus
open PotentialChart (complexify)
open scoped ComplexOrder

variable {m : ℕ}
local notation "W" => (Fin (m+1) → ℂ)
local notation "B" => (Fin m → ℂ)
variable {u : (Fin m → ℂ) → ℝ} {z : Fin (m+1) → ℂ}

variable (m) in
private noncomputable def proj : W →L[ℝ] B :=
  (ContinuousLinearMap.fst ℝ B ℂ).comp ((planeSplit m).toContinuousLinearMap.restrictScalars ℝ)

private theorem proj_zero (m : ℕ) (c : ℂ) : proj m (Pi.single 0 c) = 0 := by
  funext i
  change (planeSplit m (Pi.single 0 c)).1 i = 0
  simp

private theorem proj_succ (i : Fin m) (c : ℂ) :
    proj m (Pi.single i.succ c) = Pi.single i c := by
  funext j
  change (planeSplit m (Pi.single i.succ c)).1 j = _
  simp [Pi.single_apply]

theorem contDiffAt_projection {k : WithTop ℕ∞} (reg : ContDiffAt ℝ k u (planeSplit m z).1) :
    ContDiffAt ℝ k (fun w => u (planeSplit m w).1) z :=
  reg.comp z (proj m).contDiff.contDiffAt

theorem gram_projection (reg : ContDiffAt ℝ 2 u (planeSplit m z).1) :
    gram X Y (complexify fun w => u (planeSplit m w).1) z =
      fiberLift (gram X Y (complexify u) (planeSplit m z).1) := by
  ext i j : 1
  have eq := dz_dbar_affine (x := z) (u := complexify u)
    (fun w => (proj m).hasFDerivAt (x := w)) (contDiff_ofReal reg) (X i) (Y i) (X j) (Y j)
  refine eq.trans ?_
  cases i using Fin.cases with
  | zero => simp [X,Y,proj_zero,dz]
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      have e : dbar (0 : B) 0 (complexify u) = 0 := by funext y; simp [dbar]
      simp [X,Y,proj_zero,e,dz]
    | succ j =>
      simp only [X,Y,proj_succ]
      rfl

theorem gram_projection_posSemidef_iff (reg : ContDiffAt ℝ 2 u (planeSplit m z).1) :
    (gram X Y (complexify fun w => u (planeSplit m w).1) z).PosSemidef ↔
      (gram X Y (complexify u) (planeSplit m z).1).PosSemidef := by
  rw [gram_projection reg,fiberLift_posSemidef_iff]

end Kahler.ComplexCoordinates
