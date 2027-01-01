module

public import Kahler.FiberChart
public import Kahler.CoverUpperTrace
import Kahler.CoverSegment

/-! # Complex Hessians on the vertical coordinate line

The restriction is evaluated at the original fiber variable. The test
has only local regularity in the chart, and the cutoff extended by zero
need only agree with the test on a neighborhood of that point.
-/
@[expose] public section
namespace Kahler
open ComplexCoordinates ComplexHessian Filter
open PotentialChart (complexify)
open scoped Topology ComplexOrder

/-- Pullback by an affine map sends the two pairs of constant directions
to their images. The derivative need not be onto or injective. -/
theorem ComplexHessian.dz_dbar_affine {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : D → E} {A : D →L[ℝ] E} {x : D} {u : E → ℂ}
    (h : ∀ y, HasFDerivAt φ A y) (reg : ContDiffAt ℝ 2 u (φ x)) (p q s t : D) :
    dz p q (dbar s t (u ∘ φ)) x = dz (A p) (A q) (dbar (A s) (A t) u) (φ x) := by
  have eq : dbar s t (u ∘ φ) =ᶠ[𝓝 x] (dbar (A s) (A t) u) ∘ φ := by
    filter_upwards [(h x).continuousAt.eventually (reg.eventually (by simp))] with y hy
    rw [Function.comp_apply,dbar,dbar,
      ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y (h y)).fderiv]
    rfl
  have hd := (contDiff_dbar (A s) (A t) reg (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [dz_congr p q eq, dz, (hd.hasFDerivAt.comp x (h x)).fderiv]
  rfl

variable {m : ℕ}
local notation "W" => (Fin (m+1) → ℂ)
local notation "B" => (Fin m → ℂ)

theorem ComplexCoordinates.gram_plane {f : W → ℝ} {y : B} {w : ℂ}
    (reg : ContDiffAt ℝ 2 f ((planeSplit m).symm (y,w))) :
    dz 1 Complex.I (dbar 1 Complex.I (complexify fun z => f ((planeSplit m).symm (y,z)))) w =
      gram X Y (complexify f) ((planeSplit m).symm (y,w)) 0 0 := by
  let T := (planeSplit m).symm.toContinuousLinearMap.restrictScalars ℝ
  let A := T.comp (ContinuousLinearMap.inr ℝ B ℂ)
  have h (z : ℂ) : HasFDerivAt (fun s => (planeSplit m).symm (y,s)) A z :=
    T.hasFDerivAt.comp z (hasFDerivAt_prodMk_right y z)
  have e (b : ℂ) : A b = Pi.single (0 : Fin (m+1)) b := by
    change (planeSplit m).symm (0,b) = _
    ext i : 1
    cases i using Fin.cases <;> simp
  have eq := dz_dbar_affine (x := w) (u := complexify f) h (contDiff_ofReal reg)
    1 Complex.I 1 Complex.I
  rw [e,e] at eq
  exact eq

namespace ComplexCover
variable {κ M : Type*} [MetricSpace M] {a : ComplexCover (Fin (m+1)) κ M}
  {g : a.Potential} {χ : M → ℝ} {i : κ} {w : ℂ} {L : ℝ}

/-- The sign is that of the upper bound on the negative of the cutoff. -/
theorem Potential.HessianUpperAt.plane {y : Fin m → ℂ} (reg : a.Twice χ)
    (src : (y,w) ∈ (a.planeParam i).source)
    (bd : g.HessianUpperAt (fun x => -χ x) L (a.planeParam i (y,w))) :
    -(dz 1 Complex.I (dbar 1 Complex.I (complexify fun z => a.planeTest i χ (y,z))) w).re ≤
      L * (g.metric i ((planeSplit m).symm (y,w)) 0 0).re := by
  let z := (planeSplit m).symm (y,w)
  have hz : z ∈ (a.e i).source := src
  have d := (reg i).contDiffAt ((a.e i).open_source.mem_nhds hz)
  have ev : (complexify fun s => a.planeTest i χ (y,s)) =ᶠ[𝓝 w]
      (complexify fun s => (χ ∘ a.e i) ((planeSplit m).symm (y,s))) := by
    have cont : Continuous (fun s : ℂ => (y,s)) := continuous_const.prodMk continuous_id
    filter_upwards [cont.continuousAt.eventually ((a.planeParam i).open_source.mem_nhds src)]
      with s hs
    exact congrArg Complex.ofReal (Set.indicator_of_mem (show (y,s) ∈ (a.planeParam i).source from hs)
      (χ ∘ a.planeParam i))
  rw [dz_congr _ _ (ev.eventuallyEq_nhds.mono fun _ e => dbar_congr _ _ e),gram_plane d]
  have diag := (Complex.nonneg_iff.mp ((bd i z hz rfl).diag_nonneg (i := 0))).1
  have eq := gram_real_linear X Y (-1) 0 (contDiff_ofReal d) (contDiff_ofReal d)
  simp only [neg_one_mul,zero_mul,add_zero,neg_one_smul,zero_smul] at eq
  change 0 ≤ (((L : ℂ) • g.metric i z - gram X Y (complexify fun t => -(χ ∘ a.e i) t) z) 0 0).re at diag
  rw [eq,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul,
    Matrix.neg_apply,Complex.neg_re] at diag
  exact sub_nonneg.mp diag

end ComplexCover
end Kahler
