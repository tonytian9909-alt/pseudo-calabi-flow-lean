module

public import Kahler.WeakSecond
public import Kahler.LinearizedTest
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.NormNum

/-! # Real second derivatives on chart subdomains

The full bilinear derivative is one L² class. To differentiate the
first derivative evaluated on v, freeze the second slot. This fixes
the order of the two arguments without appealing to symmetry.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Set

/-- A family linear almost everywhere induces a linear map into Lᵖ.
The exceptional set may vary with the inputs. -/
def linearToLpOfAE {T Y F : Type*} [AddCommGroup T] [Module ℝ T]
    [MeasurableSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Y} {p : ENNReal} (D : T → Y → F) (mem : ∀ u, MemLp (D u) p μ)
    (add : ∀ u v, D (u + v) =ᵐ[μ] D u + D v)
    (smul : ∀ (c : ℝ) u, D (c • u) =ᵐ[μ] c • D u) : T →ₗ[ℝ] Lp F p μ where
  toFun u := (mem u).toLp _
  map_add' u v := MemLp.toLp_congr _ ((mem u).add (mem v)) (add u v)
  map_smul' c u := MemLp.toLp_congr _ ((mem u).const_smul c) (smul c u)

namespace ComplexCover
variable {ι κ X : Type*} [Fintype ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (i : κ) {U : Set (ι → ℂ)} (op : IsOpen U) (hd : IsCompact (closure U))
  (sub : closure U ⊆ (a.e i).source)
local notation "W" => (ι → ℂ)

include hd sub in
/-- U itself need not be open, so the same estimate applies on its closure. -/
theorem test_second_memLp (ξ : a.Test4) :
    MemLp (fderiv ℝ (fderiv ℝ (ξ.val ∘ a.e i))) 2 (ν.restrict U) := by
  have d := (ξ.property i).fderiv_of_isOpen (a.e i).open_source (m := 1) (by norm_num)
  exact memLp_of_continuousOn_closure ν hd
    ((d.continuousOn_fderiv_of_isOpen (a.e i).open_source le_rfl).mono sub)

def testSecondDifferential (op : IsOpen U) (hd : IsCompact (closure U))
    (sub : closure U ⊆ (a.e i).source) :
    a.Test4 →ₗ[ℝ] Lp (W →L[ℝ] W →L[ℝ] ℝ) 2 (ν.restrict U) := by
  refine linearToLpOfAE (fun ξ : a.Test4 => fderiv ℝ (fderiv ℝ (ξ.val ∘ a.e i)))
    (test_second_memLp ν i hd sub) ?_ ?_
  · intro ξ η
    filter_upwards [ae_restrict_mem op.measurableSet] with y hy
    have reg (u : a.Test4) : ContDiffAt ℝ (↑(2 : ℕ)) (u.val ∘ a.e i) y :=
      ((u.property i).contDiffAt ((a.e i).open_source.mem_nhds (sub (subset_closure hy)))).of_le
        (by norm_num)
    ext v w
    have eq := congrArg (fun T : W [×2]→L[ℝ] ℝ => T ![v,w])
      (iteratedFDeriv_add_apply (reg ξ) (reg η))
    simp only [add_apply, iteratedFDeriv_two_apply] at eq
    exact eq
  · intro c ξ
    filter_upwards with y
    change fderiv ℝ (fderiv ℝ (c • (ξ.val ∘ a.e i))) y = _
    simp only [fderiv_const_smul_field, Pi.smul_apply]

theorem testSecondDifferential_ae (ξ : a.Test4) :
    testSecondDifferential ν i op hd sub ξ =ᵐ[ν.restrict U]
      fderiv ℝ (fderiv ℝ (ξ.val ∘ a.e i)) :=
  (test_second_memLp ν i hd sub ξ).coeFn_toLp

theorem testSecondDifferential_norm_sq (ξ : a.Test4) :
    ‖testSecondDifferential ν i op hd sub ξ‖ ^ 2 =
      ∫ y in U, ‖fderiv ℝ (fderiv ℝ (ξ.val ∘ a.e i)) y‖ ^ 2 ∂ν :=
  norm_toL2_sq (test_second_memLp ν i hd sub ξ)

include op sub in
theorem weak_testSecondDifferential (ξ : a.Test4) :
    HasWeakSecondOn ν U (fderiv ℝ (ξ.val ∘ a.e i)) (fderiv ℝ (fderiv ℝ (ξ.val ∘ a.e i))) :=
  hasWeakSecondOn_of_c1 ν op
    (((ξ.property i).mono (subset_closure.trans sub)).fderiv_of_isOpen op (by norm_num))

end ComplexCover
end Kahler
