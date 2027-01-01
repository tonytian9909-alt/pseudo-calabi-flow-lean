module

public import Kahler.CoverResolvent

/-! # Upper tests for a background form on a complex cover

The local test uses a C² function touching from above. It makes
sense without differentiating the potential or assuming that it is
continuous. Continuity can be imposed separately on an envelope.
-/
@[expose] public section
namespace Kahler.ComplexCover
open ComplexCoordinates ComplexHessian Filter
open PotentialChart (complexify)
open scoped Topology ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]

/-- Semipositivity tested by local C² upper supports in each chart. -/
def UpperTest (a : ComplexCover ι κ M) (θ : κ → (ι → ℂ) → Matrix ι ι ℂ) (u : M → ℝ) : Prop :=
  ∀ i y, y ∈ (a.e i).source → ∀ f : (ι → ℂ) → ℝ, ContDiffAt ℝ 2 f y →
    f y = u (a.e i y) → (∀ᶠ z in 𝓝 y, u (a.e i z) ≤ f z) →
    (θ i y + gram X Y (complexify f) y).PosSemidef

namespace UpperTest

variable {a : ComplexCover ι κ M} {θ : κ → (ι → ℂ) → Matrix ι ι ℂ}
  {u f : M → ℝ} (h : a.UpperTest θ u)
include h

theorem sub_const (b : ℝ) : a.UpperTest θ (fun x => u x - b) := by
  intro i y hy g hg eq le
  have p := h i y hy (fun z => g z + b) (hg.add contDiffAt_const)
    (eq_add_of_sub_eq eq.symm).symm (le.mono fun _ hz => sub_le_iff_le_add.mp hz)
  have e : gram X Y (complexify fun z => g z + b) y = gram X Y (complexify g) y := by
    apply gram_congr_const X Y (c := (b : ℂ))
    exact Eventually.of_forall fun z => Complex.ofReal_add (g z) b
  rwa [e] at p

theorem scale {c : ℝ} (hc : 0 < c) :
    a.UpperTest (fun i y => (c : ℂ) • θ i y) (fun x => c * u x) := by
  intro i y hy g hg eq le
  have p := h i y hy (fun z => c⁻¹ * g z) (contDiffAt_const.mul hg)
    (by rw [eq, inv_mul_cancel_left₀ hc.ne']) (le.mono fun _ hz => (le_inv_mul_iff₀ hc).mpr hz)
  have hg' : ContDiffAt ℝ 2 (complexify g) y := Complex.ofRealCLM.contDiff.contDiffAt.comp y hg
  have lin := gram_real_linear X Y c⁻¹ 0 hg' hg'
  simp only [zero_mul, zero_smul, add_zero] at lin
  simpa only [Complex.coe_smul, lin, smul_add, smul_inv_smul₀ hc.ne'] using p.smul hc.le

/-- A global upper obstacle gives a local test at every coincidence point. -/
theorem touch (hf : a.Twice f) (le : u ≤ f) (x : M) (eq : u x = f x) :
    (θ (a.index x) (a.point x) +
      gram X Y (complexify (f ∘ a.e (a.index x))) (a.point x)).PosSemidef := by
  apply h _ _ (a.point_mem x) _ ((hf _).contDiffAt ((a.e _).open_source.mem_nhds (a.point_mem x)))
  · rw [Function.comp_apply, point_eq, eq]
  · exact Eventually.of_forall fun z => le _

end UpperTest
end Kahler.ComplexCover
