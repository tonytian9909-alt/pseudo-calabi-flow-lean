module

public import Kahler.CoverBiholomorph
public import Kahler.Energy.CoverAubinCocycleSegment
public import Kahler.CoverShift
import Mathlib.Tactic.NormNum

/-! # Transport of global perturbations in a fixed Kähler class

One equality of background metrics suffices to transport every represented
perturbation. Positivity follows by congruence at the image point.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Matrix ComplexHessian ComplexCoordinates
open PotentialChart (complexify smooth_complexify)
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {σ : M → M} {v b b' u u' : a.Potential}
  {φ ψ : M → ℝ}

theorem Represents.add (p : b.Represents v ψ) (q : v.Represents u φ) :
    b.Represents u (ψ + φ) := by
  intro i y hy
  rw [Pi.add_apply, ← p i y hy, ← q i y hy, add_comm, sub_add_sub_cancel]

namespace MetricPull
variable (pull : b.MetricPull b' σ)

include pull in
theorem change_target {v : a.Potential}
    (e : ∀ i y, y ∈ (a.e i).source → v.metric i y = b'.metric i y) :
    b.MetricPull v σ := by
  intro i j y hy hz
  rw [e i y hy, pull hy hz]

include pull in
theorem same_target {v : a.Potential} (p : b.MetricPull v σ)
    (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) : b'.metric i y = v.metric i y := by
  obtain ⟨j,hz⟩ := a.covers (σ (a.e i y))
  rw [pull hy hz,p hy hz]

include pull in
theorem shift (c : ℝ) : b.MetricPull (b'.shift c) σ := by
  intro i j y hy hz
  rw [shift_metric, pull hy hz]

variable (hol : a.MapsHolomorphically σ) (rep : b.Represents u φ)
include pull hol rep

theorem perturb {i j : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source)
    (hz : σ (a.e i y) ∈ (a.e j).target) :
    b'.metric i y + gram X Y (complexify ((φ ∘ σ) ∘ a.e i)) y =
      jac (a.inCharts σ i j) y * u.metric j (a.inCharts σ i j y) *
        (jac (a.inCharts σ i j) y)ᴴ := by
  have src : a.inCharts σ i j y ∈ (a.e j).source := (a.e j).map_target hz
  rw [hol.hessian rep.twice hy hz, rep.gram src, pull hy hz, Matrix.mul_sub, Matrix.sub_mul,
    add_sub_cancel]

theorem represented (q : b'.Represents u' (φ ∘ σ)) : u.MetricPull u' σ := by
  intro i j y hy hz
  rw [← pull.perturb hol rep hy hz, q.gram hy, add_sub_cancel]

/-- The gauge of the target charts may differ from the source gauge. -/
theorem exists_representative :
    ∃ v, b'.Represents v (φ ∘ σ) ∧ u.MetricPull v σ := by
  have pos (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) :
      (gram X Y (complexify (b'.v i + (φ ∘ σ) ∘ a.e i)) y).PosDef := by
    obtain ⟨j,hz⟩ := a.covers (σ (a.e i y))
    have hs := (smooth_complexify (hol.twice rep.twice i)).contDiffAt
      ((a.e i).open_source.mem_nhds hy)
    have lin : gram X Y (complexify (b'.v i + (φ ∘ σ) ∘ a.e i)) y =
        b'.metric i y + gram X Y (complexify ((φ ∘ σ) ∘ a.e i)) y := by
      simpa only [one_mul, one_smul] using!
        gram_real_linear X Y 1 1 ((b'.smooth_at hy).of_le (by norm_num)) hs
    rw [lin, pull.perturb hol rep hy hz]
    apply PosDef.mul_mul_conjTranspose_same _ (vecMul_injective_of_isUnit
      ((jac (a.inCharts σ i j) y).isUnit_iff_isUnit_det.mpr (hol.unit hy hz)))
    exact u.positive _ _ ((a.e j).map_target hz)
  have q := b'.represents_add _ (hol.regular (by simp) rep.smooth) pos
  exact ⟨_,q,pull.represented hol rep q⟩

end MetricPull
end Kahler.ComplexCover.Potential
