module

public import Kahler.LocalMASmooth
public import Kahler.BoundedPSH
import Kahler.LocalMAAffine

/-! # Constant potentials carry no top Monge–Ampère mass

Positive dimension matters here, since the zeroth exterior power
of the zero form is the unit.
-/
@[expose] public section
namespace Kahler
open Set MeasureTheory LocalMixed
open scoped ComplexOrder ContDiff

theorem LocalMixed.form_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (x : ι → ℂ) : form (fun _ => c) x = 0 := by
  have sm : ContDiffAt ℝ 2 (fun _ : ι → ℂ => (0 : ℝ)) x := contDiffAt_const
  simpa only [zero_mul,zero_add,zero_smul] using form_const_mul_add sm 0 c

namespace InverseCapacity
variable {m : ℕ} {D : Set (Fin m → ℂ)} {MA : (D → ℝ) → Measure D}

theorem LocalOperator.const_zero (ma : LocalOperator D MA) (od : IsOpen D)
    (hm : 0 < m) (c : ℝ) : MA (fun _ => c) = 0 := by
  let f : (Fin m → ℂ) → ℝ := fun _ => c
  have sm : ContDiff ℝ ∞ f := contDiff_const
  have p : ContinuousPSHOn D f := by
    rw [continuousPSHOn_iff_gram od (sm.of_le (by simp)).contDiffOn]
    intro x _
    change (form (fun _ => c) x).PosSemidef
    rw [form_const]
    exact Matrix.PosSemidef.zero
  have h := boundedPSH_const D c
  have spec := ma (D.domRestrict f) h.1 h.2
  have zero (A : Matrix (Fin m) (Fin m) ℂ) : topWedgeDensity ((0:ℝ) • A) = 0 := by
    rw [topWedgeDensity_smul, Fintype.card_fin, zero_pow hm.ne', zero_mul]
  have vanish : topWedgeDensity (0 : Matrix (Fin m) (Fin m) ℂ) = 0 := by
    simpa only [zero_smul] using zero 0
  refine (spec.smooth_density od sm p).trans ?_
  simp only [f, form_const, vanish, ENNReal.ofReal_zero]
  exact withDensity_zero

end InverseCapacity
end Kahler
