module

public import Kahler.QuadraticDomain
public import Kahler.BoundedPSH
import Kahler.Pluripotential.PSHSubmean

/-! # Quadratic lower barriers for the ordered energy comparison

The domain parameter is the squared Euclidean radius. The coefficient
of the lower barrier is chosen separately for each compact obstacle.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open Set MeasureTheory MixedGradient

variable {m : ℕ}
local notation "Y" => (Fin m → ℂ)

def quadraticBarrier (q : Y) (R : ℝ) (x : quadraticDomain q R) : ℝ :=
  mass (x.val - q) - R

theorem quadraticBarrier_spec (q : Y) (R : ℝ) :
    boundedPSH (quadraticDomain q R) (quadraticBarrier q R) ∧
    Continuous (quadraticBarrier q R) ∧ ∀ x, quadraticBarrier q R x < 0 := by
  obtain ⟨_,p,neg,_⟩ := quadraticDomain_exhaustion q R
  have ns (x : quadraticDomain q R) : quadraticBarrier q R x < 0 := neg x x.property
  refine ⟨⟨psh_domRestrict_iff.mpr ⟨p.cont.upperSemicontinuousOn,p.circleSubmean⟩,
    R,fun x => ?_⟩,continuousOn_iff_continuous_domRestrict.mp p.cont,ns⟩
  rw [abs_of_neg (ns x),quadraticBarrier,neg_sub]
  exact sub_le_self _ (mass_nonneg _)

end Kahler.InverseCapacity
