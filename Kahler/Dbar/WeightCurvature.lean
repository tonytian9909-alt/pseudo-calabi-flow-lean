module

public import Kahler.DomainPSH
public import Kahler.LeviMeasure
import Kahler.Pluripotential.WeakLeviLimit
import Kahler.Pluripotential.WeakLeviPSH

/-! # Lower curvature bounds in the line bundle convention

A trivial line bundle with squared norm exp(-2φ) has curvature
2i∂∂̄φ. Subtracting δ times the Kähler form with potential P leaves
the Levi current of 2φ - δP. For C² weights this is equivalent to
the pointwise matrix inequality with no multiplier on δ.
-/

@[expose] public section
namespace Kahler
open MeasureTheory ComplexHessian ComplexCoordinates
open PotentialChart (complexify)
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set (ι → ℂ)}
  {Ψ P : (ι → ℂ) → ℝ}

theorem hasLeviMeasures_iff_psh_of_C2 (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (op : IsOpen U) (reg : ContDiffOn ℝ 2 Ψ U) :
    HasLeviMeasures ν U Ψ ↔ ContinuousPSHOn U Ψ :=
  ⟨fun h => h.weak.psh op, fun h => (h.weak_of_classical ν op reg).measures op⟩

/-- For Ψ twice the local weight the lower curvature bound is δ. -/
theorem line_curvature_iff (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (op : IsOpen U) (reg : ContDiffOn ℝ 2 Ψ U) (sm : ContDiffOn ℝ 2 P U) (δ : ℝ) :
    HasLeviMeasures ν U (fun z => Ψ z - δ * P z) ↔
      ∀ z ∈ U, (gram X Y (complexify Ψ) z - δ • gram X Y (complexify P) z).PosSemidef :=
  (hasLeviMeasures_iff_psh_of_C2 ν op (reg.sub (contDiffOn_const.mul sm))).trans
    (continuousPSHOn_sub_mul_iff_gram op reg sm δ)

end Kahler
