module

public import Kahler.HolderSpaces.LittleSmoothFamily
public import Kahler.LinearizedTrace
public import Kahler.LogDet
public import Kahler.MatrixInverse

/-! # Two scalar operations on variable matrix fields

Only the value of the leading matrix at the central parameter must be
checked. Compactness then gives one common parameter neighborhood.
-/
@[expose] public section
namespace Kahler.Little.SmoothFamilyAt
open MatrixCalculus Set
open scoped ContDiff ComplexOrder Matrix.Norms.Operator

variable {P X I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MetricSpace X]
  [CompactSpace X] [Fintype I] [DecidableEq I] {β : ℝ} {p : P}
  {g r : P → X → Matrix I I ℂ}

local notation "Mat" => Matrix I I ℂ

theorem logDetReal (h : SmoothFamilyAt β g p) (pos : ∀ x, (g p x).PosDef) :
    SmoothFamilyAt β (fun q x => (Complex.log (g q x).det).re) p := by
  let U := {A : Mat | A.det ∈ Complex.slitPlane}
  have op : IsOpen U := Complex.isOpen_slitPlane.preimage continuous_id.matrix_det
  refine h.postcomp (φ := fun A => (Complex.log A.det).re) op ?_ ?_
  · exact fun A ha => (Complex.reCLM.contDiff.contDiffAt.comp A
      (contDiff_logDet (g := id) contDiffAt_id ha)).contDiffWithinAt
  · exact fun x => Complex.mem_slitPlane_iff.mpr (.inl (Complex.pos_iff.mp (pos x).det_pos).1)

theorem traceReal (h : SmoothFamilyAt β g p) (s : SmoothFamilyAt β r p)
    (pos : ∀ x, (g p x).PosDef) :
    SmoothFamilyAt β (fun q x => relativeReal (g q x) (r q x)) p := by
  let U := {A : Mat × Mat | A.1.det ≠ 0}
  have op : IsOpen U := isOpen_ne_fun continuous_fst.matrix_det continuous_const
  refine (h.prod s).postcomp (φ := fun A => relativeReal A.1 A.2) op ?_
    (fun x => (pos x).det_pos.ne')
  intro A ha
  have inv : ContDiffAt ℝ ∞ (fun M : Mat × Mat => M.1⁻¹) A :=
    MatrixCalculus.contDiff_inv contDiffAt_fst (isUnit_iff_ne_zero.mpr ha)
  let L := Complex.reCLM.comp (Matrix.traceLinearMap I ℝ ℂ).toContinuousLinearMap
  exact (L.contDiff.contDiffAt.comp A (inv.mul contDiffAt_snd)).contDiffWithinAt

end Kahler.Little.SmoothFamilyAt

