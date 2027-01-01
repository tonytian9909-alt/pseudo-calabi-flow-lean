module

public import Kahler.Pluripotential.Plurisubharmonic
import Kahler.ComplexHessianMap

/-! # Restriction, maxima and classical tests for continuous PSH functions -/
@[expose] public section
namespace Kahler
open Set Filter ComplexCoordinates ComplexHessian
open PotentialChart (complexify)
open scoped Topology ComplexOrder

section Comparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U V : Set E} {u v : E → ℝ}

theorem ContinuousPSHOn.mono (p : ContinuousPSHOn U u) (sub : V ⊆ U) :
    ContinuousPSHOn V u :=
  ⟨p.cont.mono sub,fun x d hd r hr inside =>
    p.compare x d hd r hr (fun z hz => sub (inside z hz))⟩

/-- The boundary majorant for a maximum works for both functions,
so comparison applies without any regularity assumption at ties. -/
theorem ContinuousPSHOn.max (p : ContinuousPSHOn U u) (q : ContinuousPSHOn U v) :
    ContinuousPSHOn U (fun x => max (u x) (v x)) := by
  refine ⟨p.cont.sup q.cont,?_⟩
  intro x d hd r hr inside h ch hh edge t ht
  exact max_le
    (p.compare x d hd r hr inside h ch hh (fun z hz => (max_le_iff.mp (edge z hz)).1) t ht)
    (q.compare x d hd r hr inside h ch hh (fun z hz => (max_le_iff.mp (edge z hz)).2) t ht)

end Comparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set (ι → ℂ)}
  {u v : (ι → ℂ) → ℝ}

/-- This local assertion does not require continuity of the functions. -/
theorem LeviUpperTest.max (p : LeviUpperTest U u) (q : LeviUpperTest U v) :
    LeviUpperTest U (fun x => max (u x) (v x)) := by
  intro x hx g hg eq bound
  rcases le_total (u x) (v x) with h|h
  · exact q x hx g hg (eq.trans (max_eq_right h))
      (bound.mono fun _ h' => (max_le_iff.mp h').2)
  · exact p x hx g hg (eq.trans (max_eq_left h))
      (bound.mono fun _ h' => (max_le_iff.mp h').1)

/-- On a classical potential, second-order upper tests reduce to the
Levi form of the potential itself. -/
theorem continuousPSHOn_iff_gram (op : IsOpen U) (reg : ContDiffOn ℝ 2 u U) :
    ContinuousPSHOn U u ↔ ∀ x ∈ U, (gram X Y (complexify u) x).PosSemidef := by
  have d (x : ι → ℂ) (hx : x ∈ U) := reg.contDiffAt (op.mem_nhds hx)
  refine ⟨fun p x hx => p.levi op x hx u (d x hx) rfl (Eventually.of_forall fun _ => le_rfl),?_⟩
  intro pos
  refine (continuousPSHOn_iff op).mpr ⟨reg.continuousOn,?_⟩
  intro x hx g hg eq bound
  have m : IsLocalMin (g-u) x := by
    filter_upwards [bound] with y hy
    rw [Pi.sub_apply, Pi.sub_apply, eq,sub_self]
    exact sub_nonneg.mpr hy
  have p := gram_posSemidef_of_isLocalMin (u := g-u) (hg.sub (d x hx)) m
  have e : complexify (g-u) = complexify g - complexify u :=
    funext fun _ => Complex.ofReal_sub _ _
  rw [e,gram_sub X Y (f := complexify g) (g := complexify u)
    (contDiff_ofReal hg) (contDiff_ofReal (d x hx))] at p
  simpa only [sub_add_cancel] using p.add (pos x hx)

/-- Real affine functions are PSH on any subset. -/
theorem ContinuousPSHOn.affine (U : Set (ι → ℂ)) (L : (ι → ℂ) →L[ℝ] ℝ) (c : ℝ) :
    ContinuousPSHOn U (fun x => L x + c) := by
  have d : ContDiff ℝ 2 (fun x => L x + c) := L.contDiff.add contDiff_const
  refine ContinuousPSHOn.mono ((continuousPSHOn_iff_gram isOpen_univ d.contDiffOn).mpr ?_)
    (subset_univ _)
  intro x _
  have f : fderiv ℝ (fun y => L y + c) = fun _ => L :=
    funext fun _ => (L.hasFDerivAt.add_const c).fderiv
  rw [gram_eq_fromRealSecond d.contDiffAt, f, fderiv_const_apply, map_zero]
  exact Matrix.PosSemidef.zero

end Kahler
