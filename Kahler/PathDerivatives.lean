module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Compact

/-! # Spatial derivatives of families with values in a path space

Smooth dependence on small spatial translations in the uniform path
norm gives joint continuity of every spatial derivative, including at
time endpoints. No time derivative is taken. Only the passage from
fixed directions to the operator norm uses finite dimensionality.
-/
@[expose] public section
namespace Kahler
open Set Filter
open scoped Topology ContDiff

variable {A W F : Type*} [TopologicalSpace A]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a finite-dimensional source it suffices to test each fixed tuple
of directions for continuity of a family of multilinear maps. -/
theorem continuousOn_multilinear_of_apply [FiniteDimensional ℝ W] {k : ℕ}
    {D : Set A} {L : A → W [×k]→L[ℝ] F}
    (h : ∀ m, ContinuousOn (fun a => L a m) D) : ContinuousOn L D := by
  induction k with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ W F
    exact e.toHomeomorph.isInducing.continuousOn_iff.mpr (h 0)
  | succ k ih =>
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => W) F
    apply e.toHomeomorph.isInducing.continuousOn_iff.mpr
    apply continuousOn_clm_apply.mpr
    exact fun v => ih fun m => h (Fin.cons v m)

/-- A local path-valued representative of the spatial translations.
The neighborhood of zero may depend on the center, but is common to
all times in the compact set. -/
def SmoothPathGerms (f : A → W → F) (s : Set A) [CompactSpace s] (U : Set W) : Prop :=
  ∀ y ∈ U, ∃ w : W → C(↥s, F), ContDiffAt ℝ ∞ w 0 ∧
    ∀ᶠ b in 𝓝 0, ∀ r : s, w b r = f r (y + b)

namespace SmoothPathGerms
variable {f : A → W → F} {s : Set A} [CompactSpace s] {U : Set W}

theorem representative (h : SmoothPathGerms f s U) {y : W} (hy : y ∈ U) :
    ∃ g : W → C(↥s, F), ContDiffAt ℝ ∞ g y ∧
      ∀ᶠ z in 𝓝 y, ∀ r : s, g z r = f r z := by
  obtain ⟨w,hw,eq⟩ := h y hy
  have shift : ContDiffAt ℝ ∞ (fun z => z - y) y := contDiffAt_id.sub contDiffAt_const
  have reg : ContDiffAt ℝ ∞ w (y - y) := by simpa using hw
  refine ⟨_,reg.comp (f := fun z => z - y) y shift,?_⟩
  have lim : Tendsto (fun z => z - y) (𝓝 y) (𝓝 0) := by
    simpa using shift.continuousAt.tendsto
  filter_upwards [lim.eventually eq] with z hz r
  exact (hz r).trans (by rw [add_sub_cancel])

theorem contDiffAt (h : SmoothPathGerms f s U) {t : A} (ht : t ∈ s)
    {y : W} (hy : y ∈ U) : ContDiffAt ℝ ∞ (f t) y := by
  obtain ⟨g,reg,eq⟩ := h.representative hy
  let ev : C(↥s, F) →L[ℝ] F := ContinuousMap.evalCLM ℝ ⟨t,ht⟩
  apply (ev.contDiff.contDiffAt.comp y reg).congr_of_eventuallyEq
  exact eq.mono fun z hz => (hz ⟨t,ht⟩).symm

theorem contDiffOn (h : SmoothPathGerms f s U) {t : A} (ht : t ∈ s) :
    ContDiffOn ℝ ∞ (f t) U :=
  fun _ hy => (h.contDiffAt ht hy).contDiffWithinAt

/-- A fixed contraction is jointly continuous even for an
infinite-dimensional spatial parameter. -/
theorem continuousOn_iteratedFDeriv_apply [T2Space A] (h : SmoothPathGerms f s U)
    {k : ℕ} (m : Fin k → W) :
    ContinuousOn (fun z : A × W => iteratedFDeriv ℝ k (f z.1) z.2 m) (s ×ˢ U) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro p
  obtain ⟨g,reg,eq⟩ := h.representative p.property.2
  have y : ContinuousAt (fun q : ↥(s ×ˢ U) => q.val.2) p :=
    continuous_subtypeVal.snd.continuousAt
  have t : ContinuousAt (fun q : ↥(s ×ˢ U) => (⟨q.val.1,q.property.1⟩ : s)) p :=
    (continuous_subtypeVal.fst.subtype_mk _).continuousAt
  have d := (reg.continuousAt_iteratedFDeriv (k := k) (by simp)).comp
    (f := fun q : ↥(s ×ˢ U) => q.val.2) y
  apply ((d.eval_const m).eval t).congr
  filter_upwards [y.eventually (eventually_eventually_nhds.mpr eq),
    y.eventually ((reg.of_le (m := k) (by simp)).eventually (by simp))] with q hq rq
  let ev : C(↥s, F) →L[ℝ] F := ContinuousMap.evalCLM ℝ ⟨q.val.1,q.property.1⟩
  have agree : ev ∘ g =ᶠ[𝓝 q.val.2] f q.val.1 :=
    hq.mono fun z hz => hz ⟨q.val.1,q.property.1⟩
  have deriv := (agree.iteratedFDeriv ℝ k).eq_of_nhds
  rw [ev.iteratedFDeriv_comp_left rq le_rfl] at deriv
  exact congrArg (fun L : W [×k]→L[ℝ] F => L m) deriv

/-- Joint continuity in the multilinear operator norm. -/
theorem continuousOn_iteratedFDeriv [T2Space A] [FiniteDimensional ℝ W]
    (h : SmoothPathGerms f s U) (k : ℕ) :
    ContinuousOn (fun z : A × W => iteratedFDeriv ℝ k (f z.1) z.2) (s ×ˢ U) :=
  continuousOn_multilinear_of_apply h.continuousOn_iteratedFDeriv_apply

end SmoothPathGerms
end Kahler
