module

public import Kahler.Energy.CoverAubinFirstVariation
public import Kahler.JointBoundary
import Kahler.ConvexParameter
import Kahler.CoverPartition

/-! # The Aubin–Mabuchi first variation up to a time boundary

A jointly continuous pointwise derivative gives a derivative in the
uniform norm on a compact space. Applying the first variation there
keeps the original time domain, including the initial right derivative.
-/

@[expose] public section
namespace Kahler
open Set MeasureTheory
open scoped ContDiff

/-- The convex time domain may be unbounded. A common continuous speed
on the product suffices to differentiate the path in the uniform norm. -/
theorem TimeIntegral.derivWithin_continuousMap {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {I : Set ℝ} {t : ℝ} {p : ℝ → C(M,ℝ)} {g : ℝ → M → ℝ}
    (cv : Convex ℝ I) (ht : t ∈ I)
    (cg : ContinuousOn (Function.uncurry g) (I ×ˢ univ))
    (d : ∀ r ∈ I, ∀ x, HasDerivWithinAt (fun s => p s x) (g r x) I r) :
    HasDerivWithinAt p ⟨g t, slice cg ht⟩ I t := by
  let G : C(I × M,ℝ) := ⟨fun z => g z.1 z.2,
    cg.comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨z.1.property,mem_univ _⟩)⟩
  let V : ℝ → C(M,ℝ) := Subtype.val.extend G.curry 0
  have eq (r) (hr : r ∈ I) : V r = ⟨g r,slice cg hr⟩ :=
    Subtype.val_injective.extend_apply G.curry 0 ⟨r,hr⟩
  have ct : ContinuousOn V I := continuousOn_iff_continuous_domRestrict.mpr
    (G.curry.continuous.congr fun r => (eq r r.property).symm)
  have c : ContinuousOn (fun r => ContinuousLinearMap.toSpanSingleton ℝ (V r)) I :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := C(M,ℝ))).continuous.comp_continuousOn ct
  rw [← eq t ht,hasDerivWithinAt_iff_hasFDerivWithinAt]
  refine hasFDerivWithinAt_of_eval (ContinuousMap.evalCLM ℝ)
    (fun _ _ h => ContinuousMap.ext h) cv c ?_ ht
  intro r hr x
  rw [ContinuousLinearMap.comp_toSpanSingleton,eq r hr]
  exact (d r hr x).hasFDerivWithinAt

namespace ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M] [Fintype κ]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  {a : ComplexCover ι κ M} (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {u : ℝ → a.Potential} {U : ℝ → M → ℝ} {v : M → ℝ} {t : ℝ}

/-- A joint C¹ scalar path in the fixed charts suffices. The potential
representatives are required only at times in the interval. -/
theorem aubinMabuchi_derivWithin_of_joint {I : Set ℝ} (cv : Convex ℝ I)
    (unique : UniqueDiffOn ℝ I) (rep : ∀ r ∈ I, b.Represents (u r) (U r))
    (reg : ∀ i, ContDiffOn ℝ 1 (fun z : ℝ × (ι → ℂ) => U z.1 (a.e i z.2))
      (I ×ˢ (a.e i).source))
    (ht : t ∈ I) (vel : ∀ x, HasDerivWithinAt (fun s => U s x) (v x) I t) :
    HasDerivWithinAt (fun s => b.aubinMabuchi ν (u s) (U s))
      (∫ x, v x ∂(u t).probability ν) I t := by
  obtain ⟨cg,d⟩ := a.time_regular_within (φ := U) unique reg
  let q : I → C(M,ℝ) := fun r => ⟨U r,a.continuous_test (rep r r.property).twice⟩
  let p : ℝ → C(M,ℝ) := Subtype.val.extend q 0
  have eq (r) (hr : r ∈ I) : ⇑(p r) = U r :=
    congrArg DFunLike.coe (Subtype.val_injective.extend_apply q 0 ⟨r,hr⟩)
  have rep' (r) (hr : r ∈ I) : b.Represents (u r) (p r) := by rw [eq r hr]; exact rep r hr
  have dp := TimeIntegral.derivWithin_continuousMap (p := p) cv ht cg
    (fun r hr x => (d r hr x).congr_of_mem (fun s hs => congrFun (eq s hs) x) hr)
  have value : (fun x => derivWithin (fun s => U s x) I t) = v :=
    funext fun x => (vel x).derivWithin (unique t ht)
  rw [← value]
  refine (aubinMabuchi_derivWithinAt a.cutoffs ν rep' ht dp).congr_of_mem ?_ ht
  intro r hr
  rw [eq r hr]

variable (rep : ∀ r ∈ Ici (0:ℝ), b.Represents (u r) (U r))
  (reg : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (ι → ℂ) => U z.1 (a.e i z.2))
    (Ici 0 ×ˢ (a.e i).source))
  (ht : t ∈ Ici (0:ℝ))
  (vel : ∀ x, HasDerivWithinAt (fun s => U s x) (v x) (Ici 0) t)
include rep reg ht vel

theorem aubinMabuchi_deriv_Ici :
    HasDerivWithinAt (fun s => b.aubinMabuchi ν (u s) (U s))
      (∫ x, v x ∂(u t).probability ν) (Ici 0) t :=
  b.aubinMabuchi_derivWithin_of_joint ν (convex_Ici _) (uniqueDiffOn_Ici _) rep
    (fun i => (reg i).of_le (by simp)) ht vel

/-- The energy level need not be zero. -/
theorem mean_zero_of_aubinMabuchi_const {E : ℝ}
    (energy : ∀ s ∈ Ici (0:ℝ), b.aubinMabuchi ν (u s) (U s) = E) :
    (∫ x, v x ∂(u t).probability ν) = 0 :=
  (uniqueDiffOn_Ici 0 t ht).eq_deriv _ (b.aubinMabuchi_deriv_Ici ν rep reg ht vel)
    ((hasDerivWithinAt_const t (Ici 0) E).congr_of_mem energy ht)

end ComplexCover.Potential
end Kahler
