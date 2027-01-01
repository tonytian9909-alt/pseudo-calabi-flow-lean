module

public import Kahler.CoverAtlas
public import PCF.W1pEstimate.Static.Volume

/-! # Moving-normal pressure charts from a complex cover

The pressure computation uses u in the normal slot and b in the
diagonal slot. Its measure is the volume of u itself. The local formula
for this volume allows us to use the same transition and partition as
the potential atlas for the reversed pair.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure.Atlas
open Kahler MeasureTheory Filter
open PotentialChart (complexify)
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace M] [MeasurableSpace M] {f g : M → ℝ}

section
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {μ ρ : Measure M} {ν : Measure V} {s : M → NormalPair ι E}
  {q : M → E → M} {F U : M → E → ℂ} {d : PotentialAtlas κ μ ν s}

/-- Only the first scalar is differentiated twice. The change of the
other covector needs differentiability just at the chart centre. -/
theorem of_volume_transforms (hv : ∀ i, Chart.BaseVolume (d.chart i) ρ)
    (t : d.Transitions q)
    (hd : ∀ x, ContDiffAt ℝ 2 (F x) (s x).x)
    (hu : ∀ x, DifferentiableAt ℝ (U x) (s x).x)
    (hf : ∀ x, F x =ᶠ[𝓝 (s x).x] complexify (f ∘ q x))
    (hg : ∀ x, U x =ᶠ[𝓝 (s x).x] complexify (g ∘ q x)) :
    ∀ i, ((of_volume d hv).chart i).Transforms f g F U := by
  intro i y hy
  let e := t i y hy
  let x := (d.chart i).param y
  have dF := hd x
  have dU := hu x
  rw [← e.center] at dF dU
  have tr := e.hol.testChange dF dU (e.germ (hf x)) (e.germ (hg x))
  rw [e.center, e.jac] at tr
  exact tr

end

variable [BorelSpace M] [CompactSpace M] {a : ComplexCover ι κ M}
  {b u : a.Potential} {φ : M → ℝ} (h : b.Represents u φ) (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {F U : M → (ι → ℂ) → ℂ}

theorem cover_base_volume (i : κ) :
    Chart.BaseVolume ((h.symm.atlas w ν).chart i) (u.volume ν) :=
  u.volume_chart ν i

/-- Moving-normal pressure atlas with its geometric volume. -/
def of_cover : Atlas κ (u.volume ν) ν (u.frame b) :=
  of_volume (h.symm.atlas w ν) (cover_base_volume h w ν)

theorem of_cover_background : (of_cover h w ν).Background :=
  of_volume_background _ (cover_base_volume h w ν)

theorem of_cover_cutoffs : (of_cover h w ν).Cutoffs (u.param b) :=
  of_volume_cutoffs _ (cover_base_volume h w ν) (h.symm.cutoffs w ν)

/-- The same moving-normal germs supply the chartwise regularity
of the scalar, including the third derivatives of the pressure. -/
theorem of_cover_smooth {m : WithTop ℕ∞} (hm : m ≤ 4)
    (hd : ∀ x, ContDiffAt ℝ m (F x) 0)
    (hf : ∀ x, F x =ᶠ[𝓝 0] complexify (f ∘ u.param b x)) :
    ∀ i, ContDiffOn ℝ m (f ∘ ((of_cover h w ν).chart i).param) ((of_cover h w ν).chart i).U := by
  intro i
  change ContDiffOn ℝ m (f ∘ a.e i) (a.e i).source
  refine (a.e i).open_source.contDiffOn_iff.mpr fun y hy => ?_
  have d := hd (a.e i y)
  rw [← u.toNormal_center b i y] at d
  have tr := ((u.toNormal_smooth b hy).restrict_scalars ℝ).of_le hm
  have he : complexify (f ∘ a.e i) =ᶠ[𝓝 y] F (a.e i y) ∘ u.toNormal b i y :=
    (h.symm.transitions w ν i y hy).germ (F := F) (f := f) (hf _)
  exact Complex.reCLM.contDiff.contDiffAt.comp y
    ((d.comp y tr).congr_of_eventuallyEq he)

theorem of_cover_transforms_of_differentiable
    (hd : ∀ x, ContDiffAt ℝ 2 (F x) 0)
    (hu : ∀ x, DifferentiableAt ℝ (U x) 0)
    (hf : ∀ x, F x =ᶠ[𝓝 0] complexify (f ∘ u.param b x))
    (hg : ∀ x, U x =ᶠ[𝓝 0] complexify (g ∘ u.param b x)) :
    ∀ i, ((of_cover h w ν).chart i).Transforms f g F U :=
  of_volume_transforms (cover_base_volume h w ν) (h.symm.transitions w ν) hd hu hf hg

theorem of_cover_transforms
    (hd : ∀ x, ContDiffAt ℝ 2 (F x) 0)
    (hu : ∀ x, ContDiffAt ℝ 1 (U x) 0)
    (hf : ∀ x, F x =ᶠ[𝓝 0] complexify (f ∘ u.param b x))
    (hg : ∀ x, U x =ᶠ[𝓝 0] complexify (g ∘ u.param b x)) :
    ∀ i, ((of_cover h w ν).chart i).Transforms f g F U :=
  of_cover_transforms_of_differentiable h w ν hd
    (fun x => (hu x).differentiableAt one_ne_zero) hf hg

end PCF.ContinuationEstimates.Static.Pressure.Atlas
