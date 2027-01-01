module

public import Kahler.HolomorphicChange
public import Kahler.AtlasScalar

/-! # Scalar and cutoff transformations from holomorphic transitions

The transition is allowed to depend on the centre. Only its germ in
the fixed chart is used. Once it has been related to the metric change,
every local C² scalar has the correct differential and mixed Hessian.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Matrix MeasureTheory Filter ComplexHessian ScalarHessian
open scoped Topology

variable {M E V ι κ : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [Fintype ι] [DecidableEq ι]
  {μ : Measure M} {ν : Measure V} {s : M → NormalPair ι E} {χ f : M → ℝ}
  {q : M → E → M} {F : M → E → ℂ}

namespace PotentialChart

/-- A fixed chart near y factors through the point chart at x = param y.
The differential is expressed in the same directions as the two metrics. -/
structure Transition (c : PotentialChart μ ν s χ) (q : M → E → M)
    (y : V) (hy : y ∈ c.U) where
  φ : V → E
  center : φ y = (s (c.param y)).x
  local_eq : c.param =ᶠ[𝓝 y] (q (c.param y)) ∘ φ
  hol : HolomorphicChange (s (c.param y)).X (s (c.param y)).Y c.X c.Y φ y
  jac : hol.jac y = (c.change y hy).A

namespace Transition
variable {c : PotentialChart μ ν s χ} {y : V} {hy : y ∈ c.U} (t : c.Transition q y hy)

theorem germ (hf : F (c.param y) =ᶠ[𝓝 (s (c.param y)).x] complexify (f ∘ q (c.param y))) :
    c.pull f =ᶠ[𝓝 y] (F (c.param y)) ∘ t.φ := by
  rw [← t.center] at hf
  filter_upwards [t.local_eq, t.hol.smooth.continuousAt.eventually hf] with v hv h
  simp only [pull, complexify, Function.comp_apply, hv, h]

include t in
theorem cutoff (hd : DifferentiableAt ℝ (χ ∘ q (c.param y)) (s (c.param y)).x) :
    grad c.X c.Y (c.pull χ) y = (c.change y hy).A *ᵥ
      grad (s (c.param y)).X (s (c.param y)).Y
        (complexify (χ ∘ q (c.param y))) (s (c.param y)).x := by
  rw [← t.center] at hd
  have d := t.hol.gradient (f := complexify (χ ∘ q (c.param y)))
    (Complex.ofRealCLM.differentiableAt.comp _ hd)
  rw [t.jac, t.center] at d
  rw [← d]
  have he := t.germ (F := fun x => complexify (χ ∘ q x)) (f := χ) EventuallyEq.rfl
  exact funext fun _ => dz_congr _ _ he

end Transition
end PotentialChart

namespace PotentialAtlas
open PotentialChart

variable [Fintype κ] {a : PotentialAtlas κ μ ν s}

abbrev Transitions (a : PotentialAtlas κ μ ν s) (q : M → E → M) :=
  ∀ i y, ∀ hy : y ∈ (a.chart i).U, (a.chart i).Transition q y hy

namespace Transitions
variable (t : a.Transitions q)
include t

theorem scalar (hd : ∀ x, ContDiffAt ℝ 2 (F x) (s x).x)
    (hf : ∀ x, F x =ᶠ[𝓝 (s x).x] complexify (f ∘ q x)) :
    a.Scalar f F := by
  constructor
  · intro i
    let c := a.chart i
    refine c.isOpen.contDiffOn_iff.mpr fun y hy => ?_
    let e := t i y hy
    have h := hd (c.param y)
    rw [← e.center] at h
    have h' : ContDiffAt ℝ 2 (c.pull f) y :=
      (h.comp y e.hol.smooth).congr_of_eventuallyEq (e.germ (hf _))
    exact Complex.reCLM.contDiff.contDiffAt.comp y h'
  · intro i y hy
    let e := t i y hy
    have h := hd ((a.chart i).param y)
    rw [← e.center] at h
    have he := e.germ (hf _)
    have tr := e.hol.testChange h (h.differentiableAt (by norm_num)) he he
    rw [e.center, e.jac] at tr
    exact tr

theorem center (sec : ∀ i, Cutoff.Sections (a.χ i) (a.chart i).param (a.chart i).U)
    (x : M) : q x (s x).x = x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((a.one x).trans_ne one_ne_zero)
  obtain ⟨b, hb, _, eq⟩ := sec i x (subset_tsupport _ (Function.mem_support.mpr hi))
  have e : (a.chart i).param (b x) = x := eq.self_of_nhds
  have h := (t i _ hb).local_eq.self_of_nhds
  rw [Function.comp_apply, (t i _ hb).center, e] at h
  exact h.symm

theorem cutoffs
    (cont : ∀ x, ContinuousAt (q x) (s x).x)
    (diff : ∀ i x, DifferentiableAt ℝ (a.χ i ∘ q x) (s x).x)
    (support : ∀ i, tsupport (a.χ i) ⊆ (a.chart i).region)
    (sec : ∀ i, Cutoff.Sections (a.χ i) (a.chart i).param (a.chart i).U) :
    a.Cutoffs q :=
  ⟨t.center sec, cont, diff, support, sec, fun i y hy => (t i y hy).cutoff (diff i _)⟩

end Transitions
end PotentialAtlas
end Kahler
