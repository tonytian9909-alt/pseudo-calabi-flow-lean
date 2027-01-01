module

public import Kahler.CoverResolvent
public import Kahler.CoverUpperTrace
public import Kahler.TestDensity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Linarith

/-! # Extension of local scalar tests on a compact complex cover

A fourth-order cutoff is identically one near the closed set and
identically zero near every point outside the open set. Multiplication
by this cutoff preserves the germ of a barrier, including its Hessian.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set Filter
open scoped Topology

variable {ι κ X : Type*} [Fintype ι]

/-- Chartwise C² regularity restricted to U. Values outside U are arbitrary. -/
abbrev TwiceOn [TopologicalSpace X] (a : ComplexCover ι κ X) (U : Set X) (f : X → ℝ) :=
  ∀ i, ContDiffOn ℝ 2 (f ∘ a.e i) ((a.e i).source ∩ a.e i ⁻¹' U)

/-- An upper bound on the complex Hessian is a property of the germ. -/
theorem Potential.HessianUpperAt.congr [TopologicalSpace X] [DecidableEq ι]
    {a : ComplexCover ι κ X} {u : a.Potential} {f g : X → ℝ} {L : ℝ} {x : X}
    (h : u.HessianUpperAt f L x) (e : g =ᶠ[𝓝 x] f) : u.HessianUpperAt g L x := by
  intro i y hy hx
  have t : Tendsto (a.e i) (𝓝 y) (𝓝 x) := hx ▸ ((a.e i).continuousAt hy).tendsto
  have eq : PotentialChart.complexify (g ∘ a.e i) =ᶠ[𝓝 y]
      PotentialChart.complexify (f ∘ a.e i) :=
    (e.comp_tendsto t).mono fun _ eq => congrArg Complex.ofReal eq
  rw [ComplexHessian.gram_congr _ _ eq]
  exact h i y hy hx

variable [MetricSpace X] [CompactSpace X] (a : ComplexCover ι κ X)
  {U S : Set X} {f : X → ℝ}

/-- Approximate a continuous separator by a chart test, then use a smooth
transition with flat regions to recover exact separation on neighborhoods. -/
theorem local_cutoff (hu : IsOpen U) (hs : IsClosed S) (sub : S ⊆ U) :
    ∃ χ : a.Test4, (∀ x, χ.val x ∈ Icc (0 : ℝ) 1) ∧ tsupport χ.val ⊆ U ∧
      ∀ x ∈ S, χ.val =ᶠ[𝓝 x] 1 := by
  obtain ⟨f,zero,one,_⟩ := exists_continuous_zero_one_of_isClosed hu.isClosed_compl hs
    (disjoint_left.mpr fun _ hx h => hx (sub h))
  obtain ⟨g,near⟩ := a.approximate_test4 f.continuous (show (0 : ℝ) < 1/8 by norm_num)
  let z (x : X) := 2 * g.val x - 1/2
  have cz : Continuous z := (continuous_const.mul (a.continuous_test4 g)).sub continuous_const
  let χ : a.Test4 := ⟨Real.smoothTransition ∘ z, fun i =>
    Real.smoothTransition.contDiff.comp_contDiffOn
      ((contDiffOn_const.mul (g.property i)).sub contDiffOn_const)⟩
  refine ⟨χ,fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,?_,?_⟩
  · intro x hx
    by_contra out
    have eq : f x = 0 := zero out
    have lt : z x < 0 := by unfold z; linarith only [eq,(abs_le.mp (near x)).2]
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [cz.continuousAt.eventually (gt_mem_nhds lt)] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  · intro x hx
    have eq : f x = 1 := one hx
    have lt : 1 < z x := by unfold z; linarith only [eq,(abs_le.mp (near x)).1]
    filter_upwards [cz.continuousAt.eventually (lt_mem_nhds lt)] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le

/-- Extend a local chart test, preserving its germ at each point of S. -/
theorem local_extension (hu : IsOpen U) (hs : IsClosed S) (sub : S ⊆ U) (hf : a.TwiceOn U f) :
    ∃ g : X → ℝ, a.Twice g ∧ ∀ x ∈ S, g =ᶠ[𝓝 x] f := by
  obtain ⟨χ,_,supp,one⟩ := a.local_cutoff hu hs sub
  refine ⟨χ.val * f,?_,fun x hx => ?_⟩
  · intro i
    refine (a.e i).open_source.contDiffOn_iff.mpr fun y hy => ?_
    have t := ((a.e i).continuousAt hy).tendsto
    by_cases h : a.e i y ∈ U
    · have d := (hf i).contDiffAt
        (inter_mem ((a.e i).open_source.mem_nhds hy) (t (hu.mem_nhds h)))
      exact (((χ.property i).contDiffAt ((a.e i).open_source.mem_nhds hy)).of_le
        (by norm_num)).mul d
    · have zero := notMem_tsupport_iff_eventuallyEq.mp (mt (@supp _) h)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [zero.comp_tendsto t] with z hz
      exact (congrArg (· * f (a.e i z)) hz).trans (zero_mul _)
  · filter_upwards [one x hx] with y hy
    exact (congrArg (· * f y) hy).trans (one_mul _)

end Kahler.ComplexCover
