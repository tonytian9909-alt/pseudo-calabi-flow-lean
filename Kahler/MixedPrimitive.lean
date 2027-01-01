module

public import Kahler.MixedSymmetry
public import Kahler.MixedLocalScale
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Ring

/-! # Testing the variation by a local primitive

The variation has support inside the support of the direction. Swapping
the two directions turns a cutoff primitive into a homothety on that
support. Exactly n-k copies of the background can vary.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Filter Set ComplexHessian ComplexCoordinates
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {b v w : a.Potential} {g h : C(M,ℝ)}
  (u : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "n" => Fintype.card ι

theorem Represents.mixedPower_off (dir : b.Represents v g)
    (zero : ∀ x ∈ tsupport g, h x = 0) {k : ℕ} (hk : k ≤ n)
    {s : ℝ} (hs : s ∈ Icc 0 1) :
    (b.segment v s).mixedPower u ν k h = b.mixedPower u ν k h := by
  have eq (i) (y) (hy : y ∈ (a.e i).source) (ne : h (a.e i y) ≠ 0) :
      (b.segment v s).metric i y = (1:ℝ) • b.metric i y := by
    have off : a.e i y ∉ tsupport g := fun hx => ne (zero _ hx)
    have z := (notMem_tsupport_iff_eventuallyEq.mp off).comp_tendsto
      ((a.e i).continuousAt hy).tendsto
    have germ : v.localPotential i =ᶠ[𝓝 y] b.localPotential i := by
      filter_upwards [z, (a.e i).open_source.mem_nhds hy] with p hp mem
      exact congrArg Complex.ofReal (sub_eq_zero.mp ((dir i p mem).trans hp))
    have same : v.metric i y = b.metric i y := gram_congr X Y germ
    rw [segment_metric _ _ hs hy,same,sub_self,smul_zero,add_zero,one_smul]
  simpa only [one_pow,one_mul] using mixedPower_local_scale u ν (g := h) zero_lt_one eq hk

theorem Represents.mixedPower_primitive (dir : b.Represents v g) (cut : a.Partition)
    (test : b.Represents w h) {r : ℝ} (hr : 0 < r)
    (scale : ∀ i y, y ∈ (a.e i).source → g (a.e i y) ≠ 0 → w.metric i y = (1+r) • b.metric i y)
    {k : ℕ} (hk : k ≤ n) :
    HasDerivWithinAt (fun s => (b.segment v s).mixedPower u ν k h)
      (((n:ℝ)-k)*r*b.mixedPower u ν k g) (Ici 0) 0 := by
  obtain ⟨D,a₁,a₂⟩ := dir.mixedPower_symmetry test cut ν u k
  have e := ((((hasDerivAt_id' (0:ℝ)).mul_const r).const_add 1).fun_pow (n-k)).mul_const
    (b.mixedPower u ν k g)
  have d := e.hasDerivWithinAt (s := Ici 0)
  have eq : (fun s => (b.segment w s).mixedPower u ν k g) =ᶠ[𝓝[≥] 0]
      fun s => (1+s*r)^(n-k) * b.mixedPower u ν k g := by
    filter_upwards [Icc_mem_nhdsGE zero_lt_one] with s hs
    exact mixedPower_segment_scale u ν hr scale hk hs
  have same := (uniqueDiffWithinAt_Ici 0).eq_deriv _ a₂
    (d.congr_of_eventuallyEq_of_mem eq self_mem_Ici)
  rw [same] at a₁
  simpa only [zero_mul,add_zero,one_pow,one_mul,mul_one,Nat.cast_sub hk] using a₁

end Kahler.ComplexCover.Potential
