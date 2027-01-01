module

public import Kahler.CoverEnergy
public import Kahler.CoordinateDensity
public import Kahler.HolderSpaces.LittleLogDensity
public import Kahler.RechartDescent
public import Kahler.SliceLength
import Mathlib.Tactic.NormNum

/-! # Approximation of positive metrics in a fixed class by smooth metrics

Remember both the represented metric and a strong lift of its global potential.
The topology records only that lift. Thus all representatives are retained even
when they differ outside the chart domains. Any exponent strictly between zero
and one works for the given four derivatives. We fix one half throughout.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set Filter Little ComplexHessian
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Operator

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace X]
  {a : ComplexCover ι κ X} (b : a.Potential) (w : a.Partition)

/-- A slice together with an unnormalized lift in the strong space. -/
structure Approximation where
  coord : w.Strong (1/2)
  slice : b.SameClass
  rep : b.Represents slice.val (fun x => Little.ev x (w.inclusion (1/2) coord))

namespace Approximation

instance : TopologicalSpace (b.Approximation w) :=
  TopologicalSpace.induced coord inferInstance

theorem continuous_coord : Continuous (coord (b := b) (w := w)) :=
  continuous_induced_dom

variable [CompactSpace X]
local notation "W" => (ι → ℂ)

theorem surjective (hd : b.BackgroundDistance) :
    Function.Surjective (slice (b := b) (w := w)) := by
  rintro ⟨u,φ,rep⟩
  let v := w.ofContDiff hd (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (fun i => (rep.smooth i).of_le (by norm_num))
  exact ⟨⟨v,rep.member,rep⟩,rfl⟩

private abbrev lower (X : Type*) [MetricSpace X] [CompactSpace X] :=
  Realization.canonical X (by norm_num : (0:ℝ) < 1/2) (by norm_num)

private abbrev coordinates :=
  Coordinates.canonical w (by norm_num : (0:ℝ) < 1/2) (by norm_num)

private theorem positive (p : b.Approximation w) :
    p.coord ∈ b.positiveDomain (w.inclusion (1/2)) (lower X) :=
  (b.admissible_iff.mp ⟨_,p.rep⟩).2

/-- Take the intersection with the open set of positive metrics before
lifting each approximating scalar to the corresponding slice. -/
theorem dense (hd : b.BackgroundDistance) (hb : b.Smooth) :
    Dense {p : b.Approximation w | p.slice.val.Smooth} := by
  intro p
  apply (closure_induced (f := coord) (a := p)).mpr
  have dense := (coordinates w).strong_smooth_dense hd.chartBiLip
  refine closure_mono ?_ (((coordinates w).open_positiveDomain b).inter_closure
    ⟨positive b w p,dense p.coord⟩)
  intro u hu
  let φ := fun x => Little.ev x (w.inclusion (1/2) u)
  have s : a.SmoothScalar φ := hu.2
  obtain ⟨v,rep⟩ := (b.admissible_iff (f := φ)).mpr ⟨fun i => (s i).of_le (by simp),hu.1⟩
  exact ⟨⟨u,rep.member,rep⟩,hb.of_represents rep s,rfl⟩

/-- The logarithmic density is computed against the original background. -/
theorem continuous_ratio (hd : b.BackgroundDistance) :
    Continuous (fun z : b.Approximation w × X => b.ratio z.1.slice.val z.2) := by
  obtain ⟨T,s,eq⟩ := (coordinates w).densityFamily b hd.chartBiLip
  have h := s.continuousOn.comp_continuous (continuous_coord b w) (positive b w)
  refine (((lower X).continuous_ev.comp continuous_snd).clm_apply (h.comp continuous_fst)).congr ?_
  intro z
  exact (eq _ (positive b w z.1) z.2).trans (congrFun z.1.rep.relativeDensity_eq_ratio z.2)

theorem continuousAt_metric (i : κ) (p : b.Approximation w) (y : ι → ℂ)
    (hy : y ∈ (a.e i).source) :
    ContinuousAt (fun z : b.Approximation w × W => z.1.slice.val.metric i z.2) (p,y) := by
  have base : ContinuousAt (b.metric i) y :=
    (contDiff_gram ComplexCoordinates.X ComplexCoordinates.Y
      (b.smooth_at hy) (m := 2) (by norm_num)).continuousAt
  have coord := ((continuous_coord b w).comp continuous_fst).prodMk
    (continuous_snd (X := b.Approximation w) (Y := W))
  have second := ((coordinates w).chartHessian p.coord hy).value.comp_of_eq
    (coord.continuousAt (x := (p,y))) rfl
  refine ((base.comp_of_eq (continuousAt_snd (p := (p,y))) rfl).add second).congr ?_
  filter_upwards [continuousAt_snd.eventually ((a.e i).open_source.eventually_mem hy)] with z hz
  change b.metric i z.2 +
    a.hessian (fun x => Little.ev x (w.inclusion (1/2) z.1.coord)) i z.2 =
      z.1.slice.val.metric i z.2
  rw [hessian, z.1.rep.gram hz, add_sub_cancel]

theorem continuous_length {f : X → ℝ}
    (hf : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) :
    Continuous (fun z : b.Approximation w × X => z.1.slice.val.length f z.2) :=
  continuous_family_length (fun p : b.Approximation w => p.slice.val)
    (continuousAt_metric b w) hf

end Approximation
end Kahler.ComplexCover.Potential
