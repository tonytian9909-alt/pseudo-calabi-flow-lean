module

public import Kahler.OrbitSmooth
public import Kahler.OrbitAverage
public import Kahler.TranslationPatch
public import Kahler.DensePatches
public import Kahler.SmoothPotential

/-! # Density of smooth functions from continuity of translated orbits

The same proof applies to every Banach space of continuous scalars with
continuous localized translation orbits. It does not require regularity
of a differential equation, nor bounds for derivatives of the mollifier
uniformly as its radius shrinks.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Set Filter Metric Mollify
open scoped ContDiff Topology

variable {I κ X E : Type*} [Fintype I] [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (a : ComplexCover I κ X) (ev : X → E →L[ℝ] ℝ)
local notation "W" => (I → ℂ)

/-- All radii are chosen after the desired error. The new open patch is
chosen before both the previous compact set and the tolerance. -/
theorem dense_of_orbits (ct : ∀ u, Continuous (fun x => ev x u))
    (sep : ∀ u v, (∀ x, ev x u = ev x v) → u = v)
    (orbit : ∀ i y (t : ChartTranslation (a.e i) y) (u : E), ∃ g : W → E, Continuous g ∧
      ∀ p x, ev x (g p) = ev (t.σ p x) u) :
    Dense {u : E | a.SmoothScalar (fun x => ev x u)} := by
  let R := fun (u : E) => a.SmoothAt (fun x => ev x u)
  suffices h : Dense {u : E | ∀ x, R u x} from h.mono (by
    intro u hu i z hz
    exact (hu (a.e i z) i z hz rfl).contDiffWithinAt)
  apply dense_of_patches
  intro x
  let i := a.index x
  let t := chartTranslation (a.e i) (a.point x) (a.point_mem x)
  obtain ⟨V,op,mem,src,r,hr,eq⟩ := t.patch
  refine ⟨a.e i '' V, (a.e i).isOpen_image_of_subset_source op src,
    ⟨a.point x,mem,a.point_eq x⟩,?_⟩
  intro K hk U ho sub u reg ε he
  obtain ⟨O,oo,ko,s,hs,stay⟩ := t.preserve hk ho sub
  obtain ⟨g,cg,eg⟩ := orbit i _ t u
  have g0 : g 0 = u := sep _ _ fun z => (eg _ z).trans (congrArg (fun y => ev y u) (t.zero z))
  let μ : Measure W := .addHaar
  obtain ⟨d,hd,close⟩ := orbit_close μ cg he
  let δ := min d (min s r)
  have pos : 0 < δ := lt_min hd (lt_min hs hr)
  let b : ContDiffBump (0 : W) := ⟨δ/2,δ,half_pos pos,half_lt_self pos⟩
  have ds : b.rOut ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have dr : b.rOut ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have near := close b (min_le_left d (min s r))
  rw [g0] at near
  refine ⟨smooth μ b g 0,near,O,oo,ko,?_⟩
  rintro y (hy | ⟨z,hz,rfl⟩)
  · let σ := fun p : W => ⇑(t.σ (-p))
    have cσ : Continuous (Function.uncurry σ) :=
      t.continuous.comp (continuous_fst.neg.prodMk continuous_snd)
    have sσ : a.SmoothAction σ := (smoothAction_translation t).reparam
      (ρ := fun p : W => -p) contDiff_id.neg
    have incl : Function.support (b.normed μ) ⊆ closedBall 0 s :=
      b.support_normed_eq.subset.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall ds))
    change a.SmoothAt (fun z => ev z (smooth μ b g 0)) y
    simp_rw [ev_orbit_average μ b cg, eg]
    exact smoothAt_average (f := fun z => ev z u) (σ := σ) cσ sσ
      (isCompact_closedBall 0 s) ho reg (stay y hy) μ b.contDiff_normed incl
  · apply smoothAt_of_chart (i := i) (src hz)
    apply contDiffAt_orbit_average μ b cg ev (ct u) (e := a.e i)
    filter_upwards [op.mem_nhds hz] with w hw
    intro p hp
    obtain ⟨k,l⟩ := eq w hw p (closedBall_subset_closedBall dr hp)
    exact ⟨(eg _ _).trans (congrArg (fun z => ev z u) k),l⟩

end Kahler.ComplexCover

