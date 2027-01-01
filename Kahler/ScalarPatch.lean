module

public import Kahler.HolomorphicField
import Kahler.TranslationSmooth

/-! # Patching local L² limits of real functions

On a compact base a common smaller radius still gives a cover.
The identity comparing a real scalar and its complexification survives
the local L² limit on every pair of overlapping charts. This obtains
reality and compatibility at once, even though compactness was proved
for complex-valued functions.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Metric Set MeasureTheory Filter ComplexCoordinates
open PotentialChart (complexify)
open scoped Topology ContDiff

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {i : κ} {z : ι → ℂ} {r : ℝ}
local notation "W" => (ι → ℂ)

namespace UnitAtlas
variable (w : a.UnitAtlas)
include w

theorem inner_cover [CompactSpace M] :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x, ∃ i, ∃ z ∈ ball (0 : W) r, a.e i z = x := by
  let I := Ioo (0 : ℝ) 1
  have : Nonempty I := ⟨⟨1/2, by constructor <;> norm_num⟩⟩
  let U (r : I) := ⋃ i, a.e i '' ball (0 : W) r.val
  have op (r) : IsOpen (U r) := isOpen_iUnion fun i =>
    (a.e i).isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans ((closedBall_subset_closedBall r.property.2.le).trans
        (w.inside i)))
  have cover : univ ⊆ ⋃ r, U r := by
    intro x _
    obtain ⟨i,z,hz,eq⟩ := w.cover x
    obtain ⟨r,h,h'⟩ := exists_between (mem_ball.mp hz)
    exact mem_iUnion.mpr ⟨⟨r,dist_nonneg.trans_lt h,h'⟩,
      mem_iUnion.mpr ⟨i,z,mem_ball.mpr h,eq⟩⟩
  have mono : Monotone U := by
    intro r s h
    exact iUnion_mono fun _ => image_mono (ball_subset_ball h)
  obtain ⟨r,h⟩ := isCompact_univ.elim_directed_cover U op cover mono.directed_le
  exact ⟨r,r.property.1,r.property.2,fun x => mem_iUnion.mp (h (mem_univ x))⟩

omit w in
theorem inner_chart (cover : ∀ x, ∃ j, ∃ y ∈ ball (0 : W) r, a.e j y = x)
    (src : ∀ j, ball (0 : W) r ⊆ (a.e j).source) (i : κ) (z : W) :
    ∃ j, a.e i z ∈ (a.e j).target ∧ a.tr i j z ∈ ball 0 r := by
  obtain ⟨j,y,hy,eq⟩ := cover (a.e i z)
  have s := src j hy
  refine ⟨j, eq ▸ (a.e j).map_source s, ?_⟩
  rwa [show a.tr i j z = y from (congrArg (a.e j).symm eq.symm).trans ((a.e j).left_inv s)]

omit w in
theorem scalar_patch [DecidableEq ι] {ν : Measure W} [ν.IsAddHaarMeasure]
    (cover : ∀ x, ∃ j, ∃ y ∈ ball (0 : W) r, a.e j y = x)
    (src : ∀ j, ball (0 : W) r ⊆ (a.e j).source)
    {v : ℕ → M → ℝ} (cv : ∀ n, Continuous (v n))
    {F : κ → W → ℂ} (reg : ∀ i z, z ∈ ball 0 r → ContDiffAt ℝ ∞ (F i) z)
    (lim : ∀ i, ∀ K ⊆ ball 0 r, IsCompact K → Tendsto (fun n => ∫ z in K,
      ‖complexify (v n ∘ a.e i) z - F i z‖^2 ∂ν) atTop (𝓝 0)) :
    ∃ u : M → ℝ, a.SmoothScalar u ∧ ∀ i, EqOn (complexify (u ∘ a.e i)) (F i) (ball 0 r) := by
  choose J q hq eq using fun x => cover x
  let u (x : M) := (F (J x) (q x)).re
  have cf (i) : ContinuousOn (F i) (ball 0 r) :=
    fun _ hx => (reg i _ hx).continuousAt.continuousWithinAt
  have ca (i n) : ContinuousOn (complexify (v n ∘ a.e i)) (ball 0 r) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((cv n).comp_continuousOn ((a.e i).continuousOn.mono (src i)))
  have agree (i) : EqOn (complexify (u ∘ a.e i)) (F i) (ball 0 r) := by
    intro z hz
    let x := a.e i z
    let j := J x
    have e : a.e j (q x) = x := eq x
    have hi : a.e j (q x) ∈ (a.e i).target := e.symm ▸ (a.e i).map_source (src i hz)
    have hj := src j (hq x)
    have h : a.tr j i (q x) = z := (congrArg (a.e i).symm e).trans
      ((a.e i).left_inv (src i hz))
    let c : LocalBiholomorphism (a.tr j i) (q x) :=
      localBiholomorphism (a.transition j i _ hj hi) (a.tr_unit hj hi)
    have law := c.transfer_limit_at (fun _ (t : ℂ) => (t.re : ℂ))
      (fun _ _ => Complex.continuous_ofReal.continuousAt.comp
        (Complex.continuous_re.continuousAt.comp continuousAt_snd))
      (isOpen_ball.mem_nhds (hq x)) (isOpen_ball.mem_nhds (h.symm ▸ hz))
      (cf j) (cf i) (ca j) (ca i) (by
        filter_upwards [a.tr_local hj hi] with y hy
        intro n
        simp only [Function.comp_apply] at hy
        simp [complexify,hy]) (lim j) (lim i)
    rw [h] at law
    exact law
  refine ⟨u,?_,agree⟩
  intro i z hi
  obtain ⟨j,hj,inside⟩ := inner_chart cover src i z
  have tr := tr_smooth hi hj
  have localReg := (Complex.reCLM.contDiff.contDiffAt.comp _ (reg j _ inside)).comp z tr
  apply ContDiffAt.contDiffWithinAt
  refine localReg.congr_of_eventuallyEq ?_
  filter_upwards [tr.continuousAt (isOpen_ball.mem_nhds inside),a.tr_local hi hj] with y hy e
  have value := congrArg Complex.re (agree j hy)
  simp only [complexify,Function.comp_apply,Complex.ofReal_re] at value
  simp only [Function.comp_apply] at e
  rw [e] at value
  exact value

end UnitAtlas
end Kahler.ComplexCover
