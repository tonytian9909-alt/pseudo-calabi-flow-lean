module

public import Kahler.AutClassCharts
import Kahler.GramLinear
import Mathlib.Tactic.Abel

/-! # Gluing the change of Kähler potential

On a chart containing both x and σ x there is a preferred local primitive
of σ*ω − ω. Its jump across an overlap is the change in the pluriharmonic
transition function. To glue, one only has to split those jumps on the
overlaps of the original and pulled back chart domains.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Filter ComplexCoordinates ComplexHessian Matrix
open PotentialChart (complexify smooth_complexify)
open scoped Topology ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι]

section
variable [TopologicalSpace M] {a : ComplexCover ι κ M} (b : a.Potential)

/-- Only used at points in the target of chart i. -/
def chartValue (i : κ) (x : M) := b.v i ((a.e i).symm x)

/-- The overlap condition involves scalar functions alone. It imposes no
global regularity, positivity, metric pullback or normalization data. -/
structure PluriharmonicCorrection (σ : M → M) (H : κ → M → ℝ) : Prop where
  smooth : ∀ i y, y ∈ (a.e i).source → σ (a.e i y) ∈ (a.e i).target →
    ContDiffAt ℝ ∞ (H i ∘ a.e i) y
  zero : ∀ i y, y ∈ (a.e i).source → σ (a.e i y) ∈ (a.e i).target →
    a.hessian (H i) i y = 0
  jump : ∀ x i j, x ∈ (a.e i).target → x ∈ (a.e j).target →
    σ x ∈ (a.e i).target → σ x ∈ (a.e j).target →
    H i x - H j x = (b.chartValue i x - b.chartValue j x) -
      (b.chartValue i (σ x) - b.chartValue j (σ x))

variable {b} {σ : M → M} {H : κ → M → ℝ}

theorem PluriharmonicCorrection.glue (h : b.PluriharmonicCorrection σ H)
    (hb : b.Smooth) (d : a.MapsHolomorphically σ)
    (cover : ∀ x, ∃ i, x ∈ (a.e i).target ∧ σ x ∈ (a.e i).target) :
    ∃ φ, a.SmoothScalar φ ∧ ∀ i y, y ∈ (a.e i).source → σ (a.e i y) ∈ (a.e i).target →
      let F := a.inCharts σ i i
      b.metric i y + a.hessian φ i y = jac F y * b.metric i (F y) * (jac F y)ᴴ := by
  choose pick p q using cover
  let φ (x : M) := b.chartValue (pick x) (σ x) - b.chartValue (pick x) x + H (pick x) x
  have eq (i : κ) (y : ι → ℂ) (hi : y ∈ (a.e i).source)
      (hj : σ (a.e i y) ∈ (a.e i).target) :
      φ (a.e i y) = b.v i (a.inCharts σ i i y) - b.v i y + H i (a.e i y) := by
    let x := a.e i y
    have e := h.jump x (pick x) i (p x) ((a.e i).map_source hi) (q x) hj
    have l : b.chartValue i x = b.v i y := congrArg (b.v i) ((a.e i).left_inv hi)
    have r : b.chartValue i (σ x) = b.v i (a.inCharts σ i i y) := rfl
    change b.chartValue (pick x) (σ x) - b.chartValue (pick x) x + H (pick x) x =
      b.v i (a.inCharts σ i i y) - b.v i y + H i x
    rw [← l, ← r, sub_eq_iff_eq_add.mp e]
    abel
  have germ (i : κ) (y : ι → ℂ) (hi : y ∈ (a.e i).source)
      (hj : σ (a.e i y) ∈ (a.e i).target) :
      φ ∘ a.e i =ᶠ[𝓝 y] (b.v i ∘ a.inCharts σ i i - b.v i) + H i ∘ a.e i := by
    have c := d.continuous.continuousAt.comp ((a.e i).continuousAt hi)
    filter_upwards [(a.e i).open_source.mem_nhds hi,
      c.eventually ((a.e i).open_target.mem_nhds hj)] with z hz ht
    exact eq i z hz ht
  have smooth : a.SmoothScalar φ := by
    intro i y hi
    let j := pick (a.e i y)
    have hj : a.e i y ∈ (a.e j).target := p _
    have hk := q (a.e i y)
    have z := a.tr_mem hj
    have t : σ (a.e j (a.tr i j y)) ∈ (a.e j).target := by
      change σ ((a.e j ∘ a.tr i j) y) ∈ _
      rw [(a.tr_local hi hj).eq_of_nhds]
      exact hk
    have v := (hb j).contDiffAt ((a.e j).open_source.mem_nhds z)
    have w : ContDiffAt ℝ ∞ (b.v j) (a.inCharts σ j j (a.tr i j y)) :=
      (hb j).contDiffAt ((a.e j).open_source.mem_nhds ((a.e j).map_target t))
    have reg := ((w.comp _ ((d.smooth z t).restrict_scalars ℝ)).sub v).add (h.smooth j _ z t)
    have loc : ContDiffAt ℝ ∞ (φ ∘ a.e j) (a.tr i j y) :=
      reg.congr_of_eventuallyEq (germ j _ z t)
    refine ((loc.comp y (tr_smooth hi hj)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [a.tr_local hi hj] with w hw
    exact congrArg φ hw.symm
  refine ⟨φ,smooth,?_⟩
  intro i y hi hj
  let F := a.inCharts σ i i
  have src : F y ∈ (a.e i).source := (a.e i).map_target hj
  have sf : ContDiffAt ℝ 2 (complexify (φ ∘ a.e i)) y :=
    ((smooth_complexify (smooth i)).contDiffAt ((a.e i).open_source.mem_nhds hi)).of_le (by simp)
  have sv := (b.smooth_at hi).of_le (show (2 : WithTop ℕ∞) ≤ 4 by decide)
  have e : (b.localPotential i + complexify (φ ∘ a.e i)) - b.localPotential i ∘ F
      =ᶠ[𝓝 y] complexify (H i ∘ a.e i) := by
    filter_upwards [germ i y hi hj] with w hw
    change φ (a.e i w) = b.v i (F w) - b.v i w + H i (a.e i w) at hw
    change (b.v i w : ℂ) + (φ (a.e i w) : ℂ) - (b.v i (F w) : ℂ) = (H i (a.e i w) : ℂ)
    rw [hw, Complex.ofReal_add, Complex.ofReal_sub]
    abel
  have zero := (gram_congr X Y e).trans (h.zero i y hi hj)
  have pull := (hol ((d.smooth hi hj).of_le (by simp))).hessian_of_pluriharmonic
    ((b.smooth_at src).of_le (by decide)) (sv.add sf) zero
  exact (gram_add X Y sv sf).symm.trans pull

end

variable [MetricSpace M] [CompactSpace M] {a : ComplexCover ι κ M} {b : a.Potential}

/-- For all sufficiently small displacements it suffices to split the
change of the overlap functions by local pluriharmonic terms. -/
theorem aut₀_preserves_of_corrections (hb : b.Smooth) {ε : ℝ} (he : 0 < ε)
    (small : ∀ g : a.Aut₀, (∀ x : M, dist (g • x) x < ε) →
      ∃ H, b.PluriharmonicCorrection (fun x => g • x) H) :
    ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x) := by
  apply aut₀_preserves_of_diagonal he
  intro g close cover
  obtain ⟨H,h⟩ := small g close
  have hol := (a.aut₀_complex g).mapsHolomorphically (e := MulAction.toPerm g) (a.aut₀_complex g⁻¹)
  exact h.glue hb hol cover

end Kahler.ComplexCover.Potential
