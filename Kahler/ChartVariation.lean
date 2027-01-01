module

public import Kahler.MeanScale
public import Kahler.ChartMinimum
public import Kahler.ChartApproximation
import Kahler.HolomorphicNull
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Variations around a weighted holomorphic minimum

Attainment of the infimum is separate from solving ∂̄. The latter
provides one holomorphic approximation to each real test. The
second variation and the constant three are proved here.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Set Metric Filter
open scoped Topology

variable {ι κ X : Type*} [Fintype ι] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {i : κ} {q : X} {z : ι → ℂ} {R : ℝ} {h : X → ℂ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem holomorphic_perturb {Ω : Set (ι → ℂ)} (hh : h ∈ a.holomorphicClass i Ω)
    (q : X) : ∀ f ∈ a.holomorphicClass i Ω, ∀ u : ℂ,
      (fun x => h x + u * (f x - f q * h x)) ∈ a.holomorphicClass i Ω := by
  obtain ⟨H,dh,rfl⟩ := hh
  rintro f ⟨F,df,rfl⟩ u
  exact ⟨fun y => H y + u * (F y - F ((a.e i).symm q) * H y),
    fun y hy => (dh y hy).add (contDiffAt_const.mul
      ((df y hy).sub (contDiffAt_const.mul (dh y hy)))),rfl⟩

theorem chart_ae_ne (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (src : ball z R ⊆ (a.e i).source) (hq : q ∈ a.e i '' ball z R)
    (hh : h ∈ a.holomorphicClass i (ball z R)) (val : h q = 1) :
    ∀ᵐ x ∂(ν.restrict (ball z R)).map (a.e i), h x ≠ 0 := by
  obtain ⟨g,reg,rfl⟩ := hh
  obtain ⟨w,hw,rfl⟩ := hq
  rw [Function.comp_apply,(a.e i).left_inv (src hw)] at val
  have nz := holomorphic_ae_ne ν reg hw (val.trans_ne one_ne_zero)
  let T := {y ∈ ball z R | g y ≠ 0}
  have op : IsOpen T := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro y hy
    exact Filter.inter_mem (isOpen_ball.mem_nhds hy.1)
      ((reg y hy.1).continuousAt.eventually_ne hy.2)
  have mt := ((a.e i).isOpen_image_of_subset_source op
    (fun _ hy => src hy.1)).measurableSet
  have mh : AEMeasurable (a.e i) (ν.restrict (ball z R)) :=
    ((a.e i).continuousOn.mono src).aemeasurable measurableSet_ball
  have good : ∀ᵐ x ∂(ν.restrict (ball z R)).map (a.e i), x ∈ a.e i '' T := by
    apply (ae_map_iff (p := fun x => x ∈ a.e i '' T) mh mt).mpr
    filter_upwards [ae_restrict_mem measurableSet_ball,nz] with y hy hp
    exact mem_image_of_mem _ (show y ∈ T from ⟨hy,hp⟩)
  filter_upwards [good] with x hx
  obtain ⟨y,hy,rfl⟩ := hx
  rw [Function.comp_apply,(a.e i).left_inv (src hy.1)]
  exact hy.2

variable [DecidableEq ι]

/-- The real-slope estimate of Lemma 3.6, with the same extremal
in the mass comparison and the probability measure. -/
theorem minimum_poincare [CompactSpace X] (solve : DbarL2 ν) : a.MinimumPoincare ν := by
  intro hn k smooth i z R hr sub q hq c l hc hl b hb hi
  have cont : ContinuousOn (fun y => c*l^2 * k.v i y) (closedBall z R) :=
    continuousOn_const.mul ((k.smooth i).continuousOn.mono sub)
  obtain ⟨h,min⟩ := minimum_existence ν hn sub hq cont 0 hb
  have src := ball_subset_closedBall.trans sub
  have nz := chart_ae_ne ν src hq min.mem min.value
  have approx := chart_approximation solve hn smooth hr src hq hc hl (hi.trans (by norm_num))
    min.mem min.value nz min.pos
  exact ⟨h,min,min.poincare hb hi nz (holomorphic_perturb min.mem q) approx⟩

end Kahler.ComplexCover
