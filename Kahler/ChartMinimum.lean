module

public import Kahler.PointExtension
public import Kahler.HolomorphicMinimum

/-! # The weighted point minimum in a complex chart

Tian–Zheng, Claim 3.2. Continuity up to the edge of this coordinate
ball suffices. Neither a Kähler metric nor a curvature bound is used.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Metric Set

variable {ι κ X : Type*} [Fintype ι] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {i : κ} {q : X} {z : ι → ℂ} {R b : ℝ}

/-- The minimum is attained for every dyadic scale and every b > 0.
Quantitative estimates on its mass will be obtained separately. -/
theorem minimum_existence (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (hn : 0 < Fintype.card ι) (src : closedBall z R ⊆ (a.e i).source)
    (hq : q ∈ a.e i '' ball z R) {Φ : (ι → ℂ) → ℝ}
    (cont : ContinuousOn Φ (closedBall z R)) (j : ℕ) (hb : 0 < b) :
    ∃ h, WeightedMinimum ((ν.restrict (ball z R)).map (a.e i))
      (Φ ∘ (a.e i).symm) q (a.holomorphicClass i (ball z R)) j b h := by
  have := Fintype.card_pos_iff.mp hn
  obtain ⟨p,hp,rfl⟩ := hq
  have sub := ball_subset_closedBall.trans src
  let w (y : ι → ℂ) := Real.exp (-(2 ^ j * (Φ y - Φ p)))
  have cw : ContinuousOn w (closedBall z R) :=
    (continuousOn_const.mul (cont.sub continuousOn_const)).neg.rexp
  have K := isCompact_closedBall z R
  obtain ⟨u,_,hu⟩ := K.exists_isMinOn ⟨p,ball_subset_closedBall hp⟩ cw
  have hi : IntegrableOn w (ball z R) ν :=
    (cw.integrableOn_compact K).mono_set ball_subset_closedBall
  obtain ⟨f,reg,val,pos,least⟩ := exists_holomorphic_minimum ν isOpen_ball hp hb
    (show 0 < w u from Real.exp_pos _) (fun _ hy => hu (ball_subset_closedBall hy)) hi
  let φ := Φ ∘ (a.e i).symm
  let W := scaledWeight φ (a.e i p) j b
  have eq (g : (ι → ℂ) → ℂ) (y) (hy : y ∈ ball z R) :
      W (g ∘ (a.e i).symm) (a.e i y) = ‖g y‖ ^ b * w y := by
    unfold W φ w
    rw [scaledWeight_apply]
    simp only [Function.comp_apply,(a.e i).left_inv (sub hy),(a.e i).left_inv (sub hp)]
  obtain ⟨_,mass⟩ := integral_chart_transfer (a := a) (i := i) (ν := ν) measurableSet_ball
    sub (eq f)
  refine ⟨f ∘ (a.e i).symm,⟨f,reg,rfl⟩,?_,pos.trans_eq mass.symm,?_⟩
  · rw [Function.comp_apply,(a.e i).left_inv (sub hp),val]
  rintro _ ⟨g,dg,rfl⟩ vg ig
  rw [Function.comp_apply,(a.e i).left_inv (sub hp)] at vg
  obtain ⟨int,eqg⟩ := integral_chart_transfer (a := a) (i := i) (ν := ν) measurableSet_ball
    sub (eq g)
  exact mass.trans_le ((least g dg vg (int.mp ig)).trans_eq eqg.symm)

end Kahler.ComplexCover
