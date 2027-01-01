module

public import PCF.ShortTime.GeometricUniqueness
public import Kahler.ClosedAubinVariation
import Kahler.SmoothOrbit

/-! # Smooth Aubin–Mabuchi energy along a path of potentials

A smooth scalar family lifts to the strong chart on its original time
domain. Its energy derivative pairs the moving integral with the strong
velocity, so it is smooth even at a one-sided endpoint. The path need
not solve a flow equation.
-/

@[expose] public section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory Set
open scoped ContDiff

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} {c : CoverChart H a ι}
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  {u : ℝ → a.Potential} {U : ℝ → X → ℝ}

/-- The moving integral varies smoothly in the dual of the uniform space. -/
theorem smooth_integralAt (c : CoverChart H a ι) :
    ContDiffOn ℝ ∞ (c.integralAt ν) c.domain :=
  (WeightedAverage.functional_smooth (c.family.b.probability ν)).comp_contDiffOn
    (c.scalar.contDiff.comp_contDiffOn c.smooth_canonicalLog)

theorem smooth_energy_path_on {I : Set ℝ} (cv : Convex ℝ I) (unique : UniqueDiffOn ℝ I)
    (rep : ∀ t ∈ I, c.family.b.Represents (u t) (U t))
    (reg : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => U z.1 (a.e i z.2))
      (I ×ˢ (a.e i).source)) :
    ContDiffOn ℝ ∞ (fun t => c.family.b.aubinMabuchi ν (u t) (U t)) I := by
  obtain ⟨v,_,val⟩ := c.coordinates.lift_joint_on c.distance.chartBiLip cv
    (f := U) (fun i => (reg i).of_le (by simp))
  have smooth : ContDiffOn ℝ ∞ v I :=
    c.coordinates.smooth_joint c.distance.chartBiLip cv unique v fun i =>
      (reg i).congr fun z hz => val _ hz.1 _
  have represented (t : ℝ) (ht : t ∈ I) : c.family.b.Represents (u t) (c.scalar (ι (v t))) := by
    rw [show ⇑(c.scalar (ι (v t))) = U t from funext (val t ht)]
    exact rep t ht
  have adm : MapsTo v I c.domain := fun t ht => domain_of_represents (c := c) (represented t ht)
  let speed := fun t => c.scalar (ι (derivWithin v I t))
  have ds : ContDiffOn ℝ ∞ speed I :=
    c.scalar.contDiff.comp_contDiffOn
      (ι.contDiff.comp_contDiffOn ((contDiffOn_infty_iff_derivWithin unique).mp smooth).2)
  have deriv (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (fun r => c.family.b.aubinMabuchi ν (u r) (U r))
        (c.integralAt ν (v t) (speed t)) I t := by
    rw [c.integral_represents ν (adm ht) (represented t ht)]
    refine c.family.b.aubinMabuchi_derivWithin_of_joint ν cv unique rep
      (fun i => (reg i).of_le (by simp)) ht ?_
    intro x
    have d := (smooth.differentiableOn (by simp) t ht).hasDerivWithinAt
    exact ((c.ev x).hasFDerivAt.comp_hasDerivWithinAt t
      (ι.hasFDerivAt.comp_hasDerivWithinAt t d)).congr_of_mem
        (fun r hr => (val r hr x).symm) ht
  refine (contDiffOn_infty_iff_derivWithin unique).mpr
    ⟨fun t ht => (deriv t ht).differentiableWithinAt,?_⟩
  exact (((c.smooth_integralAt ν).comp smooth adm).clm_apply ds).congr
    fun t ht => (deriv t ht).derivWithin (unique t ht)

/-- In particular the energy gives a smooth additive normalization on the closed ray. -/
theorem smooth_energy_path (rep : ∀ t ∈ Ici (0:ℝ), c.family.b.Represents (u t) (U t))
    (reg : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => U z.1 (a.e i z.2))
      (Ici 0 ×ˢ (a.e i).source)) :
    ContDiffOn ℝ ∞ (fun t => c.family.b.aubinMabuchi ν (u t) (U t)) (Ici 0) :=
  smooth_energy_path_on (c := c) ν (convex_Ici _) (uniqueDiffOn_Ici _) rep reg

end PCF.Flow.CoverChart
