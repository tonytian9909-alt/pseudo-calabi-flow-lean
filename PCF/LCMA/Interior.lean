module

public import PCF.LCMA.HeatVolume
public import PCF.LCMA.MetricBalls
public import PCF.LCMA.LocalTests
public import PCF.LCMA.UnitVolume
public import Kahler.SmallSupport
public import Kahler.LevelMaximum
import Mathlib.Tactic.Positivity

/-! # Uniform interior tests from small supports and the auxiliary balls

The scale in the small-support estimate is chosen after the level set.
Its constants and the power in the relative volume estimate must already
be fixed when we choose the radius for the sublevel test.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler ComplexCover MeasureTheory

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {d : Family H X} {p : H → b.SameClass}
  {F : ℝ} {δ : H → ℝ → X → X → ℝ}

/-- The localization in (4.11), with a normalized barrier for each center. -/
def InteriorBarriers (d : Family H X) (p : H → b.SameClass)
    (F : ℝ) (δ : H → ℝ → X → X → ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ R T : ℝ, A < R ∧ 0 < T ∧
    ∀ h, (∀ x, |d.F h x| ≤ F) → ∀ r, 0 < r → r ≤ T → ∀ z q, δ h r z q < A →
      (p h).val.LocalBarrier (fun x => Real.exp (b.ratio (p h).val x))
        {y | δ h r z y < R} r q

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

/-- The ball volume is measured in the same fixed probability as the
square of the test, also when its center varies over the support. -/
def UniformSmallSupport (d : Family H X) (p : H → b.SameClass)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (F : ℝ) (δ : H → ℝ → X → X → ℝ) : Prop :=
  ∃ T c C : ℝ, 0 < T ∧ 0 < c ∧ 0 ≤ C ∧ ∀ h, (∀ x, |d.F h x| ≤ F) →
    (p h).val.SmallSupport ν (b.probability ν)
      (fun r z => (b.probability ν).real {x | δ h r z x < 1}) T c C

variable [CompactSpace X] [Nonempty X]

theorem AuxiliaryBalls.growth (balls : AuxiliaryBalls d p ν F δ) (w : a.Partition)
    (solve : ∀ h, ImplicitSolvableAt (p h)) (density : ∀ h, b.ratio (p h).val = d.F h) :
    BallGrowth d (b.probability ν) F δ := by
  intro R hR
  obtain ⟨L,_,hl,_,bound⟩ := balls.bounds w solve density R hR
  exact ⟨L,hl,fun h hf r hr hi z => (bound h hf r hr hi z).1⟩

theorem AuxiliaryBalls.interior (balls : AuxiliaryBalls d p ν F δ) (w : a.Partition)
    (solve : ∀ h, ImplicitSolvableAt (p h)) (density : ∀ h, b.ratio (p h).val = d.F h)
    (heat : UniformHeat d F δ) (small : UniformSmallSupport d p ν F δ)
    (barriers : InteriorBarriers d p F δ) :
    InteriorEstimates d p (b.probability ν) F δ := by
  have growth := balls.growth w solve density
  obtain ⟨N,T,hn,ht,ht₁,volume⟩ := heat.volume growth
  obtain ⟨U,c,C,hu,hc,hC,supp⟩ := small
  intro A ha
  obtain ⟨R,S,hr,hs,test⟩ := barriers A ha
  have hR := ha.trans hr.le
  obtain ⟨D,hd,vol⟩ := volume R hR
  obtain ⟨_,L,_,hl,logBound⟩ := balls.bounds w solve density R hR
  let M := C / (c * D)^(N⁻¹)
  have hm : 0 ≤ M := by unfold M; positivity
  have hn' := inv_pos.mpr hn
  refine ⟨R,min T (min U S),c*D,stampacchiaConstant (2 * (M * (5/4))) (N⁻¹),N⁻¹,L,
    hr,lt_min ht (lt_min hu hs),mul_pos hc hd,
    stampacchiaConstant_nonneg (by positivity) hn',hn',hl,?_⟩
  intro h hf r hp hi z
  obtain ⟨rt,ru,rs⟩ := show r ≤ T ∧ r ≤ U ∧ r ≤ S by simpa only [le_min_iff] using hi
  have one := rt.trans ht₁
  have opened := balls.opened h hf r hp one z R
  obtain ⟨_,_,dist,_⟩ := heat
  have center : δ h r z z < R := ((dist h hf).diag r hp one z).trans_lt (zero_lt_one.trans_le hR)
  have pos := ENNReal.toReal_pos
    (opened.measure_pos (b.probability ν) ⟨z,center⟩).ne' (measure_ne_top _ _)
  have fk := (supp h hf).faberKrahn hp ru hc hd hn pos (vol h hf r hp rt z)
    (fun t ht tr => (dist h hf).measurable ht (tr.trans one)
      (balls.continuous h hf t ht (tr.trans one)))
  obtain ⟨_,rep⟩ := (p h).property
  exact ⟨pos,opened.measurableSet,fk.maximum w rep opened pos hm hn' hp.le,
    test h hf r hp rs z,(logBound h hf r hp one z).2⟩

end PCF.LCMA
