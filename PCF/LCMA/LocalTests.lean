module

public import PCF.LCMA.SpatialDecay
public import Kahler.LogDensity
public import Kahler.RelativeMaximum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Inputs to the density estimate for positive supersolutions

The relative maximum estimate is only used at source size 5/4.
The logarithmic test does not require a half-mass assumption. All
parameters, including the upper threshold for r, precede the slice.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler ComplexCover MeasureTheory

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [MeasurableSpace X] {a : ComplexCover ι κ X} {b : a.Potential}

structure LocalTests (g : a.Potential) (μ : Measure X) (ρ : X → ℝ)
    (D B I : Set X) (r ε M θ C : ℝ) : Prop where
  pos : 0 < μ.real B
  measurable : MeasurableSet B
  maximum : g.RelativeMaximum μ ρ B r ε M θ
  barrier : ∀ q ∈ I, g.LocalBarrier ρ B r q
  log : ∀ v, a.Twice v → (∀ x ∈ D, 0 < v x) →
    (∀ x ∈ D, r * (ρ x * g.laplacian v x) ≤ v x) →
    ∃ m : ℝ, IntegrableOn (fun x => |Real.log (v x) - m|) B μ ∧
      ∫ x in B, |Real.log (v x) - m| ∂μ ≤ C * μ.real B

def InteriorEstimates (d : Family H X) (p : H → b.SameClass) (μ : Measure X)
    (B : ℝ) (δ : H → ℝ → X → X → ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ R T ε M θ C : ℝ, A < R ∧ 0 < T ∧ 0 < ε ∧ 0 ≤ M ∧ 0 < θ ∧ 0 ≤ C ∧
    ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ r, 0 < r → r ≤ T → ∀ z,
      LocalTests (p h).val μ (fun x => Real.exp (b.ratio (p h).val x))
        {y | δ h r z y < 8*R} {y | δ h r z y < R} {y | δ h r z y < A} r ε M θ C

variable {μ : Measure X} [IsFiniteMeasure μ]
    {d : Family H X} {p : H → b.SameClass} {B : ℝ} {δ : H → ℝ → X → X → ℝ}

/-- Both oscillation decay and the volume argument need exactly these
two estimates. No lower bound on a half-mass level set is used here. -/
theorem InteriorEstimates.logTests (e : InteriorEstimates d p μ B δ) :
    ∀ A : ℝ, 1 ≤ A → ∃ R T β C : ℝ, A < R ∧ 0 < T ∧ 0 < β ∧ 0 ≤ C ∧
      ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ r, 0 < r → r ≤ T → ∀ z,
        (p h).val.LogTests μ (fun x => Real.exp (b.ratio (p h).val x))
          {y | δ h r z y < 8*R} {y | δ h r z y < R} {y | δ h r z y < A} r β C := by
  intro A ha
  obtain ⟨R,T,ε,M,θ,C,hr,ht,he,hm,hθ,hc,tests⟩ := e A ha
  obtain ⟨l,hl,_,small⟩ := small_radius hθ M
  let β := min ε l
  have hb : 0 < β := lt_min he hl
  have fit : M * β^θ < 1/2 := by
    have h := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hb.le (min_le_right ε l) hθ.le) hm
    linarith only [h,small]
  refine ⟨R,T,β,C,hr,ht,hb,hc,?_⟩
  intro h hf r hp hi z
  have t := tests h hf r hp hi z
  have out : R < 8*R := by linarith only [ha,hr]
  refine ⟨t.pos,t.measurable,?_⟩
  intro v hv pos op
  refine ⟨fun q hq => ?_, t.log v hv pos op⟩
  exact t.maximum.fraction t.pos (min_le_left _ _) hm hθ fit (lt_trans hq hr)
    (t.barrier q hq) hv (fun _ h => pos _ (lt_trans h out)) (fun _ h => op _ (lt_trans h out))

theorem InteriorEstimates.density [BorelSpace X] (e : InteriorEstimates d p μ B δ) : LocalDensity d p μ B δ := by
  intro A ha
  obtain ⟨R,T,β,C,hr,ht,hb,hc,tests⟩ := e.logTests A ha
  refine ⟨R,Real.exp (-(2*C+C/β))/8,T,hr,by positivity,ht,?_⟩
  intro h hf r hp hi z
  have out : R < 8*R := by linarith only [ha,hr]
  exact (tests h hf r hp hi z).density hb hc
    (fun _ h => lt_trans h out) (fun _ h => lt_trans h (hr.trans out))

end PCF.LCMA
