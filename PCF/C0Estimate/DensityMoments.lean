module

public import PCF.C0Estimate.MomentPath
public import PCF.C0Estimate.CoverDensityMoments
public import PCF.C0Estimate.CoverReferences
public import PCF.ShortTime.ChartHeat
public import Kahler.FormAubin
public import Kahler.RechartHeat
public import Kahler.Parabolic.ParabolicSchauderReference
import Kahler.RechartVolume
import Mathlib.Tactic.NormNum

/-! # Tian–Zheng §6.2 on the original Kähler potentials

All observables use the original form, with no choice of local potential
or coordinate Haar unit in their definitions. A single fixed refinement
supplies A, the signed backgrounds and the state space. The constants
are chosen before a solution, before its time window and even before the
coordinate measure used to express its equation.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow
open Kahler MeasureTheory Set NormalizedChart
open Kahler.ComplexCover (Form)

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {U : ℝ → X → ℝ} {I : Set ℝ}

omit [CompactSpace X] [Nonempty X] in
theorem CurvaturePath.changeHaar (path : CurvaturePath b ν U I)
    (μ : Measure (Fin n → ℂ)) [μ.IsAddHaarMeasure] :
    CurvaturePath b μ U I := by
  refine ⟨path.smooth, fun t ht => ?_⟩
  obtain ⟨u,v,h⟩ := path.equation t ht
  exact ⟨u,v,h.represented,h.regular,fun x => by rw [b.meanScalar_haar μ ν,h.poisson],h.velocity⟩

theorem EnergyLevel.changeHaar {E : ℝ} (level : EnergyLevel b ν U I E)
    (μ : Measure (Fin n → ℂ)) [μ.IsAddHaarMeasure] :
    EnergyLevel b μ U I E := by
  intro t ht u h
  rw [← h.aubinEnergy_eq μ,h.aubinEnergy_eq ν,level t ht u h]

namespace DensityMoments

section Definitions
variable (b)

/-- The same background value used by both signs of Lemma 6.4. -/
def coefficient : ℝ := b.onBalls.contactA (b.onBalls.meanScalar volume)

omit [Nonempty X] [MeasurableSpace X] [BorelSpace X] [Fintype κ] in
private theorem positive (R : ℝ) : 0 < b.contactA R :=
  (b.contactSize R).nonneg.trans_lt (b.contactSize R).lt

omit [Nonempty X] [Fintype κ] in
theorem coefficient_pos : 0 < coefficient b := by
  unfold coefficient
  apply positive

/-- J and entropy use different volume forms. -/
def size (f : X → ℝ) : ℝ :=
  (Form.metric b).aubinJ f + (Form.metric b).meanAt f (b.relativeDensity f)

def densityMoment (p : ℝ) (f : X → ℝ) : ℝ :=
  (Form.metric b).meanAt 0 (fun x => Real.exp (p * b.relativeDensity f x))

def weighted (p : ℝ) (f : X → ℝ) : ℝ :=
  (Form.metric b).meanAt 0
    (fun x => Real.exp (p * (b.relativeDensity f x - coefficient b * f x)))

/-- (6.15) and a uniform version of (6.13). Fix the two initial
upper bounds, not a particular path. The interval is open at T. -/
structure Bounds (p : ℝ) : Prop where
  decay : ∀ B : ℝ, ∃ C : ℝ, ∀ (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (T : ℝ) (U : ℝ → X → ℝ), CurvaturePath b ν U (Ico 0 T) →
    EnergyLevel b ν U (Ico 0 T) 0 → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t < T →
    (∀ r ∈ Icc s t, size b (U r) ≤ B) →
    Real.log (weighted b p (U t)) ≤
      Real.exp (-coefficient b * (t-s)) * Real.log (weighted b p (U s)) +
        C * (1 - Real.exp (-coefficient b * (t-s)))
  finite : ∀ T S D : ℝ, ∃ K : ℝ, 0 < K ∧ ∀ (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (U : ℝ → X → ℝ), CurvaturePath b ν U (Ico 0 T) → EnergyLevel b ν U (Ico 0 T) 0 →
    size b (U 0) ≤ S → Real.log (weighted b p (U 0)) ≤ D →
      ∀ t ∈ Ico 0 T, densityMoment b p (U t) ≤ K

end Definitions

omit [Nonempty X] in
/-- A single bound for all solutions starting at the same scalar initial data. -/
theorem Bounds.initial {p : ℝ} (bounds : Bounds b p) (T : ℝ) (f : X → ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
      (U : ℝ → X → ℝ), CurvaturePath b ν U (Ico 0 T) → EnergyLevel b ν U (Ico 0 T) 0 →
      U 0 = f → ∀ t ∈ Ico 0 T, densityMoment b p (U t) ≤ K := by
  obtain ⟨K,pos,h⟩ := bounds.finite T (size b f) (Real.log (weighted b p f))
  exact ⟨K,pos,fun ν _ U path z e => h ν U path z (by rw [e]) (by rw [e])⟩

variable {H : Type*} {m : Model H X} {p : ℝ}

section Transfer
variable (ha : m.A = coefficient b) (mean : ∀ g, m.mean g = ∫ x, g x ∂b.probability volume)

include ha mean in
/-- Convert the three observables separately. In the entropy term
the ratio changes the moving measure back to the reference one. -/
theorem observables {u : a.Potential} {f : X → ℝ} (rep : b.Represents u f)
    (z : b.aubinMabuchi volume u f = 0) {h : H} (val : m.potential h = f)
    (dens : m.F h = b.relativeDensity f) (p : ℝ) :
    size b f = m.S h ∧ Real.log (weighted b p f) = m.logIAt p h ∧
      densityMoment b p f = m.momentAt p h := by
  refine ⟨?_,?_,?_⟩
  · rw [size, rep.aubinJ_eq volume, z, sub_zero, rep.meanAt_eq volume,
      rep.probability_ratio a.cutoffs volume, integral_exp_density (b.continuous_ratio u),
      Model.S, Model.entropy, val, dens, rep.relativeDensity_eq_ratio, mean, mean]
  · rw [weighted, b.represents_self.meanAt_eq volume, Model.logIAt, Model.weightedAt, mean]
    simp only [Model.weightDensity,momentExponent,ha,val,dens]
  · rw [densityMoment, b.represents_self.meanAt_eq volume, Model.momentAt, mean, dens]

include ha mean in
theorem Bounds.of_model (e : MomentEstimates m p)
    (lift : ∀ (T : ℝ) (U : ℝ → X → ℝ), CurvaturePath b volume U (Ico 0 T) →
      EnergyLevel b volume U (Ico 0 T) 0 → ∃ φ, m.Solution φ (Ico 0 T) ∧
        ∀ t ∈ Ico 0 T, m.potential (φ t) = U t ∧ m.F (φ t) = b.relativeDensity (U t)) :
    Bounds b p := by
  have solutions (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
      (T : ℝ) (U : ℝ → X → ℝ) (path : CurvaturePath b ν U (Ico 0 T))
      (z : EnergyLevel b ν U (Ico 0 T) 0) :
      ∃ φ, m.Solution φ (Ico 0 T) ∧ ∀ t ∈ Ico 0 T,
        size b (U t) = m.S (φ t) ∧ Real.log (weighted b p (U t)) = m.logIAt p (φ t) ∧
          densityMoment b p (U t) = m.momentAt p (φ t) := by
    have zero := z.changeHaar volume
    obtain ⟨φ,sol,hφ⟩ := lift T U (path.changeHaar volume) zero
    refine ⟨φ,sol,fun t ht => ?_⟩
    obtain ⟨u,_,eq⟩ := path.equation t ht
    exact observables ha mean eq.represented (zero t ht u eq.represented)
      (hφ t ht).1 (hφ t ht).2 p
  constructor
  · intro B
    obtain ⟨C,hC⟩ := e.decay B
    refine ⟨C,?_⟩
    intro ν _ T U path z s t hs hst ht bound
    obtain ⟨φ,sol,val⟩ := solutions ν T U path z
    have sub : Icc s t ⊆ Ico 0 T := fun _ hr => ⟨hs.trans hr.1,hr.2.trans_lt ht⟩
    rw [(val t ⟨hs.trans hst,ht⟩).2.1,(val s ⟨hs,hst.trans_lt ht⟩).2.1,← ha]
    exact hC φ _ sol s t hst sub fun r hr => (val r (sub hr)).1.ge.trans (bound r hr)
  · intro T S D
    obtain ⟨K,pos,hK⟩ := e.finite_bound T S D
    refine ⟨K,pos,?_⟩
    intro ν _ U path z size0 log0 t ht
    obtain ⟨φ,sol,val⟩ := solutions ν T U path z
    have initial := val 0 ⟨le_rfl,ht.1.trans_lt ht.2⟩
    rw [(val t ht).2.2]
    exact hK φ _ sol 0 t ht.1 (fun _ hr => ⟨hr.1,hr.2.trans_lt ht.2⟩)
      ((sub_zero t).le.trans ht.2.le) (initial.1.ge.trans size0) (initial.2.1.ge.trans log0)

end Transfer
end DensityMoments
end PCF.Flow
