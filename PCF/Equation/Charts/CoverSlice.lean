module

public import Kahler.HolderSpaces.CoordinateCompletion
public import PCF.Equation.Poisson.CoverUnit
public import PCF.Equation.Charts.CoverHessianContinuity
public import PCF.CkAlphaEstimate.CoverTransport
public import Kahler.Energy.CoverAubinCompletion

/-! # Construct the invariant slice from a dense set of regular potentials

All coordinate shifts use the constant vector in the very same
projected Laplacian. Smooth density and the energy extension are
static. The evolution is used to recover positive-time smoothness.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set Function WeightedAverage
open scoped ContDiff ComplexOrder

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  (c : CoverModel H a ν (P.evolution ι log))

def movingMean (u : E) :=
  (functional (c.family.b.probability ν) (c.read (log u))).comp c.read

def energyNormalization (unit : ∀ x, c.ev x (ι P.one) = 1)
    (reg : ContDiffOn ℝ ∞ log P.U) : PCF.ParabolicTheory.Normalization P.U P.one :=
  PCF.ParabolicTheory.Normalization.energy (c.family.b.probability ν) (c.read.comp ι)
    (c.read ∘ log) (ContinuousMap.ext unit)
    (fun u hu => c.read.contDiff.contDiffAt.comp u (reg.contDiffAt (P.op.mem_nhds hu)))

omit [Nonempty X] in
theorem coord_injective : Injective c.coord := by
  intro h k e
  apply c.faithful
  funext x
  rw [← c.potential, ← c.potential, e]

omit [Nonempty X] in
include c in
/-- The zero potential gives a state even if the chosen gauge translates it. -/
theorem inhabited : Nonempty H := by
  obtain ⟨h,_,_⟩ := c.complete 0 (fun _ => contDiffOn_const)
    ⟨_, c.family.b.represents_self⟩
  exact ⟨h⟩

def state : E → H :=
  letI := c.inhabited
  invFun c.coord

omit [Nonempty X] in
theorem left : LeftInverse c.state c.coord :=
  letI := c.inhabited
  leftInverse_invFun c.coord_injective

omit [Nonempty X] in
/-- The moving density on the dense set is already fixed by the
coordinate chart. No evolution or pressure equation enters here. -/
theorem geometric : c.realized ⊆ c.geometricDomain := by
  rintro u ⟨hu,g,rep⟩
  have mem : u ∈ P.U := c.domain_eq.symm.subset hu
  exact ⟨mem, g, rep, funext fun x =>
    (congrFun rep.relativeDensity_eq_ratio.symm x).trans (c.log_density mem x).symm⟩

omit [Nonempty X] in
theorem dense [CompleteSpace E] : P.U ⊆ closure c.geometricDomain :=
  c.domain_eq.subset.trans (c.dense_realized.trans (closure_mono c.geometric))

section Energy
variable [CompleteSpace E]

theorem extension : ∃ J : E → ℝ, ContinuousOn J P.U ∧
    (∀ x ∈ P.U, ∀ v, c.family.b.Represents v (c.read (ι x)) →
      J x = c.family.b.aubinMabuchi ν v (c.read (ι x))) ∧
    ∀ {I : Set ℝ} {t : ℝ} {z : ℝ → E} {y : C(X,ℝ)}, t ∈ I → ContinuousOn z I →
      MapsTo z I P.U → HasDerivWithinAt ((c.read ∘ ι) ∘ z) y I t →
      HasDerivWithinAt (J ∘ z)
        (functional (c.family.b.probability ν) (c.read (log (z t))) y) I t :=
  ComplexCover.Potential.aubinMabuchi_completion a.cutoffs ν
    (D := c.geometricDomain) (U := P.U) (p := c.read ∘ ι) (F := c.read ∘ log)
    (fun _ h => h.1) (c.dense)
    (c.read.continuous.comp ι.continuous).continuousOn
    (c.read.continuous.comp_continuousOn c.smoothLog.continuousOn) (fun _ hx => hx.2)

def energy := (c.extension).choose

theorem energy_eq (h : H) : c.energy (c.coord h) =
    c.family.b.aubinMabuchi ν (c.family.u h) (c.family.φ h) := by
  have e : ⇑(c.read (ι (c.coord h))) = c.family.φ h := funext (c.potential h)
  have hv : c.family.b.Represents (c.family.u h) (c.read (ι (c.coord h))) := by
    rw [e]
    exact c.family.represents h
  exact ((c.extension).choose_spec.2.1 _ (c.adm h) _ hv).trans (by rw [e])

end Energy

variable [CompleteSpace E] [CompleteSpace F]

/-- The conditions left on the regular subspace and the raw elliptic
operator. All fields are independent of the evolution equation. -/
structure SliceGeometry where
  spaces : c.Spaces
  normalized : c.charts.Normalized ν (haar := haar)
  coefficients : c.ChartCoefficients
  gauge : ∀ u ∈ c.geometricDomain, ∀ v, P.gauge (u,v) = c.meanGauge u v

namespace SliceGeometry
variable {c} (s : c.SliceGeometry)
include s

/-- Identify the unit at a single represented potential before using
any chart translations or regularity of the evolution. -/
theorem unit : ∀ x, c.ev x (ι P.one) = 1 := by
  obtain ⟨h⟩ := c.inhabited
  apply Spaces.unit s.spaces h
  apply s.gauge
  refine ⟨c.adm h, c.family.u h, ?_, funext (fun x => (c.density h x).symm)⟩
  rw [show ⇑(c.read (ι (c.coord h))) = c.family.φ h from funext (c.potential h)]
  exact c.family.represents h

theorem translations : c.Translations := Translations.of_charts s.unit s.coefficients

theorem read_shift (h : H) (k : ℝ) :
    ⇑(c.read (ι (c.coord h - k • P.one))) = fun x => c.family.φ h x - k := by
  funext x
  change c.ev x (ι (c.coord h - k • P.one)) = _
  rw [map_sub, map_smul, map_sub, map_smul, s.unit, smul_eq_mul, mul_one]
  exact congrArg (· - k) (c.potential h x)

omit s [CompleteSpace E] [CompleteSpace F] in
theorem integral (h : H) (f : F) :
    c.movingMean (c.coord h) f = ∫ x, c.ev x f ∂(c.family.u h).probability ν := by
  rw [movingMean, ContinuousLinearMap.comp_apply, functional_apply, c.family.movingIntegral ν]
  change (∫ x, Real.exp (c.ev x (log (c.coord h))) * c.ev x f ∂c.family.b.probability ν) = _
  simp_rw [show ∀ x, c.ev x (log (c.coord h)) = c.family.F h x from c.density h]
  rfl

theorem recover {u : E} (hu : u ∈ P.U) (reg : u ∈ c.regularDomain) (hz : c.energy u = 0) :
    c.coord (c.state u) = u := by
  obtain ⟨h, k, e⟩ := reg
  have hp : ⇑(c.read (ι u)) = fun x => c.family.φ h x - k := by rw [e, s.read_shift]
  have hv : c.family.b.Represents ((c.family.u h).shift k) (c.read (ι u)) := by
    rw [hp]
    exact (c.family.represents h).shift k
  have hj := (c.extension).choose_spec.2.1 _ hu _ hv
  change c.energy u = _ at hj
  rw [hz, hp, (c.family.represents h).aubinMabuchi_shift a.cutoffs ν] at hj
  have he : c.family.b.aubinMabuchi ν (c.family.u h) (c.family.φ h) = 0 := s.normalized h
  have hk : k = 0 := (sub_eq_zero.mp hj.symm).symm.trans he
  rw [e, hk, zero_smul, sub_zero, c.left h]

/-- The elliptic scalar component is determined on the entire domain
by its values on potentials that admit the geometric description. -/
theorem gauge_eq (u : E) (hu : u ∈ P.U) (v : E) :
    P.gauge (u,v) = (c.energyNormalization s.unit c.smoothLog).value (u,v) := by
  let N := c.energyNormalization s.unit c.smoothLog
  have point : ContinuousAt (fun a : E => (a,v)) u :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have l : ContinuousAt (fun a : E => P.gauge (a,v)) u :=
    (P.smoothGauge u hu v).continuousAt.comp (f := fun a => (a,v)) point
  have r : ContinuousAt (fun a : E => N.value (a,v)) u :=
    (N.smooth u hu v).continuousAt.comp (f := fun a => (a,v)) point
  have h₁ := ContinuousWithinAt.closure_le (c.dense hu) l.continuousWithinAt
    r.continuousWithinAt (fun a ha => (s.gauge a ha v).le)
  have h₂ := ContinuousWithinAt.closure_le (c.dense hu) r.continuousWithinAt
    l.continuousWithinAt (fun a ha => (s.gauge a ha v).ge)
  exact le_antisymm h₁ h₂

theorem pressure_mean (u : E) (hu : u ∈ P.U) :
    c.movingMean u (ι (P.pressure u)) = c.movingMean u (log u) := by
  have eq : P.gauge (u,P.pressure u) = 0 := congrArg Prod.snd (P.equation hu)
  rw [s.gauge_eq u hu] at eq
  unfold energyNormalization at eq
  rw [PCF.ParabolicTheory.Normalization.energy_zero] at eq
  rw [← sub_eq_zero, ← map_sub, movingMean, ContinuousLinearMap.comp_apply, map_sub,
    functional_apply]
  exact eq

variable [CompleteSpace Y] (th : (P.evolution ι log).Theory)
include th

theorem regularize {u : ℝ → E} {T : ℝ} (sol : (P.evolution ι log).Solution u (Ico 0 T)) :
    MapsTo u (Ioo 0 T) c.regularDomain := by
  intro t ht
  apply c.regular_of_smooth s.unit ((c.pos _).mp (sol.adm (Ioo_subset_Ico_self ht)))
  intro i
  exact (s.translations.interior th sol i).comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hx => ⟨ht,hx⟩)

/-- Scalar regularity comes from local translations at positive times.
At time zero only the initial state and one-sided derivatives are used. -/
theorem ofStrong {h : H} {u : ℝ → E} {T : ℝ} (init : u 0 = c.coord h)
    (sol : (P.evolution ι log).Solution u (Ico 0 T))
    (zero : ∀ t ∈ Ico 0 T, c.energy (u t) = 0) :
    (∀ t ∈ Ico 0 T, u t ∈ c.regularDomain) ∧ c.smooth (c.state ∘ u) (Ico 0 T) := by
  have joint := s.translations.interior th sol
  have reg : MapsTo u (Ico 0 T) c.regularDomain := by
    intro t ht
    rcases ht.1.eq_or_lt with e | e
    · rw [← e, init]
      exact ⟨h, 0, by rw [zero_smul, sub_zero]⟩
    exact s.regularize th sol ⟨e,ht.2⟩
  have e : EqOn (c.coord ∘ (c.state ∘ u)) u (Ico 0 T) :=
    fun t ht => s.recover (sol.adm ht) (reg ht) (zero t ht)
  refine ⟨fun _ ht => reg ht, sol.cont.congr e, ?_, ?_⟩
  · intro t ht
    exact ((sol.deriv t ht).congr_of_mem
      (fun r hr => congrArg ι (e hr)) ht).differentiableWithinAt
  · intro i
    rw [interior_Ico]
    refine ((joint i).of_le (by simp : (4 : WithTop ℕ∞) ≤ ∞)).congr fun z hz => ?_
    exact (c.potential (c.state (u z.1)) _).symm.trans
      (congrArg (fun v => c.ev (a.e i z.2) (ι v)) (e (Ioo_subset_Ico_self hz.1)))

def data (th : (P.evolution ι log).Theory) : c.SliceData where
  state := c.state
  left := c.left
  energy := c.energy
  mean := c.movingMean
  zero h := (c.energy_eq h).trans (s.normalized h)
  regular u := u ∈ c.regularDomain
  slice _ := s.recover
  first _ _ t ht ct adm _ dy :=
    (c.extension).choose_spec.2.2 ht ct adm
      (c.read.hasFDerivAt.comp_hasDerivWithinAt t dy)
  gauge := s.pressure_mean
  toStrong _ _ reg := ⟨reg.1, reg.2.1⟩
  ofStrong _ _ _ := s.ofStrong th
  integral := integral

end SliceGeometry
end PCF.Flow.CoverModel
