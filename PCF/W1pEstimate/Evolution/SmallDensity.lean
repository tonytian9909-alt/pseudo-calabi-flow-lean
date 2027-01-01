module

public import Kahler.OpenTimeWeight
public import PCF.W1pEstimate.Evolution.DensityEvolution
public import PCF.W1pEstimate.Evolution.SmallSobolev
public import PCF.W1pEstimate.Static.TraceRegular
public import PCF.W1pEstimate.Static.PressureScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small-density tests from the two geometric frames

The elliptic input to (4.209) uses the background normal frame for the
inverse trace and the moving normal frame for the pressure. These frames
need only agree on scalar invariants. Both tests are valid at |F| ≤ 1,
before the large weight K in (4.205) is chosen.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.SmallF
open Kahler MeasureTheory Measure Set
open scoped ComplexConjugate Topology

variable {n : ℕ} {p : ℝ} {X : Type*} [MeasurableSpace X] [MetricSpace X]

/-- Translate the two gradient lengths to the squared quantities used
in §4.1. The volume and the evolving scalar F are unchanged. -/
def Slice.pressureSlice (s : Slice X) : Pressure.Slice X where
  μ := s.μ
  finite := s.finite
  F := s.F
  g x := s.gradF x^2
  Q x := s.gradP x^2
  R x := 1 + s.tr x
  contF := s.contF
  contG := s.contGradF.pow 2
  contQ := s.contGradP.pow 2
  contR := continuous_const.add s.contTr
  g_nonneg _ := sq_nonneg _
  q_nonneg _ := sq_nonneg _
  r_nonneg x := add_nonneg zero_le_one (s.tr_nonneg x)

/-- All geometric bounds are chosen at the fixed threshold |F| ≤ 1.
B is the lower bisectional curvature loss and C is the two-sided
reference Ricci bound. The mean scalar curvature m need not be positive. -/
structure Geometry (n : ℕ) (p : ℝ) where
  V : ℝ
  B : ℝ
  C : ℝ
  m : ℝ
  phi : ℝ
  pressure : ℝ
  dimension : 0 < n
  order : 2 ≤ p
  volume : 0 < V
  bisectional : 0 ≤ B
  ricci : 0 ≤ C
  bounded : 0 ≤ pressure

namespace Geometry
variable (b : Geometry n p)

include b in
theorem large : 1 < p := by linarith only [b.order]

def N := max |b.m| b.C

def lam := Static.Trace.traceLambda n b.B

def traceParams := Static.Trace.parameters b.large b.bisectional b.dimension b.volume b.phi 1

def pressureCost := Static.Pressure.plainCost n p b.C b.N

/-- Uniform over the much smaller window |F| ≤ threshold K: the
exponential is at most 2, and the factor K * threshold K is at most 1. -/
def contraction := max (Pressure.Slice.wedgeCost p n)
  (max (p*(p-1)*2*b.N^2) (max (4*p*b.N) (p*2*n*b.N^2)))

def evolutionCost := 2 * max (b.N+p*(3*b.N+b.C)) (24*b.contraction)

theorem N_nonneg : 0 ≤ b.N := b.ricci.trans (le_max_right _ _)

theorem contraction_nonneg : 0 ≤ b.contraction :=
  (Pressure.Slice.wedgeCost_nonneg b.order).trans (le_max_left _ _)

theorem evolutionCost_nonneg : 0 ≤ b.evolutionCost :=
  mul_nonneg (by norm_num) ((mul_nonneg (by norm_num) b.contraction_nonneg).trans
    (le_max_right _ _))

def data : StaticData p where
  toParameters := b.traceParams
  pressure := b.pressure
  error := b.pressureCost
  C := b.evolutionCost
  hpressure := b.bounded
  herror := b.ricci.trans (Static.Pressure.plainCost_spec le_rfl).ricci
  hC := b.evolutionCost_nonneg

theorem contraction_le {K v : ℝ} (hK : 0 < K) (hv : 0 ≤ v) (hs : v ≤ threshold K) :
    Pressure.Slice.contractionCost p K v b.N n ≤ b.contraction := by
  have he := weight_le_two hK hv hs (le_of_eq (abs_of_nonneg hv))
  have hp := b.large
  have h₁ : 0 ≤ p*(p-1) := mul_nonneg (by linarith) (by linarith)
  have h₂ := (smallness hK hv hs).1
  have h₃ := b.N_nonneg
  refine max_le_max le_rfl (max_le_max ?_ (max_le_max ?_ ?_))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he h₁) (sq_nonneg _)
  · apply mul_le_mul_of_nonneg_right _ h₃
    rw [mul_assoc (4*p)]
    exact mul_le_of_le_one_right (by linarith) h₂
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by linarith)) (Nat.cast_nonneg n)) (sq_nonneg _)

theorem bochner_le {K v : ℝ} (hK : 0 < K) (hv : 0 ≤ v) (hs : v ≤ threshold K) :
    Pressure.DensityChart.cost K v b.C b.m ≤ 3*b.N + b.C := by
  exact add_le_add (mul_le_mul_of_nonneg_right
    (show 2*K*v+1 ≤ 3 by linarith only [(smallness hK hv hs).1]) b.N_nonneg) le_rfl

end Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Slice X}
  {b : Geometry n p} {r : X → NormalPair (Fin n) E} {d : Pressure.DensityFrame (Fin n) X E}

/-- Agreement of the background-normal frame with the scalar slice. -/
structure TraceSlice (b : Geometry n p) (s : Slice X) (r : X → NormalPair (Fin n) E) : Prop where
  density : ∀ x, ((r x).F (r x).x).re = s.F x
  trace : ∀ x, Static.Trace.traceAt (r x) = s.tr x
  gradient : ∀ x, Static.Trace.gradientAt (r x) = s.gradF x
  potential : ∀ x, |((r x).phi (r x).x).re| ≤ b.phi
  lower : ∀ x i j, -b.B ≤ (r x).R i j

/-- The pressure half is purely elliptic. It reuses the pressure fields
for the unshifted exponent Z = P. -/
structure PressureSlice (b : Geometry n p) (s : Slice X) (d : Pressure.DensityFrame (Fin n) X E)
    : Prop where
  represents : d.Represents s.pressureSlice
  poisson : Static.Pressure.PoissonData d.s d.P b.C b.m
  realP : ∀ x, ∀ᶠ y in 𝓝 (d.s x).x, conj (d.P x y) = d.P x y
  bound : ∀ x, |(d.P x (d.s x).x).re| ≤ b.pressure

variable [CompactSpace X] [BorelSpace X]

variable {κ κ' V : Type*} [Fintype κ] [Fintype κ'] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MeasurableSpace V] {ω : Measure V} {t : ℝ} {σ : ℝ → Slice X}

omit [CompactSpace X] [BorelSpace X] in
/-- The same normal frames may be used for the evolving test and
the bounded-pressure test, although their exponential weights differ. -/
theorem PressureSlice.of_density {K : ℝ}
    {q : X → Pressure.DensityChart (Fin n) E t b.m}
    (h : Pressure.DensityChart.OnSlice κ V (fun r => (σ r).pressureSlice) K b.C q ω)
    (bound : ∀ x, |((q x).P (q x).s.x).re| ≤ b.pressure) :
    PressureSlice b (σ t) (Pressure.DensityChart.frame q) :=
  ⟨h.frame_represents, h.poisson b.ricci, h.realP, bound⟩

variable [BorelSpace V] [FiniteDimensional ℝ V] [IsAddHaarMeasure ω]

/-- All seven spatial integrations by parts come from the corresponding
coordinate changes and cutoffs. The first three belong to the trace test. -/
def SliceTests.of_atlases {a : PotentialAtlas κ s.μ ω r}
    {z : Static.Pressure.Atlas κ' s.μ ω d.s} {q : X → E → X}
    (tr : TraceSlice b s r) (pr : PressureSlice b s d)
    (vol : s.μ.real univ ≤ b.V) (hf : ∀ x, |s.F x| ≤ 1)
    (sections : ∀ i, Cutoff.Sections (a.χ i) (a.chart i).param (a.chart i).U)
    (ht : Static.Trace.ChartTests a p b.lam) (cut : z.Cutoffs q) (base : z.Background)
    (hp : z.Tests d.P d.P (Static.Pressure.smallWeight b.pressure)) :
    SliceTests b.data s := by
  letI := s.finite
  have reg := ht.regular sections
  have greenT := Static.Trace.FrameTests.of_charts reg ht
  let a := Static.Trace.FrameData.of_potentials p b.lam r tr.lower
    (ht.continuous_gradient sections) greenT
  have hw (x : X) : b.data.m * Static.Trace.observable r p b.lam x ≤ s.tr x ∧
      s.tr x ≤ b.data.M * Static.Trace.observable r p b.lam x := by
    rw [← tr.trace x]
    exact Static.Trace.weight_bounds b.traceParams.hl (zero_le_one.trans b.large.le)
      (tr.potential x) ((tr.density x).symm ▸ hf x) (a.tr_pos b.dimension x).le
  refine {
    u := Static.Trace.observable r p b.lam
    P := Static.Pressure.globalP d.s d.P
    volume := vol
    cu := reg.cw.mul reg.ct
    hu := fun x => (mul_pos (a.positive x) (a.tr_pos b.dimension x)).le
    lo := fun x => (hw x).1
    hi := fun x => (hw x).2
    cp := cut.continuous fun i => (hp.hp i).continuousOn
    bounded := pr.bound
    trace := ?_
    pressure := ?_
  }
  · rw [← funext tr.trace, ← funext tr.gradient]
    exact a.test b.dimension b.large b.bisectional
  · have h := Static.Pressure.boundedTest_of_atlas b.order b.bounded
      (Static.Pressure.smallWeight_pos b.pressure).le cut base hp pr.poisson pr.realP pr.bound le_rfl
    have hQ : (fun x => ((d.s x).normSq (d.P x) (d.s x).x).re) = fun x => s.gradP x^2 :=
      funext fun x => (pr.represents.pressure x).symm
    have hR : (fun x => 1 + Wedge.trace (d.s x).a) = fun x => 1+s.tr x :=
      funext fun x => (pr.represents.trace x).symm
    have hF : (fun x => ((d.s x).normSq (d.s x).reverseLogDensity (d.s x).x).re) =
        fun x => s.gradF x^2 := funext fun x => (pr.represents.gradient x).symm
    simp only [Static.Pressure.fields, Fintype.card_fin, hQ, hR, hF] at h
    exact h

namespace Constants
variable (c : Constants p)

/-- Use the §4.1 signed estimates directly at the large exponent K of
§4.2. The coefficient C already includes dimension factors in the
wedge contribution. It is fixed before K and δ. -/
theorem pointwise_reduction {u g R Q : ℝ}
    (hu : 0 ≤ u) (hg : 0 ≤ g) (hr : 0 ≤ R) (hq : 0 ≤ Q) (hug : u ≤ 2*g) :
    -Pressure.rate p c.K c.δ * (u^p*g) + c.C*(u^p*R + u^(p-1)*R^2 + u^p*Q) ≤
      -(c.K/2)*u^(p+1) + mixedCoeff p c.C*(u^(p+1) + R^(p+1) + Q^(p+1)) := by
  have h := coercive_term c.hp c.K_pos c.K_lower c.δ_pos.le le_rfl hu hg hug
  have h₁ := young hu hr c.pos.le (show (0:ℝ) ≤ 1 by norm_num)
  have h₂ := young hu hr (sub_nonneg.mpr c.hp.le) (show (0:ℝ) ≤ 2 by norm_num)
  have h₃ := young hu hq c.pos.le (show (0:ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at h₁ h₃
  rw [Real.rpow_two, show p-1+2 = p+1 by ring] at h₂
  have hc := c.evolution_nonneg
  have hs : 3*c.C ≤ mixedCoeff p c.C := by
    unfold mixedCoeff
    linarith only [hc, mul_le_mul_of_nonneg_right c.hp.le hc, sq_nonneg p,
      mul_nonneg hc (sq_nonneg p)]
  have ha : u^p*R + u^(p-1)*R^2 + u^p*Q ≤ 3*(u^(p+1)+R^(p+1)+Q^(p+1)) := by
    linarith only [h₁, h₂, h₃, Real.rpow_nonneg hr (p+1), Real.rpow_nonneg hq (p+1)]
  unfold Pressure.rate
  linarith only [h, mul_le_mul_of_nonneg_left ha hc, mul_le_mul_of_nonneg_right hs
    (show 0 ≤ u^(p+1)+R^(p+1)+Q^(p+1) by positivity)]

/-- The two estimates assembled by SliceTests close (4.209) under
the moving-volume evolution. No differentiated unweighted moment is needed. -/
theorem absorbed_of_flow {d : ℝ} (hf : ∀ x, |s.F x| ≤ c.δ)
    (hs : SliceBounds c s)
    (ev : s.pressureSlice.Evolution p c.K c.δ c.C d) :
    d ≤ -s.moment c.K (p+1) + c.cost := by
  let := s.finite
  let a := s.pressureSlice
  have cu := s.u_cont c.K
  have hu := cu.rpow_const (p := p) fun _ => Or.inr c.pos.le
  have hu' := cu.rpow_const (p := p-1) fun _ => Or.inr (sub_nonneg.mpr c.hp.le)
  have hr : 0 ≤ p+1 := by linarith only [c.pos]
  have hz := s.integrable_power cu hr
  have ia := s.integrable_power a.contR hr
  have ib := s.integrable_power a.contQ hr
  have iz := s.integrable (hu.mul a.contG)
  have im := s.integrable (((hu.mul a.contR).add (hu'.mul (a.contR.pow 2))).add (hu.mul a.contQ))
  have h₁ := iz.const_mul (-Pressure.rate p c.K c.δ)
  have h₂ := im.const_mul c.C
  have h₃ := hz.const_mul (-(c.K/2))
  have h₄ := ((hz.add ia).add ib).const_mul (mixedCoeff p c.C)
  have hi := integral_mono (h₁.add h₂) (h₃.add h₄) (fun x => by
    exact c.pointwise_reduction (s.u_nonneg c.K x) (a.g_nonneg x) (a.r_nonneg x)
      (a.q_nonneg x) (mul_le_mul_of_nonneg_right
        (weight_le_two c.K_pos c.δ_pos.le le_rfl (hf x)) (a.g_nonneg x)))
  rw [integral_add' h₁ h₂, integral_add' h₃ h₄, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_add' (hz.add ia) ib, integral_add' hz ia] at hi
  have hmix : d ≤ -(c.K/2)*s.moment c.K (p+1) + mixedCoeff p c.C *
      (s.moment c.K (p+1) + s.traceMoment (p+1) + s.pressureMoment (p+1)) :=
    le_trans ev hi
  exact hmix.trans (c.absorb (s.moment_nonneg _ _)
    (s.raw_le_moment hr c.K_pos.le) (s.shifted_trace (by linarith only [c.pos] : 0 < p+1) hs.volume c.volume_pos.le hs.trace)
    hs.pressure)

end Constants

open TimeIntegral Pressure.DensityChart

/-- A density chart and both elliptic tests at a single interior time.
The pressure atlas and cutoffs are shared between the tests for P and
F. The inverse trace uses the other normal frame. -/
structure ChartData (κ κ' V : Type*) [Fintype κ] [Fintype κ'] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasurableSpace V] (b : Geometry n p) (σ : ℝ → Slice X)
    (q : X → Pressure.DensityChart (Fin n) E t b.m) (ω : Measure V) where
  moving : OnSlice κ V (fun r => (σ r).pressureSlice) b.data.constants.K b.C q ω
  reference : moving.atlas.Background
  bounded : ∀ x, |((q x).P (q x).s.x).re| ≤ b.pressure
  pressure : moving.atlas.Tests (frame q).P (frame q).P (Static.Pressure.smallWeight b.pressure)
  background : X → NormalPair (Fin n) E
  trace : TraceSlice b (σ t) background
  atlas : PotentialAtlas κ' (σ t).μ ω background
  sections : ∀ i, Cutoff.Sections (atlas.χ i) (atlas.chart i).param (atlas.chart i).U
  chartTests : Static.Trace.ChartTests atlas p b.lam
  volume : (σ t).μ.real univ ≤ b.V

namespace ChartData
variable {q : X → Pressure.DensityChart (Fin n) E t b.m}
    (h : ChartData κ κ' V b σ q ω)

def elliptic (hf : ∀ x, |(σ t).F x| ≤ 1) : SliceTests b.data (σ t) :=
  .of_atlases h.trace (.of_density h.moving h.bounded) h.volume hf h.sections h.chartTests
    h.moving.cutoffs h.reference h.pressure

variable {ν : Measure X} [IsFiniteMeasure ν] {I : Set ℝ}

include h in
/-- (4.205)–(4.209) using the same weighted identity as in Lemma 4.14.
The large weight K is used only together with the smaller bound δ. -/
theorem absorbed
    (mv : Moving ν (fun j => (σ j).μ) (fun j => (σ j).u b.data.constants.K)
      (fun j => (σ j).F) I)
    (ht : t ∈ _root_.interior I) (hf : ∀ x, |(σ t).F x| ≤ b.data.constants.δ) :
    ∃ d, HasDerivAt (fun j => (σ j).moment b.data.constants.K p) d t ∧
      d ≤ -(σ t).moment b.data.constants.K (p+1) + b.data.constants.cost := by
  let c := b.data.constants
  let a := (σ t).pressureSlice
  have hp := b.order
  have δ := c.δ_pos
  have hk := c.K_pos
  have reg := h.moving.regular
  have tests := h.moving.tests
  have hg := tests.spatial h.moving.cutoffs h.moving.frame_represents (fun x => (q x).regular) reg
  have parts := tests.contractions h.moving.cutoffs h.moving.frame_represents
    (h.moving.poisson b.ricci) h.moving.realP reg hp hk.le hf
    (by rw [Fintype.card_fin]; exact b.contraction_le hk δ.le le_rfl :
      Pressure.Slice.contractionCost p c.K c.δ b.N (Fintype.card (Fin n)) ≤ b.contraction)
  have cu := TimeIntegral.slice mv.velocity ht
  have cf := TimeIntegral.slice mv.variation ht
  have hc (x : X) := (h.moving.represents x).curvature (h.moving.ricci x) (le_refl b.N)
  let boch (x : X) := (h.moving.represents x).pointwise (h.moving.ricci x) hk.le (hf x)
    (b.bochner_le hk δ.le le_rfl)
  have vol := a.volume_of_balance hp (cu.sub hg.lap) hg.grad hg.pair (cf.sub hg.lapLog)
    hg.energy hg.gram hc (hg.undivided hp cu cf).le
  have ev := a.evolution_of_bochner b.large hf b.contraction_nonneg
    (cu.sub hg.lap) reg.ch reg.cw reg.cs boch vol parts
  have hs := (h.elliptic (fun x => (hf x).trans c.δ_le_one)).bounds
  exact ⟨_, mv.moment_deriv b.large.le ht, c.absorbed_of_flow hf hs ev⟩

end ChartData

variable {ν : Measure X} [IsFiniteMeasure ν] {T ε q : ℝ}

/-- Start the time weight at a positive time, then decrease that starting
time to zero. No continuity or bound on the initial gradient is needed. -/
theorem weighted_of_charts
    (f : Family ν (fun j => (σ j).μ) (fun j => (σ j).u b.data.constants.K)
      (fun j => (σ j).F) (Ioo 0 T))
    (cu : ContinuousOn (Function.uncurry (speed (fun j => (σ j).u b.data.constants.K)))
      (Ioo 0 T ×ˢ univ))
    (cf : ContinuousOn (Function.uncurry (speed (fun j => (σ j).F))) (Ioo 0 T ×ˢ univ))
    (charts : ∀ j ∈ Ioo 0 T, ∃ r : X → Pressure.DensityChart (Fin n) E j b.m,
      Nonempty (ChartData κ κ' V b σ r ω))
    (hf : ∀ t ∈ Ioo 0 T, ∀ x, |(σ t).F x| ≤ b.data.constants.δ) (ht : t ∈ Ioo 0 T) :
    t^p * (σ t).raw (2*p) ≤ b.data.constants.bound T := by
  let c := b.data.constants
  have mv := Pressure.DensityChart.moving_of_charts
    (a := fun j => (σ j).pressureSlice) (ι := Fin n) (E := E) (m := b.m) (δ := c.K) f
    (by rw [isOpen_Ioo.interior_eq]; exact cu) (by rw [isOpen_Ioo.interior_eq]; exact cf) (by
      rw [isOpen_Ioo.interior_eq]
      intro r hr x
      obtain ⟨q, ⟨h⟩⟩ := charts r hr
      exact ⟨q x, h.moving.represents x⟩)
  refine (mul_le_mul_of_nonneg_left ((σ t).raw_le_moment c.pos.le c.K_pos.le)
    (Real.rpow_nonneg ht.1.le p)).trans ?_
  refine TimeWeight.time_weight_open (y := fun j => (σ j).moment c.K p) c.pos (damping_pos c.volume_pos)
    c.cost_nonneg (f.continuous_moment p c.pos.le) (fun j _ => (σ j).moment_nonneg _ _) ?_ t ht
  intro j hj
  obtain ⟨r, ⟨h⟩⟩ := charts j hj
  obtain ⟨d, hd, h₁⟩ := h.absorbed mv (by rwa [isOpen_Ioo.interior_eq]) (hf j hj)
  have h₂ := (σ j).higher_moment c.K c.pos c.volume_pos h.volume
  exact ⟨d, hd, by linarith only [h₁, h₂]⟩

/-- The small-density W¹ᵠ bound from chart data. The auxiliary p may be
chosen at least max 2 (q/2), so that both Green tests include all zeros. -/
theorem sobolev_of_charts
    (f : Family ν (fun j => (σ j).μ) (fun j => (σ j).u b.data.constants.K)
      (fun j => (σ j).F) (Ioo 0 T))
    (cu : ContinuousOn (Function.uncurry (speed (fun j => (σ j).u b.data.constants.K)))
      (Ioo 0 T ×ˢ univ))
    (cf : ContinuousOn (Function.uncurry (speed (fun j => (σ j).F))) (Ioo 0 T ×ˢ univ))
    (charts : ∀ j ∈ Ioo 0 T, ∃ r : X → Pressure.DensityChart (Fin n) E j b.m,
      Nonempty (ChartData κ κ' V b σ r ω))
    (hf : ∀ t ∈ Ioo 0 T, ∀ x, |(σ t).F x| ≤ b.data.constants.δ) (hq : 0 < q) (hqp : q ≤ 2*p)
    (he : 0 < ε) (ht : t ∈ Ico ε T) :
    Kahler.sobolev (σ t).μ q (σ t).F (σ t).gradF ≤ b.data.constants.sobolevBound T ε q := by
  let := (σ t).finite
  let c := b.data.constants
  have ht' : t ∈ Ioo 0 T := ⟨he.trans_le ht.1, ht.2⟩
  obtain ⟨r, ⟨h⟩⟩ := charts t ht'
  have hraw : (σ t).raw (2*p) ≤ c.bound T / ε ^ p := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos he p), mul_comm]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow he.le ht.1 c.pos.le)
      ((σ t).raw_nonneg _)).trans (weighted_of_charts f cu cf charts hf ht')
  refine Kahler.sobolev_le hq c.δ_pos.le (σ t).contF (hf t ht') h.volume ?_
  exact Real.rpow_le_rpow ((σ t).raw_nonneg q)
    (((σ t).lower_moment hq hqp).trans (add_le_add h.volume hraw)) (inv_nonneg.mpr hq.le)

end PCF.ContinuationEstimates.SmallF
