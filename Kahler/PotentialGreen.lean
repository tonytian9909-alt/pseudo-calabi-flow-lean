module

public import Kahler.NormalFlux
public import Kahler.PotentialVolume
public import Kahler.PotentialCutoff
public import Kahler.RelativeBochner
import Mathlib.Tactic.Ring


/-! # Weighted Green identities in moving volume

The background multiplier in fixed coordinates is b exp(F), producing
a positive log density derivative. The moving multiplier is simply b.
Both are differentiated along a single real vector of the flux.
-/

@[expose] public section
noncomputable section
namespace Kahler.PotentialAtlas
open ComplexHessian MatrixCalculus RealFlux PotentialChart ScalarHessian Matrix
open MeasureTheory Measure Filter
open scoped Matrix.Norms.Operator Topology ComplexConjugate

variable {ι κ M E V : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MeasurableSpace M] [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {μ : Measure M} {ν : Measure V} {s : M → NormalPair ι E}
  {f u b v ρ db dv : M → ℝ} {F U : M → E → ℂ}
  {a : PotentialAtlas κ μ ν s} {q : M → E → M}

/-- The scalar and the observable before any multiplier is chosen. -/
structure RealTest (a : PotentialAtlas κ μ ν s) (f u : M → ℝ) (F U : M → E → ℂ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ 2 (f ∘ (a.chart i).param) (a.chart i).U
  obs : ∀ i, ContDiffOn ℝ 1 (u ∘ (a.chart i).param) (a.chart i).U
  change : ∀ i, (a.chart i).Transforms f u F U
  diff : ∀ x, DifferentiableAt ℝ (F x) (s x).x
  real : ∀ x, ∀ᶠ z in 𝓝 (s x).x, conj (F x z) = F x z

theorem RealTest.self (t : a.RealTest f u F U) : a.RealTest f f F F := by
  refine ⟨t.smooth, fun i => (t.smooth i).of_le (by norm_num), ?_, t.diff, t.real⟩
  intro i y hy x
  exact (t.change i y hy).self (t.diff x) (t.real x)
    (((smooth_complexify (t.smooth i)).contDiffAt
      ((a.chart i).isOpen.mem_nhds hy)).differentiableAt (by norm_num))
    (Eventually.of_forall fun _ => Complex.conj_ofReal _)

namespace Flux

/-- ρ is the density of this cofactor in the normal frame. Its
transformation factor to the fixed chart is the squared Jacobian. -/
structure Along (d : a.Flux) (f ρ b db : M → ℝ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ 1 (b ∘ (a.chart i).param) (a.chart i).U
  eval : ∀ i y, ∀ hy : y ∈ (a.chart i).U, let c := a.chart i
    let x := c.param y
    pair c.X c.Y (d.fixed i) (c.pull f) (b ∘ c.param) y =
      (‖(c.change y hy).A.det‖^2 * ρ x) * db x

namespace Along
variable {d : a.Flux}

theorem congr (h : d.Along f ρ b db) (hv : ∀ x, b x = v x) (hd : ∀ x, db x = dv x) :
    d.Along f ρ v dv := by rwa [← funext hv, ← funext hd]

theorem diff (h : d.Along f ρ b db) (i : κ) {y : V} (hy : y ∈ (a.chart i).U) :
    DifferentiableAt ℝ (b ∘ (a.chart i).param) y :=
  ((h.smooth i).contDiffAt ((a.chart i).isOpen.mem_nhds hy)).differentiableAt one_ne_zero

def direction (d : a.Flux) (f : M → ℝ) (i : κ) : V → V :=
  let c := a.chart i
  vector c.X c.Y (coeff c.X c.Y (d.fixed i) (c.pull f))

theorem deriv (h : d.Along f ρ b db) (i : κ) (y : V) (hy : y ∈ (a.chart i).U) :
    let c := a.chart i
    let x := c.param y
    fderiv ℝ (b ∘ c.param) y (direction d f i y) =
      (‖(c.change y hy).A.det‖^2 * ρ x) * db x :=
  (fderiv_vector (a.chart i).X (a.chart i).Y (coeff (a.chart i).X (a.chart i).Y
    (d.fixed i) ((a.chart i).pull f)) (h.diff i hy)).trans (h.eval i y hy)

theorem of_deriv
    (hb : ∀ i, ContDiffOn ℝ 1 (b ∘ (a.chart i).param) (a.chart i).U)
    (he : ∀ i y, ∀ hy : y ∈ (a.chart i).U, let c := a.chart i
      let x := c.param y
      fderiv ℝ (b ∘ c.param) y (direction d f i y) =
        (‖(c.change y hy).A.det‖^2 * ρ x) * db x) :
    d.Along f ρ b db := by
  refine ⟨hb, fun i y hy => ?_⟩
  exact (fderiv_vector (a.chart i).X (a.chart i).Y (coeff (a.chart i).X (a.chart i).Y
    (d.fixed i) ((a.chart i).pull f))
    (((hb i).contDiffAt ((a.chart i).isOpen.mem_nhds hy)).differentiableAt one_ne_zero)).symm.trans
    (he i y hy)


theorem const (c : ℝ) : d.Along f ρ (fun _ => c) 0 := by
  refine of_deriv (fun _ => contDiffOn_const) ?_
  intro i y hy
  simp [Function.comp_def]

theorem add (h : d.Along f ρ b db) (k : d.Along f ρ v dv) :
    d.Along f ρ (b + v) (db + dv) := by
  refine of_deriv (fun i => (h.smooth i).add (k.smooth i)) ?_
  intro i y hy c x
  rw [show (b + v) ∘ c.param = b ∘ c.param + v ∘ c.param from rfl,
    fderiv_add (h.diff i hy) (k.diff i hy), _root_.add_apply,
    h.deriv i y hy, k.deriv i y hy, Pi.add_apply, mul_add]

theorem sub (h : d.Along f ρ b db) (k : d.Along f ρ v dv) :
    d.Along f ρ (b - v) (db - dv) := by
  refine of_deriv (fun i => (h.smooth i).sub (k.smooth i)) ?_
  intro i y hy c x
  rw [show (b - v) ∘ c.param = b ∘ c.param - v ∘ c.param from rfl,
    fderiv_sub (h.diff i hy) (k.diff i hy), _root_.sub_apply,
    h.deriv i y hy, k.deriv i y hy, Pi.sub_apply, mul_sub]

theorem mul (h : d.Along f ρ b db) (k : d.Along f ρ v dv) :
    d.Along f ρ (b * v) (b * dv + v * db) := by
  refine of_deriv (fun i => (h.smooth i).mul (k.smooth i)) ?_
  intro i y hy c x
  rw [show (b * v) ∘ c.param = b ∘ c.param * v ∘ c.param from rfl,
    fderiv_mul (h.diff i hy) (k.diff i hy)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    h.deriv i y hy, k.deriv i y hy, Pi.add_apply, Pi.mul_apply, Function.comp_apply, c, x]
  ring

theorem exp (h : d.Along f ρ b db) :
    d.Along f ρ (Real.exp ∘ b) ((Real.exp ∘ b) * db) := by
  refine of_deriv (fun i => (h.smooth i).exp) ?_
  intro i y hy c x
  have he := (Real.hasDerivAt_exp (b x)).comp_hasFDerivAt y (h.diff i hy).hasFDerivAt
  rw [Function.comp_assoc, he.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, h.deriv i y hy, Pi.mul_apply,
    Function.comp_apply, c, x]
  ring

end Along
end Flux

section Contractions

variable {d : a.Flux} {lap du : M → ℝ}

theorem RealTest.transport (t : a.RealTest f u F U)
    (h : ∀ x, Contractions (s x).X (s x).Y (d.point x) (F x) (U x)
      (s x).x (ρ x) (lap x) (du x)) (i : κ) (y : V) (hy : y ∈ (a.chart i).U) :
    let c := a.chart i
    let x := c.param y
    Contractions c.X c.Y (d.fixed i) (c.pull f) (c.pull u) y
      (‖(c.change y hy).A.det‖^2 * ρ x) (lap x) (du x) :=
  (h ((a.chart i).param y)).change (t.change i y hy) (d.change i y hy) rfl

theorem RealTest.along (t : a.RealTest f u F U)
    (h : ∀ x, Contractions (s x).X (s x).Y (d.point x) (F x) (U x)
      (s x).x (ρ x) (lap x) (du x)) : d.Along f ρ u du :=
  ⟨t.obs, fun i y hy => (t.transport h i y hy).real_pair EventuallyEq.rfl⟩

theorem RealTest.moving (t : a.RealTest f u F U) (x : M) :
    Contractions (s x).X (s x).Y ((Flux.moving a .ordinary).point x) (F x) (U x)
      (s x).x (s x).density ((s x).lap (F x)) ((s x).movingPairing (U x) (F x)) :=
  (s x).contractions _ (t.diff x) (t.real x)

theorem RealTest.background (t : a.RealTest f u F U) (x : M) :
    Contractions (s x).X (s x).Y ((Flux.background a).point x) (F x) (U x)
      (s x).x ((1 : M → ℝ) x) ((s x).normalLap (F x)) ((s x).normalPairing (U x) (F x)) :=
  (s x).base_contractions _ (t.diff x) (t.real x)

theorem RealTest.movingAlong (t : a.RealTest f u F U) :
    (Flux.moving a .ordinary).Along f (fun x => (s x).density) u
      (fun x => (s x).movingPairing (U x) (F x)) :=
  t.along t.moving

theorem RealTest.backgroundAlong (t : a.RealTest f u F U) :
    (Flux.background a).Along f 1 u (fun x => (s x).normalPairing (U x) (F x)) :=
  t.along t.background

theorem RealTest.continuousMoving (t : a.RealTest f u F U) (h : a.Cutoffs q) :
    Continuous (fun x => (s x).lap (F x)) ∧
      Continuous (fun x => (s x).movingPairing (U x) (F x)) :=
  (h.test .ordinary t.smooth t.change).continuous_contractions h.sections t.obs t.moving

/-- The background density is positive even when no background
volume measure has been specified separately. -/
theorem RealTest.continuousBackground (t : a.RealTest f u F U) (h : a.Cutoffs q) :
    Continuous (fun x => (s x).normalLap (F x)) ∧
      Continuous (fun x => (s x).normalPairing (U x) (F x)) := by
  have hc (i : κ) : let c := a.chart i
      ContinuousOn ((fun x => (s x).normalLap (F x)) ∘ c.param) c.U ∧
      ContinuousOn ((fun x => (s x).normalPairing (U x) (F x)) ∘ c.param) c.U := by
    let c := a.chart i
    refine continuousOn_contractions c.X c.Y c.isOpen (ρ := c.baseDensity)
      c.continuousAt_baseDensity c.baseDensity_pos
      ((Flux.background a).regular i).smooth (smooth_complexify (t.smooth i)) (t.obs i) ?_
    · intro y hy
      rw [c.baseDensity_eq y hy]
      exact t.transport t.background i y hy
  exact ⟨a.continuous_of_sections h.sections fun i => (hc i).1,
    a.continuous_of_sections h.sections fun i => (hc i).2⟩

end Contractions

section Integration
variable [BorelSpace M] [CompactSpace M] [IsFiniteMeasure μ]
  [BorelSpace V] [FiniteDimensional ℝ V] [IsAddHaarMeasure ν]
  {d : a.Flux} {lap du div pairing : M → ℝ}

/-- The divergence and the observable pairing are identified in each
fixed chart. Their global continuity follows from the same identities. -/
theorem Cutoffs.green (h : a.Cutoffs q) (t : a.RealTest f u F U)
    (hb : d.Along f ρ b db)
    (hc : ∀ x, Contractions (s x).X (s x).Y (d.point x) (F x) (U x)
      (s x).x (ρ x) (lap x) (du x))
    (hl : ∀ x, ρ x * (b x * lap x + db x) = (s x).density * div x)
    (hp : ∀ x, ρ x * (b x * du x) = (s x).density * pairing x) :
    Green μ u div pairing := by
  have localDiv (i : κ) (y : V) (hy : y ∈ (a.chart i).U) :
      let c := a.chart i
      let x := c.param y
      b x * (d.fixed i y * gram c.X c.Y (c.pull f) y).trace.re +
        pair c.X c.Y (d.fixed i) (c.pull f) (b ∘ c.param) y = c.density y * div x := by
    let c := a.chart i
    let x := c.param y
    let J := ‖(c.change y hy).A.det‖^2
    have hρ : c.density y = J * (s x).density := (c.change y hy).density
    dsimp only
    rw [(t.transport hc i y hy).hessian, hb.eval i y hy, hρ, mul_assoc J (s x).density, ← hl x]
    dsimp only [J, x, c]
    ring
  have localPair (i : κ) (y : V) (hy : y ∈ (a.chart i).U) :
      let c := a.chart i
      let x := c.param y
      b x * pair c.X c.Y (d.fixed i) (c.pull f) (u ∘ c.param) y = c.density y * pairing x := by
    let c := a.chart i
    let x := c.param y
    let J := ‖(c.change y hy).A.det‖^2
    have hρ : c.density y = J * (s x).density := (c.change y hy).density
    dsimp only
    rw [(t.along hc).eval i y hy, hρ, mul_assoc J (s x).density, ← hp x]
    dsimp only [J, x, c]
    ring
  have cont (i : κ) : let c := a.chart i
      ContinuousOn (div ∘ c.param) c.U ∧ ContinuousOn (pairing ∘ c.param) c.U := by
    let c := a.chart i
    have hn (y : V) (hy : y ∈ c.U) := c.isOpen.mem_nhds hy
    have hd (y : V) (hy : y ∈ c.U) : ContinuousAt c.density y :=
      (contDiffAt_det (contDiff_gram c.X c.Y ((smooth_complexify c.smooth).contDiffAt (hn y hy))
        (m := 2) (by norm_num))).continuousAt.re
    let T := fun y => (d.fixed i y * gram c.X c.Y (c.pull f) y).trace.re
    let D := pair c.X c.Y (d.fixed i) (c.pull f)
    have ct (y : V) (hy : y ∈ c.U) : ContinuousAt T y :=
      continuousAt_trace_re (((d.regular i).smooth.contDiffAt (hn y hy)).continuousAt.mul
        (contDiff_gram c.X c.Y ((smooth_complexify (t.smooth i)).contDiffAt (hn y hy))
          (m := 0) (by norm_num)).continuousAt)
    have cd (v : V → ℝ) (hv : ContDiffOn ℝ 1 v c.U) (y : V) (hy : y ∈ c.U) :
        ContinuousAt (D v) y :=
      continuousAt_pair c.X c.Y ((d.regular i).smooth.contDiffAt (hn y hy))
        ((smooth_complexify (t.smooth i)).contDiffAt (hn y hy)) (hv.contDiffAt (hn y hy))
    have cb (y : V) (hy : y ∈ c.U) := ((hb.smooth i).contDiffAt (hn y hy)).continuousAt
    exact ⟨continuousOn_of_density c.isOpen hd c.positive
      (fun y hy => ((cb y hy).mul (ct y hy)).add (cd _ (hb.smooth i) y hy)) (localDiv i),
      continuousOn_of_density c.isOpen hd c.positive
        (fun y hy => (cb y hy).mul (cd _ (t.obs i) y hy)) (localPair i)⟩
  obtain ⟨e, ce, he, err, curves⟩ := h.weighted d t.smooth t.change
    (fun i => (hb.smooth i).continuousOn)
  refine Green.of_open_charts (ν := ν) (dirs := fun i => dirs (a.chart i).X (a.chart i).Y) ?_
    (a.continuous_of_sections h.sections fun i => (t.obs i).continuousOn)
    (a.continuous_of_sections h.sections fun i => (cont i).1)
    (a.continuous_of_sections h.sections fun i => (cont i).2) a.continuous ce a.one curves
  intro i
  let c := a.chart i
  exact OpenFluxChart.of_hessian c.isOpen c.region c.param c.cont c.density c.measurable
    (fun y hy => (c.positive y hy).le) c.volume (fun x hx => ⟨c.outside x hx, he i x hx⟩)
    c.cutoff c.compact c.interior (t.obs i) (d.regular i) (smooth_complexify (t.smooth i))
    (hb.smooth i) (localDiv i) (localPair i) (err i)

/-- For a moving gradient no additional volume derivative occurs. -/
theorem Cutoffs.movingGreen (h : a.Cutoffs q) (t : a.RealTest f u F U)
    (hb : (Flux.moving a .ordinary).Along f (fun x => (s x).density) b db) :
    Green μ u (fun x => db x + b x * (s x).lap (F x))
      (fun x => b x * (s x).movingPairing (U x) (F x)) :=
  h.green t hb t.moving (fun _ => by rw [add_comm]) (fun _ => rfl)

theorem RealTest.green (t : a.RealTest f u F U) (h : a.Cutoffs q) :
    Green μ u (fun x => (s x).lap (F x)) (fun x => (s x).movingPairing (U x) (F x)) := by
  simpa only [Pi.zero_apply, zero_add, one_mul] using h.movingGreen t (Flux.Along.const 1)

/-- For the background gradient the weight in fixed coordinates is b exp(F).
The extra derivative is the background pairing with the log density. -/
theorem Cutoffs.backgroundGreen (h : a.Cutoffs q) (t : a.RealTest f u F U)
    (tf : a.RealTest f (fun x => ((s x).F (s x).x).re) F (fun x => (s x).F))
    (hb : (Flux.background a).Along f 1 b db) :
    Green μ u (fun x => db x + b x *
      ((s x).normalLap (F x) + (s x).normalPairing (s x).F (F x)))
      (fun x => b x * (s x).normalPairing (U x) (F x)) := by
  refine h.green t (tf.backgroundAlong.exp.mul hb) t.background ?_ ?_
  · intro x
    simp only [Pi.one_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply, (s x).density_exp]
    ring
  · intro x
    simp only [Pi.one_apply, Pi.mul_apply, Function.comp_apply, (s x).density_exp]
    ring

end Integration
end Kahler.PotentialAtlas
