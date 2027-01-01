module

public import LCMA.PowerSource
public import LCMA.BoundedRegularization
public import LCMA.SmoothEstimates
import Mathlib.Tactic.Linarith
import Kahler.CurveDensity
import Kahler.PerturbedVolume
import Kahler.TraceOrder
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Bounded auxiliary potentials in Corollary 1.8(i)

Use the decreasing definition of the Bedford–Taylor product. We do not take
uniform limits of the potentials. The first mixed coefficient converges by
dominated convergence against the Laplacian of a fixed test. Only the
higher-dimensional comparison of positive measures uses Dinew.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Manifold ContDiff

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  {ψ : X → ℝ} {m : Measure X}

local notation "n" => Fintype.card ι
local notation "V" => ENNReal.ofReal b.topMass

/-- A bounded relative PSH potential with its top power in exterior units.
As in `Potential.IsDecreasingProduct`, a global decreasing approximation
is part of the definition, ruling out vacuous weak convergence. Bounded
decreasing limits need not satisfy the continuous-current predicate. -/
structure BoundedProduct (b : a.Potential) (ψ : X → ℝ) (m : Measure X) : Prop where
  bounded : ∃ C : ℝ, ∀ x, |ψ x| ≤ C
  finite : IsFiniteMeasure m
  approximable : ∃ v φ, b.DecreasesTo ψ v φ
  weak : ∀ {v φ}, b.DecreasesTo ψ v φ → ∀ ξ : C(X,ℝ),
    Tendsto (fun j => ∫ x, ξ x ∂a.wedgeMeasure (v j).metric univ)
      atTop (𝓝 (∫ x, ξ x ∂m))

omit [Fintype κ] [Nonempty X] [BorelSpace X] in
theorem BoundedProduct.of_continuous (h : b.IsDecreasingProduct ψ m) :
    BoundedProduct b ψ m := by
  obtain ⟨C,hC⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous
    h.psh.continuous
  exact ⟨⟨C,hC⟩,h.finite,h.approximable,h.weak⟩

omit [Fintype κ] [Nonempty X] [CompactSpace X] in
theorem BoundedProduct.unique {m' : Measure X} (h : BoundedProduct b ψ m)
    (h' : BoundedProduct b ψ m') : m = m' := by
  let := h.finite
  let := h'.finite
  obtain ⟨_,_,seq⟩ := h.approximable
  exact measure_eq_of_integral_continuous fun ξ =>
    tendsto_nhds_unique (h.weak seq ξ) (h'.weak seq ξ)

omit [Fintype κ] [Nonempty X] [CompactSpace X] [BorelSpace X] in
theorem BoundedProduct.psh (h : BoundedProduct b ψ m) : BoundedRelativePSH b ψ := by
  obtain ⟨_,_,seq⟩ := h.approximable
  exact .of_decreasing h.bounded seq

/-- Smooth-test specification of a product with just one bounded
slot and n−1 copies of the fixed smooth metric. -/
def FirstMixedLimit (b : a.Potential) (g : b.SameClass) (ψ : X → ℝ) (σ : Measure X) : Prop :=
  ∀ v φ, b.DecreasesTo ψ v φ → ∀ ξ : X → ℝ, a.SmoothScalar ξ →
    Tendsto (fun j => ∫ x, ξ x * Wedge.trace ((v j).frame g.val x).w
      ∂a.wedgeMeasure g.val.metric univ) atTop (𝓝 ((n:ℝ) * ∫ x, ξ x ∂σ))

/-- Dinew, Theorem 5.1, k = 1 (arXiv:0705.0974), with the smooth
reference measure bⁿ. The mixed product σ is specified by Bedford–Taylor
monotone convergence on smooth tests. The trace coefficient is nσ.
All three measures here are in raw exterior units, without a volume
bound or any linearized PDE assumption. -/
def BoundedDinew (b : a.Potential) : Prop :=
  letI := a.realAtlas
  BorelSpace X → Finite κ → CompactSpace X → IsManifold 𝓘(ℂ, ι → ℂ) ∞ X →
    (Form.metric b).IsKahler → 1 < n →
    ∀ g : b.SameClass, (Form.metric g.val).IsKahler →
    ∀ (ψ : X → ℝ) (M : Measure X), BoundedRelativePSH b ψ → BoundedProduct b ψ M →
    ∀ f h : X → ℝ, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ h x) →
    Integrable f (a.wedgeMeasure b.metric univ) →
    Integrable h (a.wedgeMeasure b.metric univ) →
    weightMeasure (a.wedgeMeasure b.metric univ) f ≤ M →
    weightMeasure (a.wedgeMeasure b.metric univ) h ≤ a.wedgeMeasure g.val.metric univ →
    ∀ σ : Measure X, IsFiniteMeasure σ → FirstMixedLimit b g ψ σ →
      weightMeasure (a.wedgeMeasure b.metric univ)
        (fun x => f x ^ (n:ℝ)⁻¹ * h x ^ (1 - (n:ℝ)⁻¹)) ≤ σ

variable (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "μ" => b.probability ν

omit [Fintype κ] [Nonempty X] [CompactSpace X] in
theorem BoundedProduct.memLp (h : BoundedProduct b ψ m) (ρ : Measure X)
    [IsFiniteMeasure ρ] (p : ℝ≥0∞) : MemLp ψ p ρ := by
  obtain ⟨C,cap⟩ := h.bounded
  obtain ⟨_,_,seq⟩ := h.approximable
  have meas := measurable_of_tendsto_metrizable
    (fun j => (a.continuous_test (seq.represents j).twice).measurable)
    (tendsto_pi_nhds.mpr seq.pointwise)
  exact MemLp.of_bound meas.aestronglyMeasurable C (ae_of_all _ cap)

variable {v : ℕ → a.Potential} {φ : ℕ → X → ℝ}

omit [Fintype κ] [Nonempty X] in
/-- Compactness controls the upper bound via the first approximant and
the given lower bound controls the entire decreasing tail. -/
theorem BoundedProduct.pairing_limit (h : BoundedProduct b ψ m)
    (seq : b.DecreasesTo ψ v φ) (ρ : Measure X) [IsFiniteMeasure ρ]
    {f : X → ℝ} (hf : Continuous f) :
    Tendsto (fun j => ∫ x, φ j x * f x ∂ρ) atTop (𝓝 (∫ x, ψ x * f x ∂ρ)) := by
  have cont (j) := a.continuous_test (seq.represents j).twice
  obtain ⟨C,cap⟩ := h.bounded
  obtain ⟨D,bd⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous (cont 0)
  refine tendsto_integral_of_dominated_convergence (fun x => max C D * ‖f x‖)
    (fun j => ((cont j).mul hf).aestronglyMeasurable)
    (hf.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      |>.const_mul _) (fun j => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => (seq.pointwise x).mul_const _)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) (norm_nonneg _)
  · have lower : ψ x ≤ φ j x :=
      le_of_tendsto (seq.pointwise x) ((eventually_ge_atTop j).mono fun _ hj => seq.antitone hj x)
    exact (neg_le_neg (le_max_left _ _)).trans ((abs_le.mp (cap x)).1.trans lower)
  · exact (seq.antitone (Nat.zero_le j) x).trans
      ((le_abs_self _).trans ((bd x).trans (le_max_right _ _)))

include w in
/-- The distributional trace is the limit of the smooth traces. There
is no Hessian bound for the approximants in this argument. -/
theorem BoundedProduct.trace_limit (h : BoundedProduct b ψ m)
    (seq : b.DecreasesTo ψ v φ) (g : b.SameClass) {ξ : X → ℝ} (sm : a.SmoothScalar ξ) :
    Tendsto (fun j => ∫ x, ξ x * Wedge.trace ((v j).frame g.val x).w ∂g.val.probability ν) atTop
      (𝓝 ((∫ x, ξ x * Wedge.trace (b.frame g.val x).w ∂g.val.probability ν) +
        ∫ x, ψ x * g.val.laplacian ξ x ∂g.val.probability ν)) := by
  have reg : a.Twice ξ := fun i => (sm i).of_le (by simp)
  refine ((h.pairing_limit seq (g.val.probability ν)
    (g.val.continuous_laplacian reg)).const_add _).congr' (Eventually.of_forall fun j => ?_)
  have eq := mixed_trace_identity (g := g) w ν (seq.represents j) ⟨ξ,reg⟩
  rw [distributionL_moving w ν] at eq
  refine Eq.trans (congrArg (_ + ·) ?_) eq
  apply integral_congr_ae
  rw [← b.energy_volume w ν g]
  filter_upwards [(b.energyFamily w ν g).ae_volume_iff.mpr
    (b.testL2_ae ν ⟨φ j,(seq.represents j).twice⟩)] with x hx
  exact congrArg (· * g.val.laplacian ξ x) hx.symm


include w ν in
/-- Construct the first mixed measure before invoking any comparison
theorem. Smooth traces have mass n. A weak cluster point therefore
exists and its smooth pairings are forced by the scalar trace limit
for every decreasing approximation to the same potential. -/
theorem BoundedProduct.first_mixed (power : BoundedProduct b ψ m)
    (hn : 0 < n) (g : b.SameClass) :
    ∃ σ : Measure X, IsFiniteMeasure σ ∧ FirstMixedLimit b g ψ σ := by
  obtain ⟨v,φ,seq⟩ := power.approximable
  let η (j : ℕ) := weightMeasure (g.val.probability ν)
    (fun x => Wedge.trace ((v j).frame g.val x).w)
  have mixed (j) : IsMixedMeasure ν g (b.testL2 ν ⟨φ j,(seq.represents j).twice⟩) (η j) :=
    IsMixedMeasure.classical w ν (seq.represents j)
  let F (j : ℕ) : FiniteMeasure X := ⟨η j,(mixed j).finite w ν hn⟩
  let c : ℝ≥0 := ⟨n,Nat.cast_nonneg _⟩
  have compact := isCompact_setOfPred_finiteMeasure_eq_of_compactSpace X c
  have mem : ∀ᶠ j in atTop, (F j).mass = c :=
    Eventually.of_forall fun j => NNReal.eq ((mixed j).mass w ν)
  obtain ⟨q,_,cluster⟩ := compact.exists_mapClusterPt_of_frequently (f := F) mem.frequently
  have dim : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let σ := ENNReal.ofReal ((n:ℝ)⁻¹ * g.val.topMass) • (q : Measure X)
  refine ⟨σ,Measure.smul_finite _ ENNReal.ofReal_ne_top,?_⟩
  intro v' φ' seq' ξ sm
  let f : C(X,ℝ) := ⟨ξ,a.continuous_test (show a.Twice ξ from fun i => (sm i).of_le (by simp))⟩
  have scalar := power.trace_limit w ν seq g sm
  have rep : Tendsto (fun j => ∫ x, f x ∂η j) atTop
      (𝓝 ((∫ x, ξ x * Wedge.trace (b.frame g.val x).w ∂g.val.probability ν) +
        ∫ x, ψ x * g.val.laplacian ξ x ∂g.val.probability ν)) := by
    refine scalar.congr' (Eventually.of_forall fun j => ?_)
    change _ = ∫ x, ξ x ∂weightMeasure (g.val.probability ν)
      (fun x => Wedge.trace ((v j).frame g.val x).w)
    rw [weightMeasure,integral_withDensity_eq_integral_toReal_smul
      ((v j).continuous_trace_frame g.val).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have pos (x) : 0 ≤ Wedge.trace ((v j).frame g.val x).w :=
      Finset.sum_nonneg fun i _ => ((v j).frame g.val x).w_nonneg i
    simp only [ENNReal.toReal_ofReal (pos _),smul_eq_mul,mul_comm (Wedge.trace _)]
  have limit : Tendsto (fun j => ∫ x, f x ∂η j) atTop (𝓝 (∫ x, f x ∂(q : Measure X))) :=
    le_nhds_of_cauchy_adhp rep.cauchySeq
      (cluster.tendsto_comp ((FiniteMeasure.continuous_integral_of_compactSpace f).tendsto q)).clusterPt
  have id := tendsto_nhds_unique limit rep
  unfold σ
  simp_rw [g.val.wedge_probability ν,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal g.val.topMass_pos.le,
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr dim.le) g.val.topMass_pos.le)]
  change Tendsto _ _ (𝓝 ((n:ℝ) * (((n:ℝ)⁻¹ * g.val.topMass) * ∫ x, f x ∂(q : Measure X))))
  rw [id,← mul_assoc,mul_inv_cancel_left₀ dim.ne']
  exact (power.trace_limit w ν seq' g sm).const_mul _

/-- Top power in probability units. -/
def BoundedUnitPower (b : a.Potential) (ψ : X → ℝ) (m : Measure X) : Prop :=
  BoundedProduct b ψ (ENNReal.ofReal b.topMass • m)

omit [CompactSpace X] [Nonempty X] in
theorem BoundedUnitPower.raw (power : BoundedUnitPower b ψ m) :
    BoundedProduct b ψ (V • m) := power

/-- A bounded PSH potential with its Bedford–Taylor measure specified
by monotone convergence in probability units. Existence of the test
sequences follows from the positive-slope equation. Testing one gives
finiteness of the measure without an additional measure hypothesis. -/
theorem BoundedUnitPower.of_psh (solve : b.AffineMA) (hb : b.Smooth)
    (psh : BoundedRelativePSH b ψ)
    (weak : ∀ v φ, b.DecreasesTo ψ v φ → ∀ ξ : C(X,ℝ),
      Tendsto (fun j => ∫ x, ξ x ∂(v j).probability ν) atTop (𝓝 (∫ x, ξ x ∂m))) :
    BoundedUnitPower b ψ m := by
  obtain ⟨v,φ,seq⟩ := psh.regularize solve hb
  have mass : m.real univ = 1 := by
    have lim := weak v φ seq 1
    simp only [_root_.one_apply,integral_const,smul_eq_mul,mul_one,
      probReal_univ] at lim
    exact tendsto_nhds_unique lim tendsto_const_nhds
  let : IsFiniteMeasure m := ⟨(ENNReal.toReal_pos_iff.mp
    (show 0 < m.real univ by rw [mass]; exact zero_lt_one)).2⟩
  refine ⟨psh.bounded,m.smul_finite ENNReal.ofReal_ne_top,⟨v,φ,seq⟩,?_⟩
  intro y z s ξ
  have change (j : ℕ) : a.wedgeMeasure (y j).metric univ = V • (y j).probability ν := by
    rw [(y j).wedge_probability ν,(s.represents j).topMass_eq]
  simp_rw [change,integral_smul_measure,smul_eq_mul]
  exact (weak y z s ξ).const_mul _

/-- In the continuous case the existing locally recursive definition
supplies the decreasing-product definition with the same measure. -/
theorem UnitPower.bounded (solve : b.AffineMA) (hb : b.Smooth)
    {u : C(X,ℝ)} (power : UnitPower b u m) : BoundedUnitPower b u m :=
  BoundedProduct.of_continuous ((solve.bedfordTaylor_iff hb).mp power.raw)

/-- Conversely, on continuous potentials the locally recursive and
decreasing conventions describe exactly the same measure. -/
theorem BoundedUnitPower.continuous (solve : b.AffineMA) (hb : b.Smooth)
    {u : C(X,ℝ)} (power : BoundedUnitPower b u m) : UnitPower b u m := by
  unfold UnitPower
  rw [b.wedge_mass]
  have p := solve.positiveCurrent_iff.mpr
    (Potential.continuousPSH_iff.mpr ⟨u.continuous,power.raw.psh.positive⟩)
  exact (solve.bedfordTaylor_iff hb).mpr
    ⟨p,power.raw.finite,power.raw.approximable,power.raw.weak⟩

/-- The potential in the fixed background Hilbert space. -/
def BoundedUnitPower.element (power : BoundedUnitPower b ψ m) : Lp ℝ 2 μ :=
  (power.raw.memLp μ 2).toLp ψ

theorem BoundedUnitPower.element_ae (power : BoundedUnitPower b ψ m) :
    ⇑(power.element ν) =ᵐ[μ] ψ := (power.raw.memLp μ 2).coeFn_toLp

include w in
theorem BoundedUnitPower.mixed (power : BoundedUnitPower b ψ m) (g : b.SameClass)
    {σ : Measure X} (seq : b.DecreasesTo ψ v φ)
    (lim : ∀ ξ : X → ℝ, a.SmoothScalar ξ →
      Tendsto (fun j => ∫ x, ξ x * Wedge.trace ((v j).frame g.val x).w
        ∂a.wedgeMeasure g.val.metric univ) atTop (𝓝 ((n:ℝ) * ∫ x, ξ x ∂σ))) :
    IsMixedMeasure ν g (power.element ν) (ENNReal.ofReal (n:ℝ) • V⁻¹ • σ) := by
  intro ξ sm _
  obtain ⟨_,rep⟩ := g.property
  have l := lim ξ sm
  simp_rw [g.val.wedge_probability ν,rep.topMass_eq,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal b.topMass_pos.le] at l
  have id := tendsto_nhds_unique l ((power.raw.trace_limit w ν seq g sm).const_mul b.topMass)
  rw [integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal b.topMass_pos.le,ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ n),
    mul_left_comm, id, inv_mul_cancel_left₀ b.topMass_pos.ne']
  apply congrArg (_ + ·)
  apply integral_congr_ae
  rw [rep.probability_ratio w ν]
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (power.element_ae ν)] with x hx
  exact congrArg (· * g.val.laplacian ξ x) hx.symm

include w in
/-- On a curve the top and first powers coincide. No mixed theorem is used. -/
theorem BoundedUnitPower.curve (power : BoundedUnitPower b ψ m) (one : n = 1)
    (ξ : X → ℝ) (sm : a.SmoothScalar ξ) (pos : ∀ x, 0 ≤ ξ x) :
    (∫ x, ξ x ∂m) = (∫ x, ξ x ∂μ) + ∫ x, power.element ν x * b.laplacian ξ x ∂μ := by
  obtain ⟨v,φ,seq⟩ := power.raw.approximable
  let self : b.SameClass := ⟨b,0,b.represents_self⟩
  have test : IsMixedMeasure ν self (power.element ν) m := by
    have eq : ENNReal.ofReal (n:ℝ) • V⁻¹ • V • m = m := by
      rw [one,Nat.cast_one,ENNReal.ofReal_one,one_smul,smul_smul,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr b.topMass_pos).ne'
          ENNReal.ofReal_ne_top,one_smul]
    conv => rhs; rw [← eq]
    apply power.mixed w ν self seq
    intro f hf
    rw [one,Nat.cast_one,one_mul]
    have ct := a.continuous_test (show a.Twice f from fun i => (hf i).of_le (by simp))
    refine (power.raw.weak seq ⟨f,ct⟩).congr' (Eventually.of_forall fun j => ?_)
    change (∫ x, f x ∂a.wedgeMeasure (v j).metric univ) =
      ∫ x, f x * Wedge.trace ((v j).frame b x).w ∂a.wedgeMeasure b.metric univ
    rw [(v j).wedge_probability ν,(seq.represents j).topMass_eq,b.wedge_probability ν,
      (seq.represents j).probability_ratio w ν,integral_smul_measure,integral_smul_measure,
      integral_withDensity_eq_integral_toReal_smul
        (b.continuous_ratio (v j)).rexp.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [b.curve_trace _ one, ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,
      mul_comm (Real.exp _)]
  have tr (x : X) : Wedge.trace (b.frame b x).w = 1 := by
    rw [← b.frame_T_re,b.frame_T_self,one,Nat.cast_one]
  simpa only [self,tr,mul_one] using test ξ sm pos


section
omit [MetricSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]

private theorem scale_order {ρ η : Measure X} (c : ℝ≥0∞) (le : ρ ≤ η) :
    c • ρ ≤ c • η :=
  Measure.le_iff'.mpr fun E => mul_le_mul_of_nonneg_left (le E) bot_le

/-- Removing the positive scale of a power commutes with forming
the weighted measure, even for merely a.e. measurable densities. -/
theorem weightMeasure_div_pow {ρ : Measure X} (r : X → ℝ) (k : ℕ) {B : ℝ} (pos : 0 < B) :
    weightMeasure ρ (fun x => (|r x| / B)^k) =
      (ENNReal.ofReal (B^k))⁻¹ • weightMeasure ρ (fun x => |r x|^k) := by
  rw [weightMeasure,weightMeasure,← ENNReal.ofReal_inv_of_pos (pow_pos pos k),
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  simp only [div_eq_inv_mul,mul_pow,inv_pow,
    ENNReal.ofReal_mul (inv_nonneg.mpr (pow_pos pos k).le)]
  rfl

end

include w in
/-- Normalize the mixed inequality using the actual density of the
moving metric. No positive lower bound on the density is needed. -/
theorem BoundedDinew.normalized (high : BoundedDinew b) (hb : b.Smooth)
    (hn : 1 < n) (hg : g.val.Smooth) (power : BoundedUnitPower b ψ m)
    {f : X → ℝ} (meas : AEMeasurable f μ) (pos : ∀ x, 0 ≤ f x)
    (dom : weightMeasure μ f ≤ m) :
    ∃ η : Measure X, IsMixedMeasure ν g (power.element ν) (ENNReal.ofReal (n:ℝ) • η) ∧
      weightMeasure μ
        (fun x => f x ^ (n:ℝ)⁻¹ * Real.exp ((1 - (n:ℝ)⁻¹) * b.ratio g.val x)) ≤ η := by
  let d := fun x => Real.exp (b.ratio g.val x)
  have hd : Integrable d (a.wedgeMeasure b.metric univ) := by
    rw [b.wedge_probability ν]
    have integrable : Integrable d μ := (b.continuous_ratio g.val).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    exact integrable.smul_measure ENNReal.ofReal_ne_top
  have dens : weightMeasure (a.wedgeMeasure b.metric univ) d = a.wedgeMeasure g.val.metric univ := by
    obtain ⟨_,p⟩ := g.property
    rw [b.wedge_probability ν,g.val.wedge_probability ν,p.topMass_eq,
      p.probability_ratio w ν,weightMeasure,withDensity_smul_measure]
  have raw : weightMeasure (a.wedgeMeasure b.metric univ) f ≤ V • m := by
    rw [b.wedge_probability ν,weightMeasure,withDensity_smul_measure]
    exact scale_order _ dom
  have hi : Integrable f (a.wedgeMeasure b.metric univ) := by
    let := power.raw.finite
    refine ⟨?_,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
    · rw [b.wedge_probability ν]
      exact (meas.smul_measure _).aestronglyMeasurable
    · have fin := (raw univ).trans_lt (measure_lt_top _ _)
      rw [weightMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at fin
      simpa only [Real.norm_eq_abs,abs_of_nonneg (pos _)] using fin
  obtain ⟨σ,fin,lim⟩ := power.raw.first_mixed w ν (Nat.zero_lt_of_lt hn) g
  have lower := high inferInstance inferInstance inferInstance a.complexAtlas_smooth
    (Form.locallyKahler_metric hb).isKahler hn g (Form.locallyKahler_metric hg).isKahler
    ψ _ power.raw.psh power.raw f d pos (fun _ => (Real.exp_pos _).le) hi hd raw dens.le σ fin lim
  obtain ⟨v,φ,seq⟩ := power.raw.approximable
  refine ⟨V⁻¹ • σ,power.mixed w ν g seq (lim v φ seq),?_⟩
  rw [b.wedge_probability ν,weightMeasure,withDensity_smul_measure] at lower
  have le := scale_order V⁻¹ lower
  rw [smul_smul,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr b.topMass_pos).ne'
    ENNReal.ofReal_ne_top,one_smul] at le
  simpa only [weightMeasure,d,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
    mul_comm (b.ratio g.val _) (1 - (n:ℝ)⁻¹)] using le

variable {r f u : X → ℝ} {A K B Λ : ℝ}

include w in
/-- Equation (5.17) for a possibly discontinuous bounded potential.
The cases of a zero coefficient and of a curve bypass Dinew. -/
theorem BoundedUnitPower.dominates (power : BoundedUnitPower b ψ m)
    (hb : b.Smooth) (hn : 0 < n) (g : b.SameClass) (hg : g.val.Smooth)
    (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ)
    (high : n ≠ 1 → BoundedDinew b) (hr : AEMeasurable r μ) (hB : 0 ≤ B)
    (dom : weightMeasure μ (fun x => |r x| ^ n) ≤ ENNReal.ofReal (B ^ n) • m) :
    MixedDominates ν g (power.element ν) (Λ ^ (n:ℝ)⁻¹ * B / n) r := by
  rcases hB.eq_or_lt with eq | pos
  · subst B
    rw [zero_pow hn.ne',ENNReal.ofReal_zero,zero_smul] at dom
    rw [mul_zero,zero_div]
    apply MixedDominates.of_zero w ν
    have z : weightMeasure μ (fun x => |r x| ^ n) univ = 0 := bot_unique (dom univ)
    rw [weightMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at z
    filter_upwards [(lintegral_eq_zero_iff' (hr.norm.pow_const n).ennreal_ofReal).mp z] with x hx
    by_contra ne
    exact (ENNReal.ofReal_pos.mpr (pow_pos (abs_pos.mpr ne) n)).ne' hx
  by_cases one : n = 1
  · simp only [one,pow_one] at dom
    rw [one,Nat.cast_one,inv_one,Real.rpow_one,div_one]
    exact MixedDominates.of_curve w ν one pos.le rho m (power.curve w ν one) hr dom
  have dim := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hn.ne',one⟩
  have meas : AEMeasurable (fun x => (|r x| / B) ^ n) μ := (hr.norm.div_const B).pow_const n
  have scaled : weightMeasure μ (fun x => (|r x| / B) ^ n) ≤ m := by
    rw [weightMeasure_div_pow r n pos]
    apply (scale_order _ dom).trans
    rw [smul_smul,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (pow_pos pos n)).ne'
      ENNReal.ofReal_ne_top,one_smul]
  obtain ⟨η,test,lower⟩ := (high one).normalized w ν hb dim hg power meas
    (fun _ => by positivity) scaled
  apply MixedDominates.of_mixed_lower w ν pos.le rho _ hn test hr
  have le := scale_order (ENNReal.ofReal B) lower
  rw [weightMeasure,← withDensity_smul' _ _ ENNReal.ofReal_ne_top] at le
  have dim' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [smul_smul,← ENNReal.ofReal_mul (div_nonneg pos.le dim'.le),div_mul_cancel₀ _ dim'.ne']
  refine le_trans (le_of_eq ?_) le
  unfold weightMeasure
  congr 1
  funext x
  simp only [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul pos.le,
    Real.pow_rpow_inv_natCast (div_nonneg (abs_nonneg _) pos.le) hn.ne',
    ← mul_assoc B, mul_div_cancel₀ _ pos.ne']

include w in
theorem MixedSource.of_bounded_power (hb : b.Smooth) (hn : 0 < n) (hg : g.val.Smooth)
    (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ) (high : n ≠ 1 → BoundedDinew b)
    (ha : 0 ≤ A) (hk : 0 ≤ K) (hB : 0 ≤ B)
    (hr : AEMeasurable r μ) (size : ∀ᵐ x ∂g.val.probability ν,
      |f x| ≤ A + K * Wedge.trace (b.frame g.val x).w + |r x|)
    (power : BoundedUnitPower b ψ m)
    (dom : weightMeasure μ (fun x => |r x| ^ n) ≤ ENNReal.ofReal (B ^ n) • m) :
    MixedSource ν g f (power.element ν) A K (Λ ^ (n:ℝ)⁻¹ / n * B) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hΛ := (Real.exp_pos _).trans_le (rho x)
  rw [div_mul_eq_mul_div]
  exact ⟨ha,hk,by positivity,r,size,power.dominates w ν hb hn g hg rho high hr hB dom⟩

variable {w ν} in
/-- Corollary 1.8(i), bounded branch, with explicit dependence on the
oscillation. The continuous branch also admits the modulus estimates
of `MixedEstimates.modulus` and `MixedEstimates.holder`. -/
theorem MixedEstimates.bounded_power {s : ModulusConstants}
    (e : MixedEstimates w ν g s Λ) (h : ChartSolution ν g u f)
    (hb : b.Smooth) (hn : 0 < n) (hg : g.val.Smooth)
    (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ) (high : n ≠ 1 → BoundedDinew b)
    (ha : 0 ≤ A) (hk : 0 ≤ K) (hB : 0 ≤ B)
    (hr : AEMeasurable r μ) (size : ∀ᵐ x ∂g.val.probability ν,
      |f x| ≤ A + K * Wedge.trace (b.frame g.val x).w + |r x|)
    (power : BoundedUnitPower b ψ m)
    (dom : weightMeasure μ (fun x => |r x| ^ n) ≤ ENNReal.ofReal (B ^ n) • m)
    {l R : ℝ} (ran : ∀ x, l ≤ ψ x ∧ ψ x ≤ R) :
    let D := Λ ^ (n:ℝ)⁻¹ / n * B
    eLpNorm u ∞ μ ≤ ENNReal.ofReal ((1 + s.D) * (Λ * A + (K+D) * s.T + D * (R-l))) := by
  apply e.bounded h (MixedSource.of_bounded_power w ν hb hn hg rho high ha hk hB hr size power dom)
  filter_upwards [power.element_ae ν] with x hx
  rw [hx]
  exact ran x

variable {w ν} in
/-- Joint uniformity in Corollary 1.8(i). The coefficient in front
of the oscillation is allowed to differ from the bounded and trace
coefficients. None of them depends on the auxiliary PSH potential. -/
theorem UniformWeakEstimates.boundedPower (e : UniformWeakEstimates b w ν)
    (hb : b.Smooth) (hn : 0 < n) (high : n ≠ 1 → BoundedDinew b)
    {lo : ℝ} (hl : 0 < lo) (le : lo ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : b.SameClass, g.val.Smooth →
      (∀ x, lo ≤ Real.exp (b.ratio g.val x) ∧ Real.exp (b.ratio g.val x) ≤ Λ) →
      ∀ (u f r ψ : X → ℝ) (m : Measure X) (A K B l R : ℝ),
      ChartSolution ν g u f → 0 ≤ A → 0 ≤ K → 0 ≤ B → AEMeasurable r μ →
      (∀ᵐ x ∂g.val.probability ν, |f x| ≤ A + K * Wedge.trace (b.frame g.val x).w + |r x|) →
      BoundedUnitPower b ψ m →
      weightMeasure μ (fun x => |r x| ^ n) ≤ ENNReal.ofReal (B ^ n) • m →
      (∀ x, l ≤ ψ x ∧ ψ x ≤ R) →
      eLpNorm u ∞ μ ≤ ENNReal.ofReal (C * (A + K + B * (1 + (R-l)))) := by
  obtain ⟨s,est⟩ := e lo Λ hl le
  let d := Λ ^ (n:ℝ)⁻¹ / n
  let M := max (max Λ s.T) (max (d*s.T) d)
  have pos : 0 < Λ := hl.trans_le le
  have hM : 0 < M := pos.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨(1+s.D)*M,mul_pos (add_pos_of_pos_of_nonneg zero_lt_one s.smoothing_nn) hM,
    fun g hg rho u f r ψ m A K B l R sol ha hk hB hr size power dom ran => ?_⟩
  have cap := (est g hg rho).bounded_power sol hb hn hg (fun x => (rho x).2) high
    ha hk hB hr size power dom ran
  refine cap.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc (1+s.D)]
  apply mul_le_mul_of_nonneg_left _ (add_nonneg zero_le_one s.smoothing_nn)
  obtain ⟨x⟩ := ‹Nonempty X›
  have osc := sub_nonneg.mpr ((ran x).1.trans (ran x).2)
  have a1 := mul_le_mul_of_nonneg_right (show Λ ≤ M from
    (le_max_left _ _).trans (le_max_left _ _)) ha
  have a2 := mul_le_mul_of_nonneg_right (show s.T ≤ M from
    (le_max_right _ _).trans (le_max_left _ _)) hk
  have a3 := mul_le_mul_of_nonneg_right (show d*s.T ≤ M from
    (le_max_left _ _).trans (le_max_right _ _)) hB
  have a4 := mul_le_mul_of_nonneg_right (show d ≤ M from
    (le_max_right _ _).trans (le_max_right _ _)) (mul_nonneg hB osc)
  change Λ * A + (K + d*B) * s.T + d*B * (R-l) ≤ _
  linarith only [a1,a2,a3,a4]

end LCMA
