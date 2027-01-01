module

public import PCF.CkAlphaEstimate.HigherChart
public import Kahler.Parabolic.HessianTimeInterpolation
import Mathlib.Tactic.Linarith

/-! # The local parabolic–elliptic system for the bootstrap

On a chart write u = ψ + φ for the total potential and
p = −P_CZ − log det(∂∂̄ψ) for the signed local pressure. Then
∂ₜu = log det(∂∂̄u) + p + c(t) and Δᵤp = R̄. In these variables
the difference quotient has just one inhomogeneous term.

The elliptic and parabolic interior estimates below are inputs. They
are stated for linear equations, with coefficients parametrized by
one or two positive Hessians. The two potentials in the parabolic
estimate are independent of the unknown and of one another.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory.Higher
open Kahler Spatial MatrixCalculus Metric Set Filter
open scoped Topology ComplexOrder Matrix.Norms.Operator

variable {n : ℕ}

abbrev Point (n : ℕ) := Fin n → ℂ
abbrev Form (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Scalar (n : ℕ) := Point n → ℝ

def metric (u : Scalar n) := hess ComplexCoordinates.X ComplexCoordinates.Y u

def applyForm (A : Form n) (u : Scalar n) :=
  principal ComplexCoordinates.X ComplexCoordinates.Y A u

structure Range (n : ℕ) where
  lo : Form n
  hi : Form n
  lo_pos : lo.PosDef
  hi_pos : hi.PosDef

structure Slice (R : Range n) (U : Set (Point n)) (u : Scalar n) : Prop where
  reg : ∀ x ∈ U, ContDiffAt ℝ 2 u x
  pos : ∀ x ∈ U, (metric u x).PosDef
  lower : ∀ x ∈ U, (metric u x - R.lo).PosSemidef
  upper : ∀ x ∈ U, (R.hi - metric u x).PosSemidef

/-- Spatial data shared by the two trace estimates. No derivative with
respect to the parameter or pressure equation is part of these data. -/
structure SpatialFamily (R : Range n) (U : Set (Point n)) (I : Set ℝ)
    (u p : ℝ → Scalar n) : Prop where
  slice : ∀ t ∈ I, Slice R U (u t)
  continuous : ContinuousOn (Function.uncurry u) (I ×ˢ U)
  coefficients : ContinuousOn (Function.uncurry fun t => metric (u t)) (I ×ˢ U)
  source : ContinuousOn (Function.uncurry p) (I ×ˢ U)

/-- The time equation permits any spatially constant offset. Its secants
do not require a spatial derivative or a gauge for the source. -/
structure Evolution (R : Range n) (U : Set (Point n)) (I : Set ℝ)
    (u p : ℝ → Scalar n) : Prop extends SpatialFamily R U I u p where
  time : ∀ t ∈ I, ∃ c : ℝ, ∀ x ∈ U, HasDerivAt (fun r => u r x)
    (Real.log (metric (u t) x).det.re + p t x + c) t

/-- The classical local system used for the higher-order bootstrap. -/
structure Classical (R : Range n) (U : Set (Point n)) (I : Set ℝ) (m : ℝ)
    (u p : ℝ → Scalar n) : Prop extends Evolution R U I u p where
  pressure : ∀ t ∈ I, ∀ x ∈ U, ContDiffAt ℝ 2 (p t) x
  poisson : ∀ t ∈ I, ∀ x ∈ U, applyForm (metric (u t) x)⁻¹ (p t) x = m

/-- Interior elliptic estimate for a scalar equation with constant
right-hand side. The zeroth order bound fixes the additive freedom. -/
def Elliptic (n : ℕ) (α : ℝ) : Prop :=
  ∀ (R : Range n) (k : ℕ) (K D m r R₀ : ℝ), 0 < r → r < R₀ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u p : Scalar n,
      Slice R (ball 0 R₀) u → Bound α (ball 0 R₀) K (k+2) u →
      (∀ x ∈ ball 0 R₀, ContDiffAt ℝ 2 p x) →
      (∀ x ∈ ball 0 R₀, |p x| ≤ D) →
      (∀ x ∈ ball 0 R₀, applyForm (metric u x)⁻¹ p x = m) →
      Bound α (ball 0 r) C (k+1) p

def average (a b : Scalar n) (x : Point n) := meanInverse (metric a x) (metric b x)

/-- Spatial Schauder estimate on a shorter cylinder. The time interval
is open, with no demand for a uniform bound on time derivatives of the
coefficients. The dependence on the largest allowed duration is explicit. -/
def Parabolic (n : ℕ) (α : ℝ) : Prop :=
  ∀ (R : Range n) (k : ℕ) (K D r R₀ L ε : ℝ), 0 < r → r < R₀ → 0 < L → 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s T : ℝ, T - s ≤ L →
    let U : Set (Point n) := ball 0 R₀
    let I := Ioo s T
    ∀ a b w f : ℝ → Scalar n,
      (∀ t ∈ I, Slice R U (a t) ∧ Slice R U (b t)) →
      (∀ t ∈ I, Bound α U K (k+2) (a t) ∧ Bound α U K (k+2) (b t)) →
      ContinuousOn (Function.uncurry fun t => metric (a t)) (I ×ˢ U) →
      ContinuousOn (Function.uncurry fun t => metric (b t)) (I ×ˢ U) →
      (∀ t ∈ I, ∀ x ∈ U, (average (a t) (b t) x - R.hi⁻¹).PosSemidef ∧
        (R.lo⁻¹ - average (a t) (b t) x).PosSemidef) →
      ContinuousOn (Function.uncurry w) (I ×ˢ U) →
      (∀ t ∈ I, ∀ x ∈ U, ContDiffAt ℝ 2 (w t) x) →
      (∀ t ∈ I, ∀ x ∈ U, |w t x| ≤ K) →
      ContinuousOn (Function.uncurry f) (I ×ˢ U) →
      (∀ t ∈ I, Bound α U D k (f t)) →
      (∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun z => w z x)
        (applyForm (average (a t) (b t) x) (w t) x + f t x) t) →
      ∀ t ∈ Ico (s+ε) T, Bound α (ball 0 r) C (k+2) (w t)

variable {R : Range n} {U V : Set (Point n)} {I : Set ℝ} {m α K ρ : ℝ}
  {u p : ℝ → Scalar n} {a b : Scalar n} {x v : Point n} {t : ℝ}

theorem Slice.mono (h : Slice R U a) (sub : V ⊆ U) : Slice R V a :=
  ⟨fun _ hx => h.reg _ (sub hx), fun _ hx => h.pos _ (sub hx),
    fun _ hx => h.lower _ (sub hx), fun _ hx => h.upper _ (sub hx)⟩

theorem Slice.shift (h : Slice R U a) (d : Point n)
    (maps : ∀ x ∈ V, x + d ∈ U) : Slice R V (fun x => a (x+d)) := by
  have e (x : Point n) : metric (fun y => a (y+d)) x = metric a (x+d) :=
    hess_shift _ _ _ _ _
  refine ⟨fun x hx => (h.reg _ (maps x hx)).comp x
    (contDiffAt_id.add contDiffAt_const), ?_, ?_, ?_⟩
  · intro x hx; rw [e]; exact h.pos _ (maps x hx)
  · intro x hx; rw [e]; exact h.lower _ (maps x hx)
  · intro x hx; rw [e]; exact h.upper _ (maps x hx)

theorem average_bounds (ha : Slice R U a) (hb : Slice R U b) (hx : x ∈ U) :
    (average a b x - R.hi⁻¹).PosSemidef ∧ (R.lo⁻¹ - average a b x).PosSemidef :=
  ⟨meanInverse_lower (ha.pos _ hx) (hb.pos _ hx) R.hi_pos (ha.upper _ hx) (hb.upper _ hx),
   meanInverse_upper (ha.pos _ hx) (hb.pos _ hx) R.lo_pos (ha.lower _ hx) (hb.lower _ hx)⟩

theorem Evolution.secant (h : Evolution R U I u p) (ht : t ∈ I)
    (hx : x ∈ U) (hy : x + ρ • v ∈ U) :
    HasDerivAt (fun s => quotient (u s) v ρ x)
      (applyForm (average (u t) (fun y => u t (y + ρ • v)) x) (quotient (u t) v ρ) x +
        quotient (p t) v ρ x) t := by
  obtain ⟨_, d⟩ := h.time t ht
  have s := h.slice t ht
  have e : metric (fun y => u t (y + ρ • v)) x = metric (u t) (x + ρ • v) :=
    hess_shift _ _ _ _ _
  unfold applyForm average principal
  rw [e, hess_quotient _ _ (s.reg _ hx) (s.reg _ hy), Matrix.mul_smul, Matrix.trace_smul,
    Complex.smul_re, smul_eq_mul]
  change HasDerivAt _ (ρ⁻¹ * (meanInverse _ _ *
    (metric (u t) (x + ρ • v) - metric (u t) x)).trace.re + _) t
  rw [← log_det_secant_real (s.pos _ hx) (s.pos _ hy)]
  convert ((d _ hy).sub (d _ hx)).const_mul ρ⁻¹ using 1
  · rfl
  simp only [quotient, add_sub_add_right_eq_sub, add_sub_add_comm, mul_add]

/-- Optional time interpolation for the usual parabolic Hölder
formulation. The spatial bootstrap below works without this input.
No estimate on the offset in the time equation is used. -/
theorem Classical.mixed_time (h : Classical R U I m u p) (op : IsOpen U)
    {s L : ℝ} {w : Point n} (ha : 0 < α) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hst : s < t) (sub : Icc s t ⊆ I) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (room : ∀ y, ‖y-x‖ ≤ 2*Real.sqrt (t-s) → y ∈ U)
    (hs : Bound α U K 2 (u s)) (ht : Bound α U K 2 (u t))
    (holder : ∀ a ∈ Ioo s t, ∀ y ∈ U, ∀ z ∈ U,
      |(Real.log (metric (u a) y).det.re + p a y) -
        (Real.log (metric (u a) z).det.re + p a z)| ≤ L * ‖y-z‖ ^ α) :
    |mixed (u t) w v x - mixed (u s) w v x| ≤ (4*K + 2*L) * (t-s) ^ (α/2) := by
  choose! c vel using h.time
  refine mixed_time_holder (p := fun a y => Real.log (metric (u a) y).det.re + p a y + c a)
    op ha hk hl hst hv hw room hs ht (fun a hy => vel a (sub hy)) ?_
  intro a ha y hy z hz
  rw [add_sub_add_right_eq_sub]
  exact holder a ha y hy z hz

end PCF.ParabolicTheory.Higher
