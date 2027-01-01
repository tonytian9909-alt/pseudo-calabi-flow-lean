module

public import PCF.W1pEstimate.Evolution.PressureData
public import Kahler.Sobolev.Sobolev
import Mathlib.Tactic.Linarith

/-! # Interior Sobolev estimates from pressure approximation

Cheng–Tian §4.1 up to the finite W¹ᵠ estimate.

The time interval can be translated. The only high moments in the data
are inside the tested differential identities. In particular neither
(4.84), (4.121) nor (4.147) is a field.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] [MetricSpace X]

/-- The two remaining potential tests are independent of the
construction of the pressure and density gradient tests. -/
def PotentialInput (b : Parameters) (k : Costs) (w : ℝ → ℝ) (r s L : ℝ)
    (a : ℝ → Slice X) (P u : ℝ → X → ℝ) : Prop :=
  ∃ N v, Potential.GradientTests b.grad (fun t => (a t).μ) N v b.n b.order
      (b.allowance + w r) r b.V s L ∧
    ∀ t ∈ Ioo s (s+L), ∀ f : X → ℝ, Continuous f →
      (∀ x y, |f x - f y| ≤ w (dist x y)) → (∀ x, |P t x - f x| < b.allowance) →
      ∃ d, HasDerivAt (fun j => moment (a j).μ b.order (u j)) d t ∧
        Nonempty (Potential.LaplacianBalance b.lap k.lap b.order (b.allowance + w r) r k.C
          (moment (a t).μ b.order (u t)) (moment (a t).μ (b.order + b.n⁻¹) (u t)) (N t) d)

/-- a.g and a.Q are squared gradient lengths. u is the positive weighted
trace used for the Laplacian estimate. The Laplacian test must be supplied
for continuous approximants, exactly as in Definition 4.3. -/
structure Tests (b : Parameters) (k : Costs) (w : ℝ → ℝ) (r s L : ℝ)
    (a : ℝ → Slice X) (P u : ℝ → X → ℝ) : Prop where
  window : Potential.Window (fun t => (a t).μ) u s L b.order b.V
  comparison : ∀ t ∈ Ioo s (s+L), ∀ x, (a t).R x ≤ k.M * (u t x ^ b.n + 1)
  potential : PotentialInput b k w r s L a P u
  continuousP : ∀ t ∈ Ioo s (s+L), Continuous (P t)
  mollify : ∀ t ∈ Ioo s (s+L), Static.Pressure.MollifiedTest (a t).μ b.p b.K b.D k.trace
    b.density w r (P t) (a t).Q (a t).R (a t).g
  time : ContinuousOn (fun t => (a t).energy b.p b.δ) (Ico s (s+L))
  flow : ∀ t ∈ Ioo s (s+L), ∃ d, HasDerivAt (fun j => (a j).energy b.p b.δ) d t ∧
    Nonempty (FlowTest b (a t) d)

namespace Costs
variable (k : Costs) (b : Parameters) (w : ℝ → ℝ) (r : ℝ)

def traceBound (L : ℝ) : ℝ :=
  let loss := b.lap.loss b.order (b.allowance + w r) r
  let D := b.grad.bound b.n b.order r b.V L
  (2*k.M)^(b.p+1) * (Potential.laplacianBound b.n b.order loss k.C b.V L D k.lap + L^b.γ * b.V)

def gradientBound (L : ℝ) : ℝ :=
  max (slopeBound b.B b.p b.δ b.C b.K (k.A₀ b) 0 b.V (k.traceBound b w r L) b.γ L) 0 * L

def interior (L ε q : ℝ) : ℝ :=
  (b.V*b.B^q)^q⁻¹ + (b.V + k.gradientBound b w r L / ε^b.γ)^q⁻¹

end Costs

variable [CompactSpace X] [BorelSpace X] {b : Parameters} {k : Costs}
  {w : ℝ → ℝ} {r s L ε q : ℝ} {a : ℝ → Slice X} {P u : ℝ → X → ℝ}

theorem Parameters.γ_pos (b : Parameters) : 0 < b.γ :=
  (show 0 < b.p+1 by linarith [b.p_pos]).trans_le
    (exponent_large b.dimension b.p_pos.le)

namespace Tests
variable (h : Tests b k w r s L a P u)
include h

/-- Combine the Laplacian balance with (4.170) directly in the moving
volume, so the two changes of volume in (4.110) and (4.171) cancel. -/
theorem trace_bound (hw : Modulus w) (hr : 0 < r) (hw' : w r ≤ b.allowance)
    (near : ∀ t ∈ Ioo s (s+L), Near w b.allowance (P t)) :
    ∀ t ∈ Ioo s (s+L), (t-s)^b.γ * moment (a t).μ (b.p+1) (a t).R ≤ k.traceBound b w r L := by
  have hn : 0 < b.n := zero_lt_one.trans_le b.dimension
  obtain ⟨N, v, grad, lap⟩ := h.potential
  obtain ⟨hsmall, hD, hQ⟩ := b.small (hw.nonneg r hr.le) hw'
  have hnabla := grad.estimate hn b.order_large hr b.volume b.grad_order hsmall.le hD
  have hl := h.window.laplacian (k := k.lap) (r := r) hn b.order_two k.constant
    hQ hnabla (by
      intro t ht
      obtain ⟨f, cf, mf, ef⟩ := near t ht
      exact lap t ht f cf mf ef)
  intro t ht
  have ht' := sub_nonneg.mpr ht.1.le
  have hp := (a t).trace_moment b.p_pos.le hn.le k.M_nonneg (h.window.spatial t ht)
    (h.window.nonneg t ht) (h.comparison t ht)
  refine (mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg ht' _)).trans ?_
  rw [mul_left_comm, mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (hl t ht)
    (mul_le_mul (Real.rpow_le_rpow ht' (by linarith [ht.2] : t-s ≤ L) b.γ_pos.le)
      (h.window.volume t ht) measureReal_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _)))
    (Real.rpow_nonneg (mul_nonneg (by norm_num) k.M_nonneg) _)

/-- The moment at exponent 2p for the moving gradient length. -/
theorem gradient_bound (hw : Modulus w) (hr : 0 < r) (hw' : w r ≤ b.allowance)
    (hf : ∀ t ∈ Ioo s (s+L), ∀ x, |(a t).F x| ≤ b.B)
    (near : ∀ t ∈ Ioo s (s+L), Near w b.allowance (P t)) :
    ∀ t ∈ Ioo s (s+L), (t-s)^b.γ * moment (a t).μ b.p (a t).g ≤ k.gradientBound b w r L := by
  refine weighted a b.good (exponent_large b.dimension b.p_pos.le) b.C_nonneg
    b.A_nonneg (le_refl b.K) (k.A₀_nonneg b) (le_refl 0) h.window.volume hf
    (fun t ht => static_of_near (k := k) hw hr hw' (h.continuousP t ht) (near t ht)
      (h.mollify t ht)) (h.trace_bound hw hr hw' near) h.time ?_
  intro t ht
  obtain ⟨d, hder, ⟨data⟩⟩ := h.flow t ht
  exact ⟨d, hder, data.evolution (hf t ht)⟩

/-- Theorem 4.3, including the zeroth order term and the passage to any
lower finite exponent. g is the corresponding unsquared gradient length. -/
theorem sobolev (hw : Modulus w) (hr : 0 < r) (hw' : w r ≤ b.allowance)
    (hf : ∀ t ∈ Ioo s (s+L), ∀ x, |(a t).F x| ≤ b.B)
    (near : ∀ t ∈ Ioo s (s+L), Near w b.allowance (P t))
    (he : 0 < ε) (hq : 0 < q) (hp : q ≤ 2*b.p)
    (t : ℝ) (ht : t ∈ Ico (s+ε) (s+L)) {g : X → ℝ}
    (cg : Continuous g) (hg : ∀ x, 0 ≤ g x) (eq : (a t).g = fun x => g x ^ 2) :
    Kahler.sobolev (a t).μ q (a t).F g ≤ k.interior b w r L ε q := by
  have ht' : t ∈ Ioo s (s+L) := ⟨(lt_add_of_pos_right _ he).trans_le ht.1, ht.2⟩
  have hv := h.window.volume t ht'
  have hgrad := h.gradient_bound hw hr hw' hf near t ht'
  rw [eq, Kahler.moment_sq hg] at hgrad
  have hm := moment_nonneg (a t).μ (2*b.p) hg
  have hb : moment (a t).μ (2*b.p) g ≤ k.gradientBound b w r L / ε^b.γ := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos he _), mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow he.le (by linarith [ht.1] : ε ≤ t-s) b.γ_pos.le) hm).trans hgrad
  exact Kahler.sobolev_le hq b.nonneg (a t).contF (hf t ht') hv
    (Real.rpow_le_rpow (moment_nonneg _ _ hg)
      ((moment_lower hq.le hp cg hg).trans (add_le_add hv hb)) (inv_nonneg.mpr hq.le))

end Tests

/-- The exponent can first be taken as large as required by the geometric
tests, even if the target q is small. Then K and the common tolerance can
be fixed before looking at the modulus. -/
theorem choose_exponent (B q lower : ℝ) :
    ∃ p δ : ℝ, lower < p ∧ 2 ≤ p ∧ q ≤ 2*p ∧ Good B p δ := by
  obtain ⟨δ, p, h, hg⟩ := exists_good B (max lower (max 2 (q/2)))
  obtain ⟨ha, hb⟩ := max_lt_iff.mp h
  obtain ⟨hc, hd⟩ := max_lt_iff.mp hb
  exact ⟨p, δ, ha, hc.le, by linarith, hg⟩

/-- Also satisfy the order condition of (4.46), with the gradient
weight δ₁ chosen independently of the later Laplacian weight. -/
theorem choose_for_gradient (B q : ℝ) {n δ₁ : ℝ} (hn : 1 ≤ n) (hd : 0 < δ₁) :
    ∃ p δ : ℝ, 2 ≤ p ∧ q ≤ 2*p ∧ Good B p δ ∧
      1/(2*(n*(p+1)-1)) ≤ δ₁/2 := by
  obtain ⟨p, δ, h, hp, hq, good⟩ := choose_exponent B q δ₁⁻¹
  have h₁ : p+1 ≤ n*(p+1) := le_mul_of_one_le_left (by linarith) hn
  have h₂ : 1 < (n*(p+1)-1)*δ₁ := (div_lt_iff₀ hd).mp (by
    rw [one_div]
    linarith)
  exact ⟨p, δ, hp, hq, good, (div_le_iff₀ (by linarith : 0 < 2*(n*(p+1)-1))).mpr
    (by linarith only [h₂])⟩

/-- Theorem 4.3 in the order of Definition 4.3. A common threshold is
specified by b, then one fixes the radius and the costs, then the data
on the window. Neither the threshold nor the bound depends on the
initial gradient. For a bound on long intervals use translated windows. -/
theorem sobolev_of_pressure_approximation (b : Parameters) (hq : 1 < q) (hp : q ≤ 2*b.p)
    (hw : Modulus w) {ρ : ℝ} (hρ : 0 < ρ) (he : 0 < ε) :
    ∃ r ∈ Ioo 0 ρ, ∀ k : Costs, ∀ L : ℝ, ∃ D : ℝ, ∀ s : ℝ, ∀ a : ℝ → Slice X,
      ∀ P u g : ℝ → X → ℝ, Tests b k w r s L a P u →
      (∀ t ∈ Ico s (s+L), ∀ x, |(a t).F x| ≤ b.B) →
      (∀ t ∈ Ico s (s+L), Near w b.allowance (P t)) →
      (∀ t ∈ Ioo s (s+L), Continuous (g t) ∧ (∀ x, 0 ≤ g t x) ∧
        (a t).g = fun x => g t x ^ 2) →
      ∀ t ∈ Ico (s+ε) (s+L), Kahler.sobolev (a t).μ q (a t).F (g t) ≤ D := by
  obtain ⟨r, hr, hs⟩ := b.radius hw hρ
  refine ⟨r, hr, fun k L => ⟨k.interior b w r L ε q, ?_⟩⟩
  intro s a P u g test hf near grad t ht
  have ht' : t ∈ Ioo s (s+L) := ⟨(lt_add_of_pos_right _ he).trans_le ht.1, ht.2⟩
  obtain ⟨cg, hg, eq⟩ := grad t ht'
  exact test.sobolev hw hr.1 hs (fun j hj => hf j ⟨hj.1.le, hj.2⟩)
    (fun j hj => near j ⟨hj.1.le, hj.2⟩) he (zero_lt_one.trans hq) hp t ht cg hg eq

end PCF.ContinuationEstimates.Pressure
