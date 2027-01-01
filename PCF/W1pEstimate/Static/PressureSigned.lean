module

public import Kahler.IntegralGram
public import PCF.W1pEstimate.Static.PressureIntegration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two ordinary pressure fluxes in Cheng–Tian

Equations (4.135)–(4.136) and (4.190)–(4.193), divided by p. All
derivatives and all pairings use the moving metric. D = ΔP, G = |∂U|²,
U = WQ and W = exp(KZ²). The signed contractions uP, zP, uF, pD are
those of (∂U,∂P), (∂Z,∂P), (∂U,∂F), (∂P,∂D), respectively.
In the bounded branch Z = P. In the near branch Z = P − a.

No division by U occurs. In particular U may vanish at critical points
of P. The coefficient B for the density term depends on p alone.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure.Signed
open MeasureTheory Kahler

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p α A B C K S M N δ V : ℝ}
  {U W Q R D Z G F₂ uP zP uF pD ΔF : X → ℝ}

/-- First line of (4.135) or (4.190). -/
def j₁ (μ : Measure X) (p : ℝ) (U W D uP : X → ℝ) : ℝ :=
  2*(p-1) * ∫ x, U x ^ (p-2) * (W x * D x * uP x) ∂μ

/-- Remaining terms, with the signed derivative of the weight intact. -/
def j₂ (μ : Measure X) (p K : ℝ) (U W D Z zP : X → ℝ) : ℝ :=
  2 * testPair μ p U W (fun x => 2*K*Z x*zP x*D x + D x^2)

/-- The right hand side of (4.136), signed and divided by p. -/
def l (μ : Measure X) (p : ℝ) (U uF : X → ℝ) : ℝ :=
  -p * ∫ x, U x ^ (p-1) * uF x ∂μ

variable [TopologicalSpace X]

/-- Green identity for the flux W D ∇P. -/
def pressureFlux (μ : Measure X) (K : ℝ) (U W D Z zP pD uP : X → ℝ) : Prop :=
  Green μ U (fun x => W x * (pD x + (2*K*Z x*zP x*D x + D x^2)))
    (fun x => W x * D x * uP x)

/-- Testing ∇F against Uᵖ. -/
theorem density_parts (hp : 1 ≤ p) (cu : Continuous U) (h : Green μ U ΔF uF) :
    first μ p U ΔF = l μ p U uF := by
  have hd := h (fun t => t ^ p) (fun t => p * t ^ (p-1))
    (fun _ => Real.hasDerivAt_rpow_const (.inr hp))
    (continuous_const.mul (pow_cont cu (sub_nonneg.mpr hp)))
  simpa only [first, l, mul_assoc, integral_const_mul, neg_mul] using hd

variable [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ]

/-- Testing W D ∇P against Uᵖ⁻¹ with a general divergence correction.
The same identity applies when D is the Laplacian of another scalar. -/
theorem weighted_parts {r : X → ℝ} (hp : 2 ≤ p) (cu : Continuous U) (cw : Continuous W)
    (cpd : Continuous pD) (cr : Continuous r)
    (h : Green μ U (fun x => W x * (pD x + r x)) (fun x => W x * D x * uP x)) :
    -2 * testPair μ p U W pD = j₁ μ p U W D uP + 2 * testPair μ p U W r := by
  have c := (pow_cont cu (by linarith : 0 ≤ p-1)).mul cw
  have i₁ : Integrable (fun x => U x ^ (p-1) * W x * pD x) μ := integrable (c.mul cpd)
  have i₂ : Integrable (fun x => U x ^ (p-1) * W x * r x) μ := integrable (c.mul cr)
  have he := h.power cu hp
  simp only [← mul_assoc (U _ ^ (p-1)), mul_add (U _ ^ (p-1)*_) (pD _)] at he
  rw [integral_add i₁ i₂] at he
  unfold j₁ testPair
  linarith only [he]

/-- Testing W D ∇P against Uᵖ⁻¹. This gives both (4.135) and (4.190). -/
theorem pressure_parts (hp : 2 ≤ p) (cu : Continuous U) (cw : Continuous W)
    (cd : Continuous D) (cz : Continuous Z) (czp : Continuous zP) (cpd : Continuous pD)
    (h : pressureFlux μ K U W D Z zP pD uP) :
    -2 * testPair μ p U W pD = j₁ μ p U W D uP + j₂ μ p K U W D Z zP :=
  weighted_parts hp cu cw cpd ((((continuous_const.mul cz).mul czp).mul cd).add (cd.pow 2)) h

/-- The positive mixed contraction m = Q ΔF − Hess(F)(∂P,∂P)
appears with the opposite sign after negating the Bochner remainder.
Leave it unevaluated for the separate mixed cofactor argument. -/
theorem decomposition {m : X → ℝ} (s : Stokes μ p α C U W Q R)
    (hp : 2 ≤ p) (cd : Continuous D) (cz : Continuous Z) (czp : Continuous zP)
    (cpd : Continuous pD) (cf : Continuous ΔF) (cm : Continuous m)
    (hs : ∀ x, s.J x = 2*pD x - Q x * ΔF x + m x)
    (hP : pressureFlux μ K U W D Z zP pD uP) (hF : Green μ U ΔF uF) :
    s.remainder = j₁ μ p U W D uP + j₂ μ p K U W D Z zP + l μ p U uF -
      testPair μ p U W m := by
  rw [← pressure_parts hp s.cu s.cw cd cz czp cpd hP, ← density_parts (by linarith) s.cu hF]
  have c := (pow_cont s.cu (by linarith : 0 ≤ p-1)).mul s.cw
  have i₁ : Integrable (fun x => U x ^ (p-1) * W x * pD x) μ := integrable (c.mul cpd)
  have i₂ : Integrable (fun x => U x ^ p * ΔF x) μ :=
    integrable ((pow_cont s.cu (by linarith : 0 ≤ p)).mul cf)
  have i₃ : Integrable (fun x => U x ^ (p-1) * W x * m x) μ := integrable (c.mul cm)
  have h (x : X) :
      U x ^ (p-1) * W x * s.J x = 2*(U x ^ (p-1) * W x * pD x) - U x ^ p * ΔF x +
        U x ^ (p-1) * W x * m x := by
    have he : U x ^ p = U x ^ (p-1) * (W x * Q x) := by
      rw [← s.weight, ← Real.rpow_add_one' (s.hu x) (by linarith : p-1+1 ≠ 0), sub_add_cancel]
    rw [hs, he]
    ring
  unfold Stokes.remainder testPair first
  simp only [h]
  have ih : Integrable (fun x => 2*(U x ^ (p-1) * W x * pD x) - U x ^ p * ΔF x) μ :=
    (i₁.const_mul 2).sub i₂
  rw [integral_add ih i₃, integral_sub (i₁.const_mul 2) i₂, integral_const_mul]
  ring

/-- A signed integral against the Dirichlet energy. The condition
a² c ≤ (p−1)b supplies the complete conversion of coefficients.
In particular the gradient energy may vanish. -/
theorem dirichlet_gram {z v : X → ℝ} {a b c : ℝ}
    (s : Stokes μ p α C U W Q R) (hp : 2 ≤ p)
    (cg : Continuous G) (hg : ∀ x, 0 ≤ G x) (green : Green μ U (fun x => W x * s.L x) G)
    (cz : Continuous z) (cv : Continuous v) (hv : ∀ x, 0 ≤ v x)
    (hc : 0 ≤ c) (cost : a^2*c ≤ (p-1)*b)
    (hz : ∀ x, z x ^ 2 ≤ U x ^ (p-2) * G x * (c * v x)) :
    (a * ∫ x, z x ∂μ)^2 ≤ s.grad * (b * ∫ x, v x ∂μ) := by
  have iG : Integrable (fun x => U x ^ (p-2) * G x) μ :=
    integrable ((pow_cont s.cu (sub_nonneg.mpr hp)).mul cg)
  have hG (x : X) := mul_nonneg (Real.rpow_nonneg (s.hu x) (p-2)) (hg x)
  have h := integral_gram iG ((integrable cv).const_mul c) (integrable cz) hG
    (fun x => mul_nonneg hc (hv x)) hz
  unfold Stokes.grad
  rw [testPair_eq hp s.cu green, mul_pow]
  rw [integral_const_mul] at h
  have h₀ := mul_nonneg (integral_nonneg (μ := μ) hG) (integral_nonneg (μ := μ) hv)
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a), mul_le_mul_of_nonneg_right cost h₀]

/-- (4.138), (4.191). Only the Laplacian cost N and p enter A here. -/
theorem j₁_sq (s : Stokes μ p α C U W Q R) (hp : 2 ≤ p)
    (cg : Continuous G) (hg : ∀ x, 0 ≤ G x) (green : Green μ U (fun x => W x * s.L x) G)
    (cd : Continuous D) (cup : Continuous uP)
    (hd : ∀ x, |D x| ≤ N * R x) (hup : ∀ x, uP x ^ 2 ≤ G x * Q x)
    (cost : 32*(p-1)*N^2 ≤ A) :
    (j₁ μ p U W D uP)^2 ≤ s.grad * (A/8 * second μ p U W R) := by
  have c₁ := pow_cont s.cu (by linarith : 0 ≤ p-1)
  have c₂ := pow_cont s.cu (sub_nonneg.mpr hp)
  refine dirichlet_gram (c := N^2) s hp cg hg green
    (c₂.mul ((s.cw.mul cd).mul cup)) ((c₁.mul s.cw).mul (s.cr.pow 2))
    (fun x => mul_nonneg (mul_nonneg (Real.rpow_nonneg (s.hu x) _) (s.hw x)) (sq_nonneg _))
    (sq_nonneg _) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left cost (by linarith : 0 ≤ p-1)]
  intro x
  have hd₂ : D x ^ 2 ≤ (N*R x)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hd x) 2
  have he : U x ^ (p-1) = U x ^ (p-2) * (W x * Q x) := by
    rw [← s.weight, ← Real.rpow_add_one' (s.hu x) (by linarith : p-2+1 ≠ 0),
      show p-2+1 = p-1 by ring]
  rw [mul_pow, mul_pow, mul_pow, he]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hd₂ (sq_nonneg _)) (hup x)
      (sq_nonneg _) (by positivity)) (sq_nonneg _)).trans ?_
  exact le_of_eq (by ring)

/-- (4.136) and the bound needed for (4.142). Here B can be fixed
before K, the approximation tolerance, and the smoothing radius. -/
theorem l_sq (s : Stokes μ p α C U W Q R) (hp : 2 ≤ p)
    (cg : Continuous G) (hg : ∀ x, 0 ≤ G x) (green : Green μ U (fun x => W x * s.L x) G)
    (cf : Continuous F₂) (hf : ∀ x, 0 ≤ F₂ x)
    (cuf : Continuous uF) (huf : ∀ x, uF x ^ 2 ≤ G x * F₂ x)
    (cost : 4*p^2 ≤ (p-1)*B) :
    (l μ p U uF)^2 ≤ s.grad * (B/4 * first μ p U F₂) := by
  have c₁ := pow_cont s.cu (by linarith : 0 ≤ p-1)
  have c₀ := pow_cont s.cu (by linarith : 0 ≤ p)
  refine dirichlet_gram (c := 1) s hp cg hg green (c₁.mul cuf) (c₀.mul cf)
    (fun x => mul_nonneg (Real.rpow_nonneg (s.hu x) _) (hf x)) zero_le_one
    (by linarith only [cost]) ?_
  intro x
  have he : (U x ^ (p-1))^2 = U x ^ (p-2) * U x ^ p := by
    have h₀ : U x ^ p = U x ^ (p-1) * U x := by
      rw [← Real.rpow_add_one' (s.hu x) (by linarith : p-1+1 ≠ 0), sub_add_cancel]
    have h₁ : U x ^ (p-1) = U x ^ (p-2) * U x := by
      rw [← Real.rpow_add_one' (s.hu x) (by linarith : p-2+1 ≠ 0),
        show p-2+1 = p-1 by ring]
    rw [h₀, h₁]
    ring
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (huf x) (sq_nonneg _)).trans
    (le_of_eq (by rw [he]; ring))

/-- A unified pointwise estimate of the last two terms in (4.135)
and (4.190). Large derivatives of a only enter the R² term. -/
theorem weight_lap_bound {z d q r t a b c₁ c₂ : ℝ} (hk : 0 ≤ K)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hz : |z| ≤ S) (hd : |d| ≤ N*r)
    (ht : |t| ≤ a*q + b*r)
    (cost₁ : 4*K*S*N*a ≤ c₁) (cost₂ : 4*K*S*N*b + 2*N^2 ≤ c₂) :
    2*(2*K*z*t*d + d^2) ≤ c₁*(q*r) + c₂*r^2 := by
  have hs := (abs_nonneg _).trans hz
  have h₁ : z*t*d ≤ S*(a*q + b*r)*(N*r) := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hz ht (abs_nonneg _) hs) hd (abs_nonneg _)
      (mul_nonneg hs ((abs_nonneg _).trans ht))
  have h₂ : d^2 ≤ (N*r)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hd 2
  linarith only [mul_le_mul_of_nonneg_left h₁ hk, h₂,
    mul_le_mul_of_nonneg_right cost₁ (mul_nonneg hq hr),
    mul_le_mul_of_nonneg_right cost₂ (sq_nonneg r)]

theorem j₂_le {a b c₁ c₂ : ℝ} (s : Stokes μ p α C U W Q R) (hp : 1 < p) (hk : 0 ≤ K)
    (cd : Continuous D) (cz : Continuous Z) (czp : Continuous zP)
    (hz : ∀ x, |Z x| ≤ S) (hd : ∀ x, |D x| ≤ N*R x)
    (ht : ∀ x, |zP x| ≤ a*Q x + b*R x)
    (cost₁ : 4*K*S*N*a ≤ c₁) (cost₂ : 4*K*S*N*b + 2*N^2 ≤ c₂) :
    j₂ μ p K U W D Z zP ≤ c₁ * first μ p U R + c₂ * second μ p U W R := by
  have c := (pow_cont s.cu (sub_nonneg.mpr hp.le)).mul s.cw
  have i₀ : Integrable (fun x => U x ^ (p-1) * W x * (2*K*Z x*zP x*D x + D x^2)) μ :=
    integrable (c.mul ((((continuous_const.mul cz).mul czp).mul cd).add (cd.pow 2)))
  have i₁ : Integrable (fun x => U x ^ p * R x) μ :=
    integrable ((pow_cont s.cu (zero_le_one.trans hp.le)).mul s.cr)
  have i₂ : Integrable (fun x => U x ^ (p-1) * W x * R x^2) μ :=
    integrable (c.mul (s.cr.pow 2))
  have h := integral_mono (i₀.const_mul 2) ((i₁.const_mul c₁).add (i₂.const_mul c₂))
  rw [integral_const_mul, integral_add' (i₁.const_mul c₁) (i₂.const_mul c₂),
    integral_const_mul, integral_const_mul] at h
  apply h
  intro x
  have h₀ := weight_lap_bound hk (s.hq x) (s.hr x) (hz x) (hd x) (ht x) cost₁ cost₂
  have he : U x ^ p = U x ^ (p-1) * (W x * Q x) := by
    rw [← s.weight, ← Real.rpow_add_one' (s.hu x) (by linarith : p-1+1 ≠ 0), sub_add_cancel]
  simp only [Pi.add_apply, he]
  linarith only [mul_le_mul_of_nonneg_left h₀
    (mul_nonneg (Real.rpow_nonneg (s.hu x) (p-1)) (s.hw x))]

/-- (4.139)–(4.140). Here Q − zP is the pairing with ∂a, and M R
bounds |∂a|². Multiplication by |ΔP| costs another factor of R. -/
theorem j₂_near (s : Stokes μ p α C U W Q R) (hp : 2 ≤ p)
    (hk : 0 ≤ K) (_hN : 0 ≤ N) (hM : 0 ≤ M)
    (cd : Continuous D) (cz : Continuous Z) (czp : Continuous zP)
    (hz : ∀ x, |Z x| ≤ S) (hd : ∀ x, |D x| ≤ N*R x)
    (hpair : ∀ x, (Q x - zP x)^2 ≤ Q x * (M*R x))
    (cost₁ : 6*K*S*N ≤ A) (cost₂ : 4*K*S*M*N + 4*N^2 ≤ A) :
    j₂ μ p K U W D Z zP ≤ A * first μ p U R + A/2 * second μ p U W R := by
  refine j₂_le (a := 3/2) (b := M/2) s (by linarith) hk cd cz czp hz hd ?_
    (by linarith only [cost₁]) (by linarith only [cost₂])
  intro x
  have h := complete (a := -|Q x - zP x|) (s.hq x) (mul_nonneg hM (s.hr x))
    (by simpa using hpair x)
  have hb := abs_sub (Q x) (Q x - zP x)
  rw [sub_sub_cancel, abs_of_nonneg (s.hq x)] at hb
  linarith only [h, hb]

/-- (4.192)–(4.193). When Z = P, zP = Q exactly. In particular, A
can be chosen before δ and the pressure bound V. -/
theorem j₂_bounded (s : Stokes μ p α C U W Q R) (hp : 2 ≤ p)
    (hδ : 0 ≤ δ) (hV : 0 ≤ V) (_hN : 0 ≤ N) (cd : Continuous D) (cz : Continuous Z)
    (hz : ∀ x, |Z x| ≤ V) (hd : ∀ x, |D x| ≤ N*R x)
    (cost₁ : 4*N ≤ A) (cost₂ : 4*N^2 ≤ A) :
    j₂ μ p δ U W D Z Q ≤ A*(δ*V) * first μ p U R + A/2 * second μ p U W R := by
  refine j₂_le (a := 1) (b := 0) s (by linarith) hδ cd cz s.cq hz hd
    (fun x => by simp [abs_of_nonneg (s.hq x)]) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right cost₁ (mul_nonneg hδ hV)]
  · linarith only [cost₂]

end PCF.ContinuationEstimates.Static.Pressure.Signed
