module

public import PCF.W1pEstimate.Static.PressureMixedParts
public import PCF.W1pEstimate.Static.PressureCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two pressure tests from the same four Green identities

All four identities use the same measure, observable U, and metric.
Neither p nor any estimate is part of a Green identity. In particular
one may test the very same data at all real p ≥ 2.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure
open MeasureTheory Kahler Signed

/-- Scalar observables on one time slice. The letters match the
integrands in `Signed.decomposition` and `Signed.mixed_parts`. -/
structure Fields (X : Type*) where
  U : X → ℝ
  W : X → ℝ
  Q : X → ℝ
  R : X → ℝ
  Z : X → ℝ
  F₂ : X → ℝ
  G : X → ℝ
  L : X → ℝ
  H : X → ℝ
  J : X → ℝ
  D : X → ℝ
  ΔF : X → ℝ
  uP : X → ℝ
  zP : X → ℝ
  uF : X → ℝ
  pD : X → ℝ
  T : X → ℝ
  M₁ : X → ℝ
  M₂ : X → ℝ
  M₃ : X → ℝ

namespace Fields
variable {X : Type*} (t : Fields X) {p K S C N M L A B D δ V α Θ : ℝ} {n : ℕ}

/-- Pointwise estimates and the signed splitting of J. -/
structure Bounds (n : ℕ) (α C S N Θ : ℝ) : Prop where
  hw : ∀ x, 0 ≤ t.W x
  hq : ∀ x, 0 ≤ t.Q x
  hr : ∀ x, 0 ≤ t.R x
  hh : ∀ x, 0 ≤ t.H x
  hg : ∀ x, 0 ≤ t.G x
  hf : ∀ x, 0 ≤ t.F₂ x
  hz : ∀ x, |t.Z x| ≤ S
  hd : ∀ x, |t.D x| ≤ N * t.R x
  weight : ∀ x, t.U x = t.W x * t.Q x
  bochner : ∀ x, α * t.Q x ^ 2 + 3/4 * t.H x + t.J x - C * t.R x * t.Q x ≤ t.L x
  split : ∀ x, t.J x = 2*t.pD x - t.Q x * t.ΔF x + t.T x
  hup : ∀ x, t.uP x ^ 2 ≤ t.G x * t.Q x
  huf : ∀ x, t.uF x ^ 2 ≤ t.G x * t.F₂ x
  mixed : ∀ x, MixedBounds n Θ (t.Q x) (t.G x) (t.R x) (t.H x) (t.F₂ x)
    (t.M₁ x) (t.M₂ x) (t.M₃ x)

variable [TopologicalSpace X]

structure Regular : Prop where
  cu : Continuous t.U
  cw : Continuous t.W
  cq : Continuous t.Q
  cr : Continuous t.R
  cz : Continuous t.Z
  cf : Continuous t.F₂
  cg : Continuous t.G
  cl : Continuous t.L
  ch : Continuous t.H
  cj : Continuous t.J
  cd : Continuous t.D
  cΔ : Continuous t.ΔF
  cup : Continuous t.uP
  czp : Continuous t.zP
  cuf : Continuous t.uF
  cpd : Continuous t.pD
  ct : Continuous t.T
  c₁ : Continuous t.M₁
  c₂ : Continuous t.M₂
  c₃ : Continuous t.M₃

variable [MeasurableSpace X] {μ : Measure X}

structure Identities (μ : Measure X) (K : ℝ) : Prop where
  grad : Green μ t.U (fun x => t.W x * t.L x) t.G
  pressure : pressureFlux μ K t.U t.W t.D t.Z t.zP t.pD t.uP
  density : Green μ t.U t.ΔF t.uF
  mixed : mixedFlux μ t.U t.W t.T t.M₁ t.M₂ t.M₃

variable [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] {t}

private def stokes (hp : 2 ≤ p) (c : t.Regular) (g : t.Identities μ K)
    (e : t.Bounds n α C S N Θ) (h : C ≤ A) : Stokes μ p α A t.U t.W t.Q t.R :=
  Stokes.of_green (by linarith) c.cu c.cw c.cq c.cr c.cl c.ch c.cj e.hw e.hq e.hr
    e.hh e.hg e.weight (fun x => (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (e.hr x)) (e.hq x)) _).trans (e.bochner x)) g.grad

/-- The density coefficient B can be picked before K, S and the
approximation. Even D = 0 is available by cancellation of ∂P. -/
theorem near (hp : 2 ≤ p) (hk : 0 ≤ K) (hN : 0 ≤ N) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (c : t.Regular) (g : t.Identities μ K)
    (e : t.Bounds n (3*K/2 - 16*K^2*S^2) (C + 6*K*M + 2*K*S*(N+L)) S N (K^2*S^2*M))
    (hpair : ∀ x, (t.Q x - t.zP x)^2 ≤ t.Q x * (M*t.R x))
    (hA : nearCost p K S C N M L ≤ A) (hB : densityCost n p ≤ B) :
    NearTest μ p K S A B D t.U t.W t.Q t.R t.F₂ := by
  have a := nearCost_spec hA
  have b := densityCost_spec hp hB
  let s := stokes hp c g e a.bochner
  have hΘ : 0 ≤ K^2*S^2*M := by positivity
  have hA₀ := hΘ.trans a.weight
  have hB₀ : 0 ≤ B := by linarith only [b.lower]
  have dec := decomposition s hp c.cd c.cz c.czp c.cpd c.cΔ c.ct e.split g.pressure g.density
  have hm := mixed_parts hp c.cu c.cw c.ct c.c₂ c.c₃ g.mixed
  refine NearTest.of_parts (by linarith) hA₀ hB₀ hD e.hf s
    (m₂ := testPair μ p t.U t.W t.M₂) ?_
    (j₁_sq s hp c.cg e.hg g.grad c.cd c.cup e.hd e.hup a.dirichlet)
    (j₂_near s hp hk hN hM c.cd c.cz c.czp e.hz e.hd hpair a.first a.second)
    (l_sq s hp c.cg e.hg g.grad c.cf e.hf c.cuf e.huf b.lap)
    (m₁_sq s hp c.cg e.hg g.grad c.cf e.hf c.c₁ (fun x => (e.mixed x).along) b.along)
    ?_ (m₃_sq s hp c.cf e.hf c.c₃ (fun x => (e.mixed x).hessian) b.hessian)
  · linarith only [dec, hm]
  have ht := m₂_sq s hp c.cf e.hf c.c₂ hΘ (fun x => (e.mixed x).weight)
  have hf := first_nonneg (μ := μ) (p := p) s.hu e.hf
  have hr := first_nonneg (μ := μ) (p := p) s.hu e.hr
  have hq := first_nonneg (μ := μ) (p := p) s.hu e.hq
  refine ht.trans ?_
  have h₁ := le_mul_of_one_le_left hf (by linarith only [b.lower] : 1 ≤ B/3)
  have h₂ := (mul_le_mul_of_nonneg_right a.weight hr).trans (le_add_of_nonneg_left
    (show 0 ≤ D*K^2*S^2 * first μ p t.U t.Q by positivity))
  linarith only [mul_le_mul h₁ h₂ (mul_nonneg hΘ hr) (hf.trans h₁)]

/-- No approximation is used in this branch. In particular, the common
cost A can be chosen before V and the associated small weight δ. -/
theorem bounded (hp : 2 ≤ p) (hδ : 0 ≤ δ) (hV : 0 ≤ V) (hN : 0 ≤ N)
    (c : t.Regular) (g : t.Identities μ δ)
    (e : t.Bounds n (2*δ - 16*δ^2*V^2) (C + 2*δ*V*N) V N 0)
    (hzp : t.zP = t.Q) (hA : plainCost n p C N ≤ A) :
    BoundedTest μ p δ V A t.U t.W t.Q t.R t.F₂ := by
  have a := plainCost_spec hA
  have b := densityCost_spec (n := n) hp le_rfl
  let s := stokes hp c g e (a.bochner hδ hV)
  have hA₀ : 0 ≤ A := by linarith only [hN, a.first]
  have dec := decomposition s hp c.cd c.cz c.czp c.cpd c.cΔ c.ct e.split g.pressure g.density
  rw [hzp] at dec
  have hm := mixed_parts hp c.cu c.cw c.ct c.c₂ c.c₃ g.mixed
  have ht := m₂_sq s hp c.cf e.hf c.c₂ (le_refl 0) (fun x => (e.mixed x).weight)
  simp only [mul_zero, zero_mul, sq_nonpos_iff] at ht
  have hl := l_sq s hp c.cg e.hg g.grad c.cf e.hf c.cuf e.huf b.lap
  have h₁ := m₁_sq s hp c.cg e.hg g.grad c.cf e.hf c.c₁ (fun x => (e.mixed x).along) b.along
  refine BoundedTest.of_parts (by linarith) hA₀ hδ hV e.hf s
    (l₁ := l μ p t.U t.uF + m₁ μ p t.U t.W t.M₁) (l₂ := 0) ?_
    (j₁_sq s hp c.cg e.hg g.grad c.cd c.cup e.hd e.hup a.dirichlet)
    (j₂_bounded s hp hδ hV hN c.cd c.cz e.hz e.hd a.first a.second)
    ?_ ?_ (m₃_sq s hp c.cf e.hf c.c₃ (fun x => (e.mixed x).hessian)
      (by linarith only [a.density, b.lower, b.hessian]))
  · linarith only [dec, hm, ht]
  · have hcost : 2*(densityCost n p/4 + densityCost n p/12) ≤ A/8 := by
      linarith only [a.density, b.lower]
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcost
      (first_nonneg (μ := μ) (p := p) s.hu e.hf)) (show 0 ≤ s.grad from s.stokes)
    linarith only [h, hl, h₁, sq_nonneg (l μ p t.U t.uF - m₁ μ p t.U t.W t.M₁)]
  · exact mul_nonneg hA₀ (add_nonneg (first_nonneg s.hu s.hr) (integral_nonneg fun x =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (s.hu x) _) (s.hw x))
        (mul_nonneg (s.hr x) (e.hf x))))

end Fields
end PCF.ContinuationEstimates.Static.Pressure
