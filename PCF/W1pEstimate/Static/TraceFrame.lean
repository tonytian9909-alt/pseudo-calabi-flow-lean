module

public import Kahler.InverseComponents
public import Kahler.Bochner
public import PCF.W1pEstimate.Static.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local contractions for the inverse trace

Cheng–Tian (4.8)–(4.16), local quantities in the co-trace convention.

The weight in this file is exp(H), H = −λφ − pF. We need a choice of
frame at each point, never a smooth diagonalization on a neighbourhood.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Trace
open Kahler.Wedge
open scoped RealInnerProductSpace

/-- One background normal frame with diagonal moving metric. Use E = ℂ
with its real inner product. f is the diagonal complex Hessian of F,
R the background bisectional curvatures, y the first metric derivatives.
The gradients h and v represent H and u respectively. -/
structure LocalFrame (n : ℕ) (E : Type*) where
  a : Fin n → ℝ
  pos : ∀ i, 0 < a i
  f : Fin n → ℝ
  R : Fin n → Fin n → ℝ
  y : Fin n → Fin n → Fin n → E
  dF : Fin n → E
  h : Fin n → E
  v : Fin n → E
  ΔT : ℝ
  Δu : ℝ

namespace LocalFrame
variable {n : ℕ} {E : Type*} (s : LocalFrame n E)

def w (i : Fin n) := (s.a i)⁻¹
def T := trace s.w
def ΔF := ∑ i, s.w i * s.f i
def D := remainder s.w
def wedgeH (p l : ℝ) :=
  -l * contract s.w (fun i => s.a i - 1) - p * contract s.w s.f

theorem w_nonneg (i : Fin n) : 0 ≤ s.w i := (inv_pos.mpr (s.pos i)).le
theorem T_pos (hn : 0 < n) : 0 < s.T :=
  Finset.sum_pos (fun i _ => inv_pos.mpr (s.pos i))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩

theorem wedgeH_eq (p l : ℝ) :
    s.wedgeH p l = -l * (((n : ℝ)-1)*s.T - s.D) - p * contract s.w s.f := by
  unfold wedgeH w
  rw [contract_potential s.pos, Fintype.card_fin]
  rfl

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def X := metric s.w s.v s.v
def Y := metric s.w s.dF s.dF
def J := metric s.w s.v s.dF
def A := pair s.w s.h s.h
def Z := pair s.w s.h s.v

/-- These are local differential identities, before taking any lower
bound. W is exp(H). The bisectional tensor is symmetric and uses
Ric = −ddᶜ log det g, as in Kahler.InverseTrace.curvature. -/
structure Identities (p l W : ℝ) : Prop where
  symmetry : ∀ i j, s.R i j = s.R j i
  inverse : s.ΔT = Kahler.InverseTrace.curvature s.w s.R +
    Kahler.InverseTrace.third s.w s.y - ∑ i, s.w i ^ 2 * s.f i
  product : s.Δu = W * (((-l*((n : ℝ)-s.T)-p*s.ΔF) + metric s.w s.h s.h)*s.T +
    s.ΔT + 2*metric s.w s.h (Kahler.InverseTrace.gradient s.w s.y))

/-- Finer inputs for (4.8)–(4.9). The real coordinates for the scalar
product rule are orthonormal for the moving metric at x. The metric
derivatives themselves are components in the fixed background frame.
The two gradient contractions, scalar Laplacians and trace identify
the coordinate computations at that point. -/
theorem Identities.of_components {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (b : OrthonormalBasis ι ℝ V) {x : V} {H t : V → ℝ} {p l : ℝ}
    (ch : ContDiffAt ℝ 2 H x) (ct : ContDiffAt ℝ 2 t x)
    (ht : t x = s.T) (hΔ : Kahler.Local.lap t x = s.ΔT)
    (hu : s.Δu = Kahler.Local.lap (fun y => Real.exp (H y) * t y) x)
    (hh : Kahler.Local.lap H x = -l*((n : ℝ)-s.T)-p*s.ΔF)
    (hq : Kahler.Local.pair b H H x = metric s.w s.h s.h)
    (hj : Kahler.Local.pair b H t x =
      metric s.w s.h (Kahler.InverseTrace.gradient s.w s.y))
    (symmetry : ∀ i j, s.R i j = s.R j i)
    {h d : Fin n → Fin n → ℝ}
    (symm : ∀ k i j, s.y k i j = s.y i k j) (mixed : ∀ k i, h k i = h i k)
    (inv : ∀ k i, d k i = -s.w i^2 * h k i +
      ∑ j, s.w i^2 * s.w j * (‖s.y k i j‖^2 + ‖s.y k j i‖^2))
    (logdet : ∀ i, s.f i = ∑ k, (s.R i k + s.w k *
      (h i k - ∑ j, s.w j * ‖s.y i k j‖^2)))
    (trace : s.ΔT = ∑ k, s.w k * ∑ i, (d k i - s.w i * s.R i k)) :
    s.Identities p l (Real.exp (H x)) := by
  refine ⟨symmetry, trace.trans (Kahler.InverseTrace.of_components symm mixed inv logdet), ?_⟩
  rw [hu, Kahler.Local.laplacian_exp_mul b ch ct, ht, hΔ, hh, hq, hj]

/-- (4.12) with the wedge of F eliminated using the wedge of H.
The coefficient of T in the potential contribution is n−1. -/
theorem tested {p l B W : ℝ} (hw : 0 ≤ W) (hp : 0 ≤ p) (hb : 0 ≤ B)
    (hr : ∀ i j, -B ≤ s.R i j) (h : s.Identities p l W) :
    W * (p*((l-((n : ℝ)+1)*B)*s.T-l*n)*s.T - (p+1)*p*s.ΔF*s.T -
      s.wedgeH p l - l*((n:ℝ)-1)*s.T + l*s.D) ≤ p*s.Δu := by
  have h₁ := Kahler.InverseTrace.lower s.w_nonneg hb h.symmetry hr s.f s.h s.y
    (Δh := -l*((n : ℝ)-s.T)-p*s.ΔF) h.inverse rfl
  rw [Fintype.card_fin] at h₁
  rw [s.wedgeH_eq, h.product]
  unfold ΔF T at *
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hw hp)]

end LocalFrame

/-- Unlike the two potential weights, this exponent uses only n and the
lower curvature bound. It is independent of the test order and of F. -/
def traceLambda (n : ℕ) (B : ℝ) := 2*(((n : ℝ)+1)*B)+1

/-- The background curvature loss, the weight λ and both exponential
bounds are fixed before the choice of any slice. -/
def parameters {p B V : ℝ} {n : ℕ} (hp : 1 < p) (hb : 0 ≤ B)
    (hn : 0 < n) (hv : 0 < V) (phiBound densityBound : ℝ) : Parameters p :=
  let C := ((n : ℝ)+1)*B
  let l := traceLambda n B
  let H := l*phiBound + p*densityBound
  { l := l, curvature := C, n := n, m := Real.exp (-H), M := Real.exp H, V := V
    hp := hp, hl := by unfold l traceLambda; positivity
    hcurv := by change C < 2*C+1; have : 0 ≤ C := by unfold C; positivity
                linarith
    hn := by exact_mod_cast hn
    hm := Real.exp_pos _, hM := (Real.exp_pos _).le, hV := hv }

end PCF.ContinuationEstimates.Static.Trace
