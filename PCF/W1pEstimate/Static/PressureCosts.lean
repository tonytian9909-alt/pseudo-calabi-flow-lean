module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Order of choices for the pressure tests

B is fixed before the exponential weight and before smoothing. The
loss D on Uᵖ Q can be zero. Only the trace cost A uses the smoothing
scale. In the unshifted case A is uniform in V and δ, whose product
is already explicit in the test.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure

/-- A common choice for the ∂F terms, linear in p and complex dimension. -/
def densityCost (n : ℕ) (p : ℝ) := 12 * (p + n + 1)

/-- N bounds |ΔP|/R. M and L are (C₁/r)² and C₂/r² in the application. -/
def nearCost (p K S C N M L : ℝ) :=
  max (C + 6*K*M + 2*K*S*(N+L))
    (max (32*(p-1)*N^2) (max (6*K*S*N) (max (4*K*S*M*N + 4*N^2) (K^2*S^2*M))))

/-- A common cost for the two terms in A + A δV and the remaining pairings. -/
def plainCost (n : ℕ) (p C N : ℝ) :=
  max (8*densityCost n p) (max C (max (32*(p-1)*N^2) (max (4*N) (4*N^2))))

variable {p K S C N M L A B : ℝ} {n : ℕ}

structure DensityBounds (n : ℕ) (p B : ℝ) : Prop where
  lower : 3 ≤ B
  lap : 4*p^2 ≤ (p-1)*B
  along : p-1 ≤ B/12
  hessian : 2*(n+1 : ℝ) ≤ B/6

theorem densityCost_spec (hp : 2 ≤ p) (h : densityCost n p ≤ B) :
    DensityBounds n p B := by
  unfold densityCost at h
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  constructor
  · linarith
  · have h' : 12*p ≤ B := by linarith
    linarith only [mul_le_mul_of_nonneg_left h' (by linarith : 0 ≤ p-1),
      mul_nonneg (show 0 ≤ p by linarith) (show 0 ≤ 8*p-12 by linarith)]
  · linarith
  · linarith

structure NearBounds (p K S C N M L A : ℝ) : Prop where
  bochner : C + 6*K*M + 2*K*S*(N+L) ≤ A
  dirichlet : 32*(p-1)*N^2 ≤ A
  first : 6*K*S*N ≤ A
  second : 4*K*S*M*N + 4*N^2 ≤ A
  weight : K^2*S^2*M ≤ A

theorem nearCost_spec (h : nearCost p K S C N M L ≤ A) :
    NearBounds p K S C N M L A := by
  simp only [nearCost, max_le_iff] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

structure PlainBounds (n : ℕ) (p C N A : ℝ) : Prop where
  density : 8*densityCost n p ≤ A
  ricci : C ≤ A
  dirichlet : 32*(p-1)*N^2 ≤ A
  first : 4*N ≤ A
  second : 4*N^2 ≤ A

theorem plainCost_spec (h : plainCost n p C N ≤ A) : PlainBounds n p C N A := by
  simp only [plainCost, max_le_iff] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem PlainBounds.bochner {δ V : ℝ} (h : PlainBounds n p C N A)
    (hd : 0 ≤ δ) (hv : 0 ≤ V) : C + 2*δ*V*N ≤ A + A*(δ*V) := by
  have hn : 2*N ≤ A := by linarith only [h.first, h.second, sq_nonneg N]
  linarith only [h.ricci, mul_le_mul_of_nonneg_right hn (mul_nonneg hd hv)]

end PCF.ContinuationEstimates.Static.Pressure
