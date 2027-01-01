module

public import PCF.W1pEstimate.Static.Potential
public import Kahler.IntegralGram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Splitting the drift in the Laplacian test

Alternative to Cheng–Tian (4.89). At δ₀ = δ₁ = 1 the two coefficients in
∇₀(H+F) are 2φ−λ and 1+2F. Only the latter is independent of λ. Keep
∇₀φ in the background norm, and use |∇₀P|² ≤ (n+Δ₀φ)|∇_φ P|².
The λ-dependent cost multiplies ∫uᵖ and the moment from Lemma 4.9.
In particular, it does not multiply the trace loss in (4.102).

All integrals use the moving volume. No time derivative occurs here.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Potential
open MeasureTheory Kahler

variable {p Fcoef K G Y Q Z U V ε : ℝ}

/-- (4.87), with separate controls for the two derivatives of H+F.
Here U = ∫uᵖ, V = ∫|∇₀φ|²ᵖ, Y = ∫uᵖ |∇_φ F|² and Q = ∫uᵖ |∇_φ P|².
The construction below derives these Gram inequalities from pointwise data. -/
structure SplitTest (p Fcoef K G Y Q Z U V : ℝ) where
  du : ℝ
  phi : ℝ
  density : ℝ
  energy : 0 ≤ G
  densityEnergy : 0 ≤ Y
  pressureEnergy : 0 ≤ Q
  cost : 0 ≤ K*(U+V)
  parts : Z = -(p-1)*du - phi - density
  pairDu : du^2 ≤ G*Q
  pairPhi : phi^2 ≤ Q*(4*K*(U+V))
  pairDensity : density^2 ≤ Y*(Fcoef^2*Q)

/-- A unit of Q pays for the φ pairing. The coefficient of Q can be
fixed before choosing the smoothing radius and then λ. -/
theorem SplitTest.bound (h : SplitTest p Fcoef K G Y Q Z U V)
    (hp : 1 < p) (he : 0 < ε) :
    Z ≤ (p-1)/4*G + ε*Y + (Fcoef^2/ε + 4*(p-1)+1)*Q + K*(U+V) := by
  have hu := gram_young (-1) (by norm_num : (0:ℝ) < 1/4)
    h.energy h.pressureEnergy h.pairDu
  have hφ := gram_young (-1) zero_lt_one h.pressureEnergy
    (show 0 ≤ 4*K*(U+V) by linarith only [h.cost]) h.pairPhi
  have hf := gram_young (-1) he h.densityEnergy
    (mul_nonneg (sq_nonneg Fcoef) h.pressureEnergy) h.pairDensity
  have hid : (-1:ℝ)^2/(4*ε)*(Fcoef^2*Q) = (Fcoef^2/ε)*Q/4 := by field_simp
  rw [hid] at hf
  have hp' := sub_nonneg.mpr hp.le
  linarith only [h.parts, hφ, hf, mul_le_mul_of_nonneg_left hu hp',
    mul_nonneg hp' h.pressureEnergy, mul_nonneg (div_nonneg (sq_nonneg Fcoef) he.le)
      h.pressureEnergy]

/-- Uniform H bound using |φ| ≤ A, |F| ≤ B and λ ≥ 0. -/
def splitHeight (l A B : ℝ) : ℝ := l*A + A^2 + B^2

/-- The lower-order cost K. No upper limit on λ is required. -/
def splitCost (l A B : ℝ) : ℝ := (l + 2*A)^2 * Real.exp (splitHeight l A B) / 4

theorem splitCost_nonneg (l A B : ℝ) : 0 ≤ splitCost l A B := by
  unfold splitCost
  positivity

theorem split_coefficients {l A B φ F : ℝ} (hl : 0 ≤ l) (ha : |φ| ≤ A) (hb : |F| ≤ B) :
    (2*φ-l)^2 * Real.exp (-l*φ + φ^2 + F^2) ≤ 4*splitCost l A B ∧
    (1+2*F)^2 ≤ (1+2*B)^2 := by
  have h₁ := abs_le.mp ha
  have h₂ := abs_le.mp hb
  have hv : φ^2 ≤ A^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hf : F^2 ≤ B^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hw : -l*φ + φ^2 + F^2 ≤ splitHeight l A B := by
    unfold splitHeight
    linarith only [hv, hf, mul_le_mul_of_nonneg_left h₁.1 hl]
  constructor
  · have hc : |2*φ-l| ≤ l+2*A := abs_le.mpr ⟨by linarith, by linarith⟩
    have hs : (2*φ-l)^2 ≤ (l+2*A)^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) hc 2
    apply (mul_le_mul hs (Real.exp_le_exp.mpr hw) (Real.exp_pos _).le (sq_nonneg _)).trans
    unfold splitCost
    exact le_of_eq (by ring)
  · have hc : |1+2*F| ≤ 1+2*B := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa using pow_le_pow_left₀ (abs_nonneg _) hc 2

/-- Pointwise φ pairing. Here g = |∇₀φ|, q = |∇_φ P|², z = ⟨∇₀φ,∇₀P⟩,
T = n+Δ₀φ, W = exp H and a = 2φ−λ. Only the pressure gradient is
compared with its moving counterpart. -/
theorem phi_gram {u g q z T W a : ℝ} (hp : 1 < p) (hu : 0 ≤ u) (hg : 0 ≤ g)
    (hq : 0 ≤ q) (hw : 0 ≤ W) (hid : u = W*T)
    (hc : a^2 * W ≤ 4*K) (hz : z^2 ≤ g^2 * (T*q)) :
    (u^(p-1)*W*a*z)^2 ≤ u^p*q * (4*K*(u^p + g^(2*p))) := by
  have he : u^(p-1)*u = u^p := by
    rw [← Real.rpow_add_one' hu (by linarith : p-1+1 ≠ 0), sub_add_cancel]
  have hy := young_linear (sub_nonneg.mpr hp.le) zero_le_one zero_le_one zero_le_one
    (show (1:ℝ) ≤ 1*1 by norm_num) hu (sq_nonneg g)
  rw [sub_add_cancel, Real.one_rpow, one_mul, one_mul, one_mul, one_mul,
    ← Real.rpow_two g, ← Real.rpow_mul hg] at hy
  have h₁ : u^(p-1)*g^2 ≤ u^p + g^(2*p) := by simpa only [Real.rpow_two] using hy
  calc
    _ = (u^(p-1)*W*a)^2 * z^2 := mul_pow _ _ _
    _ ≤ (u^(p-1)*W*a)^2 * (g^2 * (T*q)) := mul_le_mul_of_nonneg_left hz (sq_nonneg _)
    _ = u^p*q * ((a^2*W) * (u^(p-1)*g^2)) := by rw [← he, hid]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul hc h₁ (by positivity) ((by positivity : 0 ≤ a^2*W).trans hc))
      (by positivity)

/-- Pointwise drift from the density. Both gradients are compared with
the moving metric. -/
theorem density_gram {u y q z T W a : ℝ} (hp : 1 < p) (hu : 0 ≤ u) (hy : 0 ≤ y)
    (hq : 0 ≤ q) (hid : u = W*T) (hc : a^2 ≤ Fcoef^2) (hz : z^2 ≤ T^2*(y*q)) :
    (u^(p-1)*W*a*z)^2 ≤ u^p*y * (Fcoef^2*(u^p*q)) := by
  have he : u^(p-1)*u = u^p := by
    rw [← Real.rpow_add_one' hu (by linarith : p-1+1 ≠ 0), sub_add_cancel]
  calc
    _ = (u^(p-1)*W*a)^2 * z^2 := mul_pow _ _ _
    _ ≤ (u^(p-1)*W*a)^2 * (T^2*(y*q)) := mul_le_mul_of_nonneg_left hz (sq_nonneg _)
    _ = u^p*y * (a^2*(u^p*q)) := by rw [← he, hid]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity)

/-- The derivative of u^(p−1) in (4.87). -/
theorem du_gram {u d q z T W : ℝ} (hp : 1 < p) (hu : 0 ≤ u)
    (hid : u = W*T) (hz : z^2 ≤ T^2*(d*q)) :
    (u^(p-2)*W*z)^2 ≤ u^(p-2)*d * (u^p*q) := by
  have he : u^(p-2)*u*u = u^p := by
    rw [← Real.rpow_add_one' hu (by linarith : p-2+1 ≠ 0),
      ← Real.rpow_add_one' hu (by linarith : p-2+1+1 ≠ 0), show p-2+1+1 = p by ring]
  calc
    _ = (u^(p-2)*W)^2 * z^2 := mul_pow _ _ _
    _ ≤ (u^(p-2)*W)^2 * (T^2*(d*q)) := mul_le_mul_of_nonneg_left hz (sq_nonneg _)
    _ = _ := by rw [← he, hid]; ring

section Integral

variable {M : Type*} [MeasurableSpace M] {μ : Measure M}
variable {u T W g q y d a b z : M → ℝ}

/-- The new ingredient in the split. The lower-order cost depends on λ
through K, but the coefficient of ∫uᵖ |∇_φ P|² after Young will be one. -/
theorem integral_phi_gram (hp : 1 < p) (hk : 0 ≤ K)
    (hu : ∀ x, 0 ≤ u x) (hg : ∀ x, 0 ≤ g x) (hq : ∀ x, 0 ≤ q x) (hw : ∀ x, 0 ≤ W x)
    (hid : ∀ x, u x = W x * T x) (hc : ∀ x, a x ^ 2 * W x ≤ 4*K)
    (hz : ∀ x, z x ^ 2 ≤ g x ^ 2 * (T x * q x))
    (iu : Integrable (fun x => u x ^ p) μ) (ig : Integrable (fun x => g x ^ (2*p)) μ)
    (iq : Integrable (fun x => u x ^ p * q x) μ)
    (iz : Integrable (fun x => u x ^ (p-1) * W x * a x * z x) μ) :
    (∫ x, u x ^ (p-1) * W x * a x * z x ∂μ) ^ 2 ≤
      (∫ x, u x ^ p * q x ∂μ) * (4*K*(moment μ p u + moment μ (2*p) g)) := by
  have hi : Integrable (fun x => u x ^ p + g x ^ (2*p)) μ := iu.add ig
  have hv := integral_gram iq (hi.const_mul (4*K)) iz
    (fun x => mul_nonneg (Real.rpow_nonneg (hu x) _) (hq x))
    (fun x => mul_nonneg (by positivity)
      (add_nonneg (Real.rpow_nonneg (hu x) _) (Real.rpow_nonneg (hg x) _)))
    (fun x => phi_gram hp (hu x) (hg x) (hq x) (hw x) (hid x) (hc x) (hz x))
  rw [integral_const_mul, integral_add iu ig] at hv
  exact hv

/-- Construct the full signed test from the three pointwise metric
comparisons and the integration by parts identity. Only the indicated
integrability is needed on the slice. -/
def SplitTest.of_pairings {zu zφ zF : M → ℝ}
    (hp : 1 < p) (hk : 0 ≤ K)
    (hu : ∀ x, 0 ≤ u x) (hg : ∀ x, 0 ≤ g x) (hq : ∀ x, 0 ≤ q x)
    (hy : ∀ x, 0 ≤ y x) (hd : ∀ x, 0 ≤ d x) (hw : ∀ x, 0 ≤ W x)
    (hid : ∀ x, u x = W x * T x)
    (hc : ∀ x, a x ^ 2 * W x ≤ 4*K) (hf : ∀ x, b x ^ 2 ≤ Fcoef ^ 2)
    (hzu : ∀ x, zu x ^ 2 ≤ T x ^ 2 * (d x * q x))
    (hzφ : ∀ x, zφ x ^ 2 ≤ g x ^ 2 * (T x * q x))
    (hzF : ∀ x, zF x ^ 2 ≤ T x ^ 2 * (y x * q x))
    (iu : Integrable (fun x => u x ^ p) μ) (ig : Integrable (fun x => g x ^ (2*p)) μ)
    (iq : Integrable (fun x => u x ^ p * q x) μ)
    (iy : Integrable (fun x => u x ^ p * y x) μ)
    (id : Integrable (fun x => u x ^ (p-2) * d x) μ)
    (idu : Integrable (fun x => u x ^ (p-2) * W x * zu x) μ)
    (iφ : Integrable (fun x => u x ^ (p-1) * W x * a x * zφ x) μ)
    (iF : Integrable (fun x => u x ^ (p-1) * W x * b x * zF x) μ)
    (parts : Z = -(p-1) * (∫ x, u x ^ (p-2) * W x * zu x ∂μ) -
      (∫ x, u x ^ (p-1) * W x * a x * zφ x ∂μ) -
      (∫ x, u x ^ (p-1) * W x * b x * zF x ∂μ)) :
    SplitTest p Fcoef K (∫ x, u x ^ (p-2) * d x ∂μ) (∫ x, u x ^ p * y x ∂μ)
      (∫ x, u x ^ p * q x ∂μ) Z (moment μ p u) (moment μ (2*p) g) := by
  have hq' (x : M) := mul_nonneg (Real.rpow_nonneg (hu x) p) (hq x)
  have hy' (x : M) := mul_nonneg (Real.rpow_nonneg (hu x) p) (hy x)
  have hd' (x : M) := mul_nonneg (Real.rpow_nonneg (hu x) (p-2)) (hd x)
  refine ⟨_, _, _, integral_nonneg hd', integral_nonneg hy', integral_nonneg hq',
    mul_nonneg hk (add_nonneg (moment_nonneg μ p hu) (moment_nonneg μ (2*p) hg)),
    parts, ?_, integral_phi_gram hp hk hu hg hq hw hid hc hzφ iu ig iq iφ, ?_⟩
  · exact integral_gram id iq idu hd' hq' fun x => du_gram hp (hu x) (hid x) (hzu x)
  · have h := integral_gram iy (iq.const_mul (Fcoef^2)) iF hy'
      (fun x => mul_nonneg (sq_nonneg _) (hq' x))
      (fun x => density_gram hp (hu x) (hy x) (hq x) (hid x) (hf x) (hzF x))
    rw [integral_const_mul] at h
    exact h

variable [TopologicalSpace M] [CompactSpace M] [OpensMeasurableSpace M] [IsFiniteMeasure μ]

/-- Compact version for the weight in Lemma 4.11. The variables d,y,q are
the moving squared norms of ∇u, ∇F, ∇P, respectively. The three signed
background pairings with ∇P are zu, zφ, zF. The only equality involving
the Laplacian integral Z is the integration by parts formula (4.87). -/
def SplitTest.of_continuous {l A B : ℝ} {φ F zu zφ zF : M → ℝ}
    (hp : 2 ≤ p) (hl : 0 ≤ l) (hφ : ∀ x, |φ x| ≤ A) (hF : ∀ x, |F x| ≤ B)
    (ct : Continuous T) (cg : Continuous g) (cd : Continuous d) (cy : Continuous y)
    (cq : Continuous q) (cφ : Continuous φ) (cF : Continuous F)
    (czu : Continuous zu) (czφ : Continuous zφ) (czF : Continuous zF)
    (ht : ∀ x, 0 ≤ T x) (hg : ∀ x, 0 ≤ g x) (hd : ∀ x, 0 ≤ d x)
    (hy : ∀ x, 0 ≤ y x) (hq : ∀ x, 0 ≤ q x)
    (hw : ∀ x, W x = Real.exp (-l*φ x + φ x ^ 2 + F x ^ 2))
    (hid : ∀ x, u x = W x * T x)
    (hzu : ∀ x, zu x ^ 2 ≤ T x ^ 2 * (d x * q x))
    (hzφ : ∀ x, zφ x ^ 2 ≤ g x ^ 2 * (T x * q x))
    (hzF : ∀ x, zF x ^ 2 ≤ T x ^ 2 * (y x * q x))
    (parts : Z = -(p-1) * (∫ x, u x ^ (p-2) * W x * zu x ∂μ) -
      (∫ x, u x ^ (p-1) * W x * (2*φ x-l) * zφ x ∂μ) -
      (∫ x, u x ^ (p-1) * W x * (1+2*F x) * zF x ∂μ)) :
    SplitTest p (1+2*B) (splitCost l A B) (∫ x, u x ^ (p-2) * d x ∂μ)
      (∫ x, u x ^ p * y x ∂μ) (∫ x, u x ^ p * q x ∂μ) Z
      (moment μ p u) (moment μ (2*p) g) := by
  have hi {f : M → ℝ} (cf : Continuous f) : Integrable f μ :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cw : Continuous W := by
    rw [funext hw]
    exact (((continuous_const.mul cφ).add (cφ.pow 2)).add (cF.pow 2)).rexp
  have cu : Continuous u := by rw [funext hid]; exact cw.mul ct
  have hw' (x : M) : 0 ≤ W x := by rw [hw]; exact (Real.exp_pos _).le
  have hu (x : M) : 0 ≤ u x := by rw [hid]; exact mul_nonneg (hw' x) (ht x)
  have h₀ := cu.rpow_const (p := p) (fun _ => Or.inr (by linarith))
  have h₁ := cu.rpow_const (p := p-1) (fun _ => Or.inr (by linarith))
  have h₂ := cu.rpow_const (p := p-2) (fun _ => Or.inr (by linarith))
  have ha : Continuous (fun x => 2*φ x-l) := (continuous_const.mul cφ).sub continuous_const
  have hb : Continuous (fun x => 1+2*F x) := continuous_const.add (continuous_const.mul cF)
  have coeff (x : M) := split_coefficients hl (hφ x) (hF x)
  exact SplitTest.of_pairings (a := fun x => 2*φ x-l) (b := fun x => 1+2*F x)
    (by linarith) (splitCost_nonneg _ _ _) hu hg hq hy hd hw' hid
    (fun x => by rw [hw]; exact (coeff x).1) (fun x => (coeff x).2) hzu hzφ hzF
    (hi h₀) (integrable_pow cg (by linarith)) (hi (h₀.mul cq)) (hi (h₀.mul cy))
    (hi (h₂.mul cd)) (hi ((h₂.mul cw).mul czu)) (hi (((h₁.mul cw).mul ha).mul czφ))
    (hi (((h₁.mul cw).mul hb).mul czF)) parts

end Integral
end PCF.ContinuationEstimates.Static.Potential
