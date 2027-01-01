module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import PCF.LCMA.Resolvent
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hölder estimates from resolvent approximation

Tian–Zheng, arXiv:2612.44063v1, §5.2, Step 5 and §5.2.1.
All inequalities here are pointwise on representatives. The metric on X is
the fixed background distance. No flow equation or symmetry is needed.
-/

@[expose] public section

namespace PCF.LCMA

variable {X : Type*} [PseudoMetricSpace X]

/-- Hölder seminorm bound in the background distance. -/
def HolderBound (β C : ℝ) (u : X → ℝ) : Prop :=
  ∀ x y, |u x - u y| ≤ C * dist x y ^ β

/-- The two estimates used in (1.5c), with η playing the role of σ.
The approximant is chosen separately at each scale, normally v = Rₜu. -/
def ApproximationBound (α η A B : ℝ) (u : X → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ v : X → ℝ,
    (∀ x, |u x - v x| ≤ A * t ^ η) ∧
    (∀ x, |v x| ≤ B * t ^ (η - 1)) ∧ HolderBound α (B * t ^ (η - 1)) v

variable {α η A B C D K : ℝ} {u ρ τ f : X → ℝ}

/-- The unit scale controls large distances as in (1.5a). -/
theorem ApproximationBound.bound (h : ApproximationBound α η A B u) (x : X) :
    |u x| ≤ A + B := by
  obtain ⟨v, herr, hv, _⟩ := h 1 zero_lt_one le_rfl
  have ht := (abs_sub_le (u x) (v x) 0)
  simp only [sub_zero] at ht
  exact ht.trans (by simpa using add_le_add (herr x) (hv x))

/-- The estimate before choosing t in Step 5 of §5.2. -/
theorem ApproximationBound.oscillation (h : ApproximationBound α η A B u)
    (hB : 0 ≤ B) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    {x y : X} (hd : dist x y ^ α ≤ t) :
    |u x - u y| ≤ (2 * A + B) * t ^ η := by
  obtain ⟨v, herr, _, hv⟩ := h t ht ht₁
  have hmid : |v x - v y| ≤ B * t ^ η := calc
    _ ≤ B * t ^ (η - 1) * dist x y ^ α := hv x y
    _ ≤ B * t ^ (η - 1) * t :=
      mul_le_mul_of_nonneg_left hd (mul_nonneg hB (Real.rpow_nonneg ht.le _))
    _ = B * t ^ η := by
      rw [Real.rpow_sub_one ht.ne', mul_assoc, div_mul_cancel₀ _ ht.ne']
  have hy : |v y - u y| ≤ A * t ^ η := by
    rw [abs_sub_comm]
    exact herr y
  calc
    _ ≤ |u x - v x| + |v x - u y| := abs_sub_le _ _ _
    _ ≤ A * t ^ η + (B * t ^ η + A * t ^ η) :=
      add_le_add (herr x) ((abs_sub_le _ (v y) _).trans (add_le_add hmid hy))
    _ = _ := by ring

/-- Scale optimization for (1.5c). At positive distances at most one take
t = d^α. In a pseudometric space distinct points may have distance zero,
so in that case we use arbitrarily small positive t. -/
theorem ApproximationBound.holder (h : ApproximationBound α η A B u)
    (hα : 0 < α) (hη : 0 < η) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    HolderBound (α * η) (2 * (A + B)) u := by
  intro x y
  have hC : 0 ≤ 2 * (A + B) := by positivity
  have hsmall {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hd : dist x y ^ α ≤ t) :
      |u x - u y| ≤ 2 * (A + B) * t ^ η :=
    (h.oscillation hB ht ht₁ hd).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht.le _))
  rcases lt_or_ge 1 (dist x y) with hlarge | hle
  · have ht := abs_sub_le (u x) 0 (u y)
    simp only [sub_zero, zero_sub, abs_neg] at ht
    calc
      _ ≤ (A + B) + (A + B) := ht.trans (add_le_add (h.bound x) (h.bound y))
      _ = 2 * (A + B) := (two_mul _).symm
      _ ≤ _ := le_mul_of_one_le_right hC (Real.one_le_rpow hlarge.le (mul_pos hα hη).le)
  rw [Real.rpow_mul dist_nonneg]
  rcases (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) α).eq_or_lt with hz | ht
  · rw [← hz, Real.zero_rpow hη.ne', mul_zero]
    by_contra! hpos
    obtain ⟨ε, hε, hlt⟩ := exists_pos_mul_lt hpos (2 * (A + B))
    have hp : 0 < min ε 1 := lt_min hε zero_lt_one
    have hs := hsmall (Real.rpow_pos_of_pos hp η⁻¹)
      (Real.rpow_le_one hp.le (min_le_right _ _) (inv_pos.mpr hη).le)
      (hz ▸ (Real.rpow_pos_of_pos hp η⁻¹).le)
    rw [Real.rpow_inv_rpow hp.le hη.ne'] at hs
    exact hlt.not_ge (hs.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC))
  · exact hsmall ht (Real.rpow_le_one dist_nonneg hle hα.le) le_rfl

/-- Positivity of a linear operator restricted to the span of two inputs.
This avoids requiring a resolvent defined on all pointwise functions on X. -/
def PositiveOnPair (H Z z w : X → ℝ) : Prop :=
  ∀ a b : ℝ, (∀ x, 0 ≤ a * H x + b * Z x) → ∀ x, 0 ≤ a * z x + b * w x

omit [PseudoMetricSpace X] in
/-- Comparison with a multiple of the image of Z, using both signs of H. -/
theorem PositiveOnPair.compare {H Z z w : X → ℝ} (h : PositiveOnPair H Z z w)
    (hdom : ∀ x, |H x| ≤ K * Z x) (x : X) :
    |z x| ≤ K * w x := by
  have h₁ := h 1 K (fun y => by linarith only [(abs_le.mp (hdom y)).1]) x
  have h₂ := h (-1) K (fun y => by linarith only [(abs_le.mp (hdom y)).2]) x
  exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- Pointwise inputs to Corollary 1.5(b). Here τ = tr_ω ω₀,
H = -ρf, Z = ρτ, v = Rₜu and w = AₜZ. The three estimates are
positivity (4.27), the trace bound (5.12a), and smoothing (1.4a).
The last estimate accepts any upper bound E on the error. -/
def TraceResolvent (α η C D : ℝ) (ρ τ f u : X → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ v w : X → ℝ,
    PositiveOnPair (fun x => -(ρ x * f x)) (fun x => ρ x * τ x) (u - v) w ∧
    (∀ x, w x ≤ C * t ^ η) ∧
    ∀ E : ℝ, 0 ≤ E → (∀ x, |u x - v x| ≤ E) →
      (∀ x, |v x| ≤ D * t⁻¹ * E) ∧ HolderBound α (D * t⁻¹ * E) v

/-- Interface with (5.7). V is a space of solutions with chosen pointwise
representatives, W is a space of sources. The interpretation of H and Z in W
enters through positivity for shifted equations with sources aH + bZ.

The inputs are existence for two shifted equations, a comparison principle,
the trace estimate and the smoothing estimate. We identify the approximant
from the shifted error equation via `resolvent_iff_error`. -/
theorem TraceResolvent.of_shifted {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (J L : V →ₗ[ℝ] W) (eval : V →ₗ[ℝ] (X → ℝ)) (U : V) (H Z : W)
    (hu : -L U = H)
    (hex : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ z w : V,
      t⁻¹ • J z - L z = H ∧ t⁻¹ • J w - L w = Z)
    (hpos : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ (a b : ℝ) (q : V),
      t⁻¹ • J q - L q = a • H + b • Z →
      (∀ x, 0 ≤ a * (-(ρ x * f x)) + b * (ρ x * τ x)) → ∀ x, 0 ≤ eval q x)
    (htrace : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ w : V,
      t⁻¹ • J w - L w = Z → ∀ x, eval w x ≤ C * t ^ η)
    (hsmooth : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ v : V, J v - t • L v = J U →
      ∀ E : ℝ, 0 ≤ E → (∀ x, |eval U x - eval v x| ≤ E) →
        (∀ x, |eval v x| ≤ D * t⁻¹ * E) ∧ HolderBound α (D * t⁻¹ * E) (eval v)) :
    TraceResolvent α η C D ρ τ f (eval U) := by
  intro t ht ht₁
  obtain ⟨z, w, hz, hw⟩ := hex t ht ht₁
  have hv : J (U - z) - t • L (U - z) = J U := by
    apply (resolvent_iff_error J L ht.ne').mpr
    rw [sub_sub_cancel, hz, hu]
  refine ⟨eval (U - z), eval w, ?_, htrace t ht ht₁ w hw, hsmooth t ht ht₁ _ hv⟩
  intro a b hnonneg x
  have hcomb : t⁻¹ • J (a • z + b • w) - L (a • z + b • w) = a • H + b • Z := by
    rw [← hz, ← hw, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      smul_add, smul_comm t⁻¹ a, smul_comm t⁻¹ b, smul_sub, smul_sub]
    abel
  have hq := hpos t ht ht₁ a b _ hcomb hnonneg x
  rw [map_sub, sub_sub_cancel]
  simpa only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hq

/-- From the trace forcing hypothesis to approximation at rate t^η.
Composing this with `ApproximationBound.holder` gives (1.6b). -/
theorem TraceResolvent.approximation (h : TraceResolvent α η C D ρ τ f u)
    (hρ : ∀ x, 0 ≤ ρ x) (hK : 0 ≤ K) (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ K * τ x) :
    ApproximationBound α η (K * C) (D * (K * C)) u := by
  intro t ht ht₁
  obtain ⟨v, w, hpos, htrace, hsmooth⟩ := h t ht ht₁
  have hdom (x : X) : |-(ρ x * f x)| ≤ K * (ρ x * τ x) := by
    rw [abs_neg, abs_mul, abs_of_nonneg (hρ x), mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (hf x) (hρ x)
  have herr (x : X) : |u x - v x| ≤ K * C * t ^ η := by
    rw [mul_assoc]
    exact (hpos.compare hdom x).trans (mul_le_mul_of_nonneg_left (htrace x) hK)
  refine ⟨v, herr, ?_⟩
  have hv := hsmooth (K * C * t ^ η) (by positivity) herr
  have coeff : D * t⁻¹ * (K * C * t ^ η) = D * (K * C) * t ^ (η - 1) := by
    rw [Real.rpow_sub_one ht.ne', div_eq_mul_inv]
    ring
  rwa [coeff] at hv

/-- Conditional pointwise form of Corollary 1.5, equation (1.6b).
All constants are independent of the point and of the approximation scale. -/
theorem trace_holder_estimate (h : TraceResolvent α η C D ρ τ f u)
    (hα : 0 < α) (hη : 0 < η) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hρ : ∀ x, 0 ≤ ρ x) (hK : 0 ≤ K) (hf : ∀ x, |f x| ≤ K * τ x) :
    (∀ x, |u x| ≤ K * C + D * (K * C)) ∧
    HolderBound (α * η) (2 * (K * C + D * (K * C))) u := by
  have happ := h.approximation hρ hK hC hf
  have hKC := mul_nonneg hK hC
  exact ⟨happ.bound, happ.holder hα hη hKC (mul_nonneg hD hKC)⟩

end PCF.LCMA
