module

public import Kahler.PathDistance.D1Energy
public import Kahler.PathDistance.D1Join
public import Kahler.External
public import Kahler.CoverAlpha
import Mathlib.Tactic.Linarith

/-! # Comparing the ambient path distance with the background mean

Darvas, arXiv:1409.2072v2, §1.2 and Theorem 5.5, lower bound for
the weight χ(t) = |t|, restricted to smooth endpoints. The tangent
norm and both integrals below use probability volumes. The opposite
inequality on the energy slice follows from the ordered path formula.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} (b : a.Potential)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- The only distance comparison cited. Both endpoints range over
the full smooth space, independently of energy normalization. -/
def External.DarvasLower : Prop :=
  ∃ C : ℝ, 1 < C ∧ ∀ (u v : a.Potential) (f g : X → ℝ),
    b.Represents u f → b.Represents v g → a.SmoothScalar f → a.SmoothScalar g →
    (∫ x, |f x - g x| ∂u.probability ν) + (∫ x, |f x - g x| ∂v.probability ν) ≤
      C * b.smoothDistance ν f g

namespace External.DarvasLower
variable {b ν} (lower : DarvasLower b ν)
include lower

theorem separates {f g : X → ℝ} (hf : b.DarvasPoint f) (hg : b.DarvasPoint g)
    (eq : b.smoothDistance ν f g = 0) : f = g := by
  obtain ⟨C,_,cmp⟩ := lower
  obtain ⟨sf,u,h⟩ := hf
  obtain ⟨sg,v,k⟩ := hg
  have bound := cmp u v f g h k sf sg
  rw [eq,mul_zero] at bound
  have ct : Continuous (fun x => |f x - g x|) :=
    ((a.continuous_test h.twice).sub (a.continuous_test k.twice)).abs
  have zero : (∫ x, |f x - g x| ∂u.probability ν) = 0 :=
    le_antisymm ((le_add_of_nonneg_right (integral_nonneg fun _ => abs_nonneg _)).trans bound)
      (integral_nonneg fun _ => abs_nonneg _)
  rw [integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (f x - g x))
    (ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    ct.ae_eq_iff_eq _ continuous_zero] at zero
  exact funext fun x => sub_eq_zero.mp (abs_eq_zero.mp (congrFun zero x))

/-- For the lower bound only the absolute moment at the reference
endpoint is needed. No upper estimate for the path metric is used. -/
theorem mean_bound :
    ∃ C : ℝ, 1 < C ∧ ∀ f, b.DarvasPoint f →
      (∫ x, f x ∂b.probability ν) ≤ C * b.smoothDistance ν 0 f := by
  obtain ⟨C,hC,cmp⟩ := lower
  refine ⟨C,hC,?_⟩
  rintro f ⟨sf,u,r⟩
  have bound := cmp _ _ _ _ b.represents_self r (fun _ => contDiffOn_const) sf
  simp only [Pi.zero_apply,zero_sub,abs_neg] at bound
  have c := a.continuous_test r.twice
  have i : Integrable f (b.probability ν) :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (integral_mono i i.abs (fun x => le_abs_self (f x))).trans
    ((le_add_of_nonneg_right (integral_nonneg fun _ => abs_nonneg _)).trans bound)

end External.DarvasLower

namespace ComplexCover.Potential
variable {b ν}

/-- Lower comparison and the alpha invariant yield (6.11) on every
zero-energy family. The chosen constant works for the entire slice. -/
theorem darvas_comparison
    (lo : External.DarvasLower b ν)
    (alpha : AlphaInvariant (fun f => ∫ x, f x ∂b.probability ν) b.admissible)
    {H : Type*} (φ : H → X → ℝ) (u : H → a.Potential)
    (rep : ∀ h, b.Represents (u h) (φ h)) (reg : ∀ h, a.SmoothScalar (φ h))
    (zero : ∀ h, b.aubinMabuchi ν (u h) (φ h) = 0) :
    External.Darvas (fun h => ∫ x, φ h x ∂b.probability ν)
      (fun h => b.darvasDistance ν 0 (φ h)) := by
  obtain ⟨C,hC,mean⟩ := lo.mean_bound
  obtain ⟨B,_,sup⟩ := b.sup_of_alpha ν alpha
  let D := max C (max 2 (2 * B))
  have h₁ : C ≤ D := le_max_left _ _
  have h₂ : 2 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 2 * B ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have pos : 0 < D := zero_lt_one.trans_le (hC.le.trans h₁)
  refine ⟨D,pos,fun h => ?_⟩
  have r := rep h
  have hf : b.DarvasPoint (φ h) := ⟨reg h,_,r⟩
  have hn := (zero h).symm.le.trans (r.energy_bounds a.cutoffs ν).2
  have lower := mean _ hf
  have base : b.DarvasPoint 0 := ⟨fun _ => contDiffOn_const,b,b.represents_self⟩
  rw [b.smoothDistance_eq ν base hf] at lower
  refine ⟨?_,?_⟩
  · have cmp := lower.trans (mul_le_mul_of_nonneg_right h₁ (b.darvas_nonneg ν 0 (φ h)))
    rw [mul_comm] at cmp
    exact (sub_le_self _ pos.le).trans ((div_le_iff₀ pos).mpr cmp)
  · refine (r.darvas_le_twice ν (reg h) (zero h) (sup _ ⟨_,r⟩)).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right h₂ hn) h₃

end ComplexCover.Potential
end Kahler
