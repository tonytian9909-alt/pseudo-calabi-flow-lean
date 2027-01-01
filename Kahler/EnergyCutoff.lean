module

public import Kahler.StrictEnergy
public import Kahler.WeightedBedfordTaylor

/-! # Localizing a difference of energies

When the two measures and their weights agree outside a set, their
difference is unchanged by inserting one common cutoff equal to one
on the set. This applies to both the smooth approximations and the
original bounded functions.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Set MeasureTheory Filter Topology

theorem integral_cutoff_sub {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {f g χ : X → ℝ} {K : Set X} (meas : MeasurableSet K)
    (a : Integrable f μ) (b : Integrable g ν)
    (same : μ.restrict Kᶜ = ν.restrict Kᶜ) (eq : EqOn f g Kᶜ)
    (reg : Measurable χ) (bd : ∀ x, χ x ∈ Icc (0:ℝ) 1) (one : ∀ x ∈ K, χ x = 1) :
    (∫ x, χ x * f x ∂μ) - (∫ x, χ x * g x ∂ν) = (∫ x, f x ∂μ) - ∫ x, g x ∂ν := by
  have cut {h : X → ℝ} {ρ : Measure X} (ih : Integrable h ρ) :
      (∫ x, χ x * h x ∂ρ) = (∫ x in K, h x ∂ρ) + ∫ x in Kᶜ, χ x * h x ∂ρ := by
    have ic := ih.bdd_mul reg.aestronglyMeasurable (c := 1) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (bd x).1]; exact (bd x).2)
    rw [← integral_add_compl meas ic]
    exact congrArg (· + _) (setIntegral_congr_fun meas fun x hx =>
      (congrArg (· * h x) (one x hx)).trans (one_mul _))
  have co := setIntegral_congr_fun (μ := ν) meas.compl eq
  have co' : (∫ x in Kᶜ, χ x * f x ∂ν) = ∫ x in Kᶜ, χ x * g x ∂ν :=
    setIntegral_congr_fun meas.compl fun x hx => congrArg (χ x * ·) (eq hx)
  rw [cut a,cut b,← integral_add_compl meas a,← integral_add_compl meas b,same,co,co',
    add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]

namespace InverseCapacity
open LocalMixed ComplexHessian ComplexCoordinates
open scoped ContDiff ComplexOrder

variable {m : ℕ} {U H : Set (Fin m → ℂ)} {f g χ : (Fin m → ℂ) → ℝ}
local notation "Y" => (Fin m → ℂ)

private theorem integrable_pair (op : IsOpen U) (bd : Bornology.IsBounded U)
    (sf : ContDiff ℝ ∞ f) (sg : Continuous g) (p : ∀ x ∈ U, (form f x).PosDef) :
    IntegrableOn (fun x => g x * topWedgeDensity (form f x)) U := by
  refine IntegrableOn.congr_fun (f := fun x => wedgeFactor m * (g x * (form f x).det.re))
    ((integrableOn_detPairing bd sf sg).const_mul (wedgeFactor m)) ?_ op.measurableSet
  intro x hx
  dsimp only
  rw [topWedgeDensity_eq (p x hx).posSemidef,Fintype.card_fin,wedgeFactor,mul_left_comm]

private theorem pairing_support (fit : tsupport χ ⊆ U) (h : Y → ℝ) :
    (∫ x, χ x * h x) = ∫ x in U, χ x * h x := by
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun e => hx (fit e)),zero_mul]).symm

def cutoffPairing (χ f g : Y → ℝ) := ∫ x, χ x * (g x * topWedgeDensity (form f x))

/-- A single cutoff works simultaneously for both inequalities. -/
theorem strict_energy_cutoff (op : IsOpen U) (bd : Bornology.IsBounded U)
    (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (pf : ∀ x ∈ U, (form f x).PosDef) (pg : ∀ x ∈ U, (form g x).PosDef)
    (ord : f ≤ g) (ch : IsCompact H) (sub : H ⊆ U) (supp : tsupport (g-f) ⊆ H)
    (sm : Continuous χ) (fit : tsupport χ ⊆ U)
    (bound : ∀ x, χ x ∈ Icc (0:ℝ) 1) (one : ∀ x ∈ H, χ x = 1) :
    0 ≤ cutoffPairing χ g g - cutoffPairing χ f f ∧
      cutoffPairing χ g g - cutoffPairing χ f f ≤
        ((m:ℝ)+1) * (cutoffPairing χ f g - cutoffPairing χ f f) := by
  have agree (x) (hx : x ∈ Hᶜ) : g =ᶠ[𝓝 x] f := by
    have off : x ∉ tsupport (g-f) := fun e => hx (supp e)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp off] with y hy
    exact sub_eq_zero.mp hy
  have equal (x) (hx : x ∈ Hᶜ) : form g x = form f x := by
    apply gram_congr
    filter_upwards [agree x hx] with y hy
    simp only [PotentialChart.complexify,hy]
  have a := integrable_pair op bd sf sf.continuous pf
  have b := integrable_pair op bd sg sg.continuous pg
  have c := integrable_pair op bd sf sg.continuous pf
  have d := integral_cutoff_sub ch.measurableSet b a rfl (fun x hx => by
    rw [(agree x hx).eq_of_nhds,equal x hx]) sm.measurable bound one
  have e := integral_cutoff_sub ch.measurableSet c a rfl (fun x hx => by
    rw [(agree x hx).eq_of_nhds]) sm.measurable bound one
  simp only [cutoffPairing,pairing_support fit,d,e]
  exact strict_energy_bounds op bd sf sg pf pg (fun x _ => ord x) (supp.trans sub)

end InverseCapacity
end Kahler
