module

public import Kahler.Pluripotential.CapacityPSH
public import Kahler.ChartWedgeMeasure
public import Kahler.LocalMixedGreen
public import Kahler.Pluripotential.PlurisubharmonicMax
import Kahler.CoverShift

/-! # Local top Monge–Ampère measures of bounded PSH tests

Bedford–Taylor, A new capacity for plurisubharmonic functions, §2,
Theorem 2.1, with equal factors and top degree. Use only decreasing
smooth sequences on an interior open set and smooth test functions
supported there. The units are those of i ∂∂̄, not determinant units.

This interface is separate from the continuous global potentials on
a compact background in Kahler.BedfordTaylor. There is no background
form on the open set, and a test can be discontinuous.
-/
@[expose] public section
noncomputable section
namespace Kahler

open ComplexCoordinates ComplexHessian LocalMixed MeasureTheory Set Filter
open scoped Topology ContDiff ComplexOrder

/-- A shift can enforce monotonicity without changing the normalized
test that will be used for the estimates. -/
theorem LocalMixed.form_add_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → ℝ) (c : ℝ) : form (fun x => f x + c) = form f := by
  simpa only [sub_neg_eq_add] using gram_complexify_sub_const X Y f (-c)

namespace InverseCapacity
variable {m : ℕ}
local notation "B" => (Fin m → ℂ)

/-- The local decreasing-test characterization in exterior-power units.
The weak limit is paired with a test on the whole ambient space, so
there is no regularity requirement at the boundary of the domain. -/
structure IsLocalMA {Ω : Set B} (v : Ω → ℝ) (μ : Measure Ω) : Prop where
  locallyFinite : IsLocallyFiniteMeasure μ
  weak : ∀ (U : Set B), IsOpen U → IsCompact (closure U) → closure U ⊆ Ω →
    ∀ w : ℕ → B → ℝ, (∀ j, ContDiff ℝ ∞ (w j)) → (∀ j, ContinuousPSHOn U (w j)) →
    (∀ x ∈ U, Antitone (fun j => w j x) ∧
      Tendsto (fun j => w j x) atTop (𝓝 (extension Ω v x))) →
    ∀ b : B → ℝ, ContDiff ℝ ∞ b → tsupport b ⊆ U →
      Tendsto (fun j => ∫ y, b y * topWedgeDensity (form (w j) y)) atTop
        (𝓝 (∫ x : Ω, b x ∂μ))

/-- The only external input to pass from smooth tests to the local
measure. It asserts existence on each open set independently of all
weights, projections, scales and capacity estimates. -/
def LocalBedfordTaylor (m : ℕ) : Prop :=
  ∀ Ω : Set (Fin m → ℂ), IsOpen Ω → ∀ v : Ω → ℝ, psh Ω v →
    (∃ C : ℝ, ∀ x, |v x| ≤ C) → ∃ μ : Measure Ω, IsLocalMA v μ

variable {Ω : Set (Fin m → ℂ)} {v : Ω → ℝ} {μ : Measure Ω}

/-- Only bounded PSH functions are used to specify the operator. -/
def LocalOperator (Ω : Set B) (MA : (Ω → ℝ) → Measure Ω) : Prop :=
  ∀ v, psh Ω v → (∃ C : ℝ, ∀ x, |v x| ≤ C) → IsLocalMA v (MA v)

theorem LocalOperator.test {MA : (Ω → ℝ) → Measure Ω} (ma : LocalOperator Ω MA)
    (v : Ω → ℝ) (h : CapacityTest (psh Ω) v) : IsLocalMA v (MA v) :=
  ma v h.1 ⟨1,fun x => (abs_of_nonneg (h.2 x).1).trans_le (h.2 x).2⟩

theorem LocalBedfordTaylor.measures (bt : LocalBedfordTaylor m) (op : IsOpen Ω) :
    ∃ MA : (Ω → ℝ) → Measure Ω, LocalOperator Ω MA := by
  classical
  let P (v : Ω → ℝ) := psh Ω v ∧ ∃ C : ℝ, ∀ x, |v x| ≤ C
  have ex (v : Ω → ℝ) (h : P v) := bt Ω op v h.1 h.2
  refine ⟨fun v => if h : P v then (ex v h).choose else 0,fun v p bd => ?_⟩
  have hv : P v := ⟨p,bd⟩
  simpa only [dite_eq_left hv] using (ex v hv).choose_spec

/-- The estimates use the unshifted members of the sequence. The weak
convergence theorem uses the shifted members. -/
theorem IsLocalMA.shifted (h : IsLocalMA v μ) {K : Set B} (ck : IsCompact K) (sub : K ⊆ Ω)
    (g : ℕ → B → ℝ) (d : ℕ → ℝ) (sm : ∀ j, ContDiff ℝ ∞ (g j))
    (p : ∀ j, ContinuousPSHOn (interior K) (g j))
    (lim : ∀ x ∈ K, StrictAnti (fun j => g j x + d j) ∧
      Tendsto (fun j => g j x + d j) atTop (𝓝 (extension Ω v x)))
    {b : B → ℝ} (reg : ContDiff ℝ ∞ b) (supp : tsupport b ⊆ interior K) :
    Tendsto (fun j => ∫ y, b y * topWedgeDensity (form (g j) y)) atTop
      (𝓝 (∫ x : Ω, b x ∂μ)) := by
  have cl := closure_minimal (interior_subset (s := K)) ck.isClosed
  have ps (j) : ContinuousPSHOn (interior K) (fun x => g j x + d j) := by
    rw [continuousPSHOn_iff_gram isOpen_interior
      (((sm j).add contDiff_const).of_le (by simp)).contDiffOn]
    change ∀ y ∈ interior K, (form (fun x => g j x + d j) y).PosSemidef
    rw [form_add_const]
    exact (continuousPSHOn_iff_gram isOpen_interior
      ((sm j).of_le (by simp)).contDiffOn).mp (p j)
  have conv := h.weak _ isOpen_interior (ck.of_isClosed_subset isClosed_closure cl)
    (cl.trans sub) (fun j x => g j x + d j) (fun j => (sm j).add contDiff_const) ps
    (fun x hx => ⟨(lim x (interior_subset hx)).1.antitone,(lim x (interior_subset hx)).2⟩)
    b reg supp
  simpa only [form_add_const] using conv

end InverseCapacity
end Kahler
