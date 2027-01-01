module

public import Kahler.Pluripotential.ContactForm
public import Kahler.Pluripotential.ContactVolume
public import Kahler.CoverRicciShiftBounds

/-! # Common background constants for the two contact sets

First fix the Ricci bound L from the reference metric alone. For either
sign, the form Aω₀ ± Ric(ω₀) is then positive for A > L. The comparison
with the trace bound also depends on the scalar average R.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Filter
open scoped ComplexOrder

def branch (i : Bool) : ℝ := if i then 1 else -1

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}

structure ContactSize (b : a.Potential) (A R L : ℝ) : Prop where
  nonneg : 0 ≤ L
  lt : L < A
  lower : ∀ j y, y ∈ (a.e j).source →
    (b.chartRicci j y + (L : ℂ) • b.metric j y).PosSemidef
  upper : ∀ j y, y ∈ (a.e j).source →
    ((L : ℂ) • b.metric j y - b.chartRicci j y).PosSemidef
  pos : ∀ i, 0 < A + branch i * R / Fintype.card ι
  fraction : ∀ i, 3 / 4 * (A + branch i * R / Fintype.card ι) ^ Fintype.card ι ≤
    (A - L) ^ Fintype.card ι

section Choice
variable [CompactSpace M] (b : a.Potential)

def contactL : ℝ := (b.chartRicci_bounds b).choose

theorem eventually_contactSize (R : ℝ) :
    ∀ᶠ A in atTop, b.ContactSize A R b.contactL := by
  obtain ⟨hl, bound⟩ := (b.chartRicci_bounds b).choose_spec
  have both := eventually_all.mpr fun i =>
    Contact.eventually_volume_lower (Fintype.card ι) b.contactL (branch i * R / Fintype.card ι)
  exact both.mono fun _ h => ⟨hl, (h true).2.2, fun j y hy => (bound j y hy).1,
    fun j y hy => (bound j y hy).2, fun i => (h i).1, fun i => (h i).2.1⟩

/-- A choice on the fixed background before any obstacle or time interval. -/
def contactA (R : ℝ) : ℝ := (b.eventually_contactSize R).exists.choose

theorem contactSize (R : ℝ) : b.ContactSize (b.contactA R) R b.contactL :=
  (b.eventually_contactSize R).exists.choose_spec

end Choice

namespace ContactSize

variable {b : a.Potential} {A R L : ℝ} (h : b.ContactSize A R L)

include h

private theorem signed_lower (i : Bool) (j : κ) (y : ι → ℂ) (hy : y ∈ (a.e j).source) :
    (b.baseForm L (branch i) j y).PosSemidef := by
  cases i
  · simpa [baseForm, branch, sub_eq_add_neg] using h.upper j y hy
  · simpa [baseForm, branch, add_comm] using h.lower j y hy

theorem form_pos (i : Bool) (j : κ) (y : ι → ℂ) (hy : y ∈ (a.e j).source) :
    (b.baseForm A (branch i) j y).PosDef :=
  Contact.volume_posDef h.lt (b.positive j y hy) (h.signed_lower i j y hy)

theorem lowerA (j : κ) (y : ι → ℂ) (hy : y ∈ (a.e j).source) :
    (b.chartRicci j y + (A : ℂ) • b.metric j y).PosSemidef := by
  simpa [baseForm, branch, add_comm] using (h.form_pos true j y hy).posSemidef

theorem upperA (j : κ) (y : ι → ℂ) (hy : y ∈ (a.e j).source) :
    ((A : ℂ) • b.metric j y - b.chartRicci j y).PosSemidef := by
  simpa [baseForm, branch, sub_eq_add_neg] using (h.form_pos false j y hy).posSemidef

theorem det_lower (i : Bool) (x : M) :
    (A - L) ^ Fintype.card ι ≤ b.detRatio (b.baseForm A (branch i)) x := by
  have hy := a.point_mem x
  apply (le_div_iff₀ (Complex.pos_iff.mp (b.metric_det_pos hy)).1).mpr
  exact Contact.det_volume_lower h.lt (b.positive _ _ hy) (h.signed_lower i _ _ hy)

end ContactSize
end Kahler.ComplexCover.Potential
