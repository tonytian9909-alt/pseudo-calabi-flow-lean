module

public import Kahler.Pluripotential.ContactBackground
public import Kahler.CoverRicciShift
public import Kahler.FormPotential

/-! # Smooth local potentials for the two contact backgrounds

The primitive and change of frame are valid for arbitrary real
coefficients. The choice of the two signs and the positive normalization
factor enter only when assembling positive Kähler potentials.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set Matrix ComplexCoordinates ComplexHessian
open PotentialChart (complexify smooth_complexify)
open scoped ContDiff ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) {i j : κ} {y : ι → ℂ}

theorem logVolume_smooth (hb : b.Smooth) (i : κ) :
    ContDiffOn ℝ ∞ (b.logVolume i) (a.e i).source := by
  intro y hy
  have d := b.smooth_logDet_of (m := ∞) (by simp) hy (hb i)
  have h := d.congr_of_eventuallyEq (b.logVolume_germ hy)
  simpa only [Function.comp_def, Complex.reCLM_apply, complexify, Complex.ofReal_re] using
    (Complex.reCLM.contDiff.contDiffAt.comp y h).contDiffWithinAt (s := (a.e i).source)

/-- Ricci is minus the complex Hessian of log det. -/
def basePrimitive (A s : ℝ) (i : κ) (y : ι → ℂ) : ℝ :=
  A * b.v i y - s * b.logVolume i y

theorem basePrimitive_smooth (hb : b.Smooth) (A s : ℝ) (i : κ) :
    ContDiffOn ℝ ∞ (b.basePrimitive A s i) (a.e i).source :=
  (contDiffOn_const.mul (hb i)).sub (contDiffOn_const.mul (b.logVolume_smooth hb i))

theorem basePrimitive_gram (hb : b.Smooth) (A s : ℝ) (i : κ) (y : ι → ℂ)
    (hy : y ∈ (a.e i).source) :
    gram X Y (complexify (b.basePrimitive A s i)) y = b.baseForm A s i y := by
  have d := (smooth_complexify (b.logVolume_smooth hb i)).contDiffAt ((a.e i).open_source.mem_nhds hy)
  have lin := gram_real_linear X Y A (-s) ((b.smooth_at hy).of_le (by decide))
    (d.of_le (by simp))
  simp only [neg_mul, ← sub_eq_add_neg, neg_smul,gram_congr X Y (b.logVolume_germ hy)] at lin
  simp only [baseForm,chartRicci,Complex.coe_smul,smul_neg,← sub_eq_add_neg]
  exact lin

theorem baseForm_transition (A s : ℝ) (hi : y ∈ (a.e i).source)
    (hj : a.e i y ∈ (a.e j).target) :
    b.baseForm A s i y = jac (a.tr i j) y * b.baseForm A s j (a.tr i j y) *
      (jac (a.tr i j) y)ᴴ := by
  rw [baseForm,baseForm,b.congruence hi hj,b.chartRicci_transition hi hj]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem baseForm_localGram (hb : b.Smooth) (A s : ℝ) : a.LocalGram (b.baseForm A s) :=
  fun i _ hy => ⟨_,b.basePrimitive A s i,(a.e i).open_source,hy,Subset.rfl,
    b.basePrimitive_smooth hb A s i,b.basePrimitive_gram hb A s i⟩

/-- Scaling commutes with both terms, also for a zero or negative coefficient. -/
theorem baseForm_scale (A s c : ℝ) (i : κ) (y : ι → ℂ) :
    b.baseForm (c*A) (c*s) i y = (c : ℂ) • b.baseForm A s i y := by
  simp only [baseForm,Complex.ofReal_mul,smul_add,smul_smul]

def scaledBasePrimitive (A s c : ℝ) := b.basePrimitive (c*A) (c*s)

theorem scaledBasePrimitive_eq (A s c : ℝ) (i : κ) (y : ι → ℂ) :
    b.scaledBasePrimitive A s c i y = c * b.basePrimitive A s i y := by
  simp only [scaledBasePrimitive,basePrimitive,mul_sub,mul_assoc]

theorem scaledBasePrimitive_smooth (hb : b.Smooth) (A s c : ℝ) (i : κ) :
    ContDiffOn ℝ ∞ (b.scaledBasePrimitive A s c i) (a.e i).source :=
  b.basePrimitive_smooth hb (c*A) (c*s) i

theorem scaledBasePrimitive_gram (hb : b.Smooth) (A s c : ℝ) (i : κ) (y : ι → ℂ)
    (hy : y ∈ (a.e i).source) :
    gram X Y (complexify (b.scaledBasePrimitive A s c i)) y = (c : ℂ) • b.baseForm A s i y :=
  (b.basePrimitive_gram hb (c*A) (c*s) i y hy).trans (b.baseForm_scale A s c i y)

theorem scaledBaseForm_transition (A s c : ℝ) (hi : y ∈ (a.e i).source)
    (hj : a.e i y ∈ (a.e j).target) :
    (c : ℂ) • b.baseForm A s i y =
      jac (a.tr i j) y * ((c : ℂ) • b.baseForm A s j (a.tr i j y)) * (jac (a.tr i j) y)ᴴ := by
  simp only [← b.baseForm_scale]
  exact b.baseForm_transition _ _ hi hj

/-- The tensor law makes the differences of these actual primitives
pluriharmonic on every overlap. -/
def basePotentialOfPos (hb : b.Smooth) (A s : ℝ)
    (pos : ∀ i y, y ∈ (a.e i).source → (b.baseForm A s i y).PosDef) : a.Potential :=
  ((b.baseForm_localGram hb A s).form pos (b.baseForm_transition A s)).potentialOfGram
    pos (b.basePrimitive A s) (fun i => (b.basePrimitive_smooth hb A s i).of_le (by simp))
    (fun i _ hy => b.basePrimitive_gram hb A s i _ hy)

namespace ContactSize
variable {b} {A R L c : ℝ} (h : b.ContactSize A R L)

def basePotential (hb : b.Smooth) (sign : Bool) : a.Potential :=
  b.basePotentialOfPos hb A (branch sign) (h.form_pos sign)

theorem basePotential_smooth (hb : b.Smooth) (sign : Bool) : (h.basePotential hb sign).Smooth :=
  b.basePrimitive_smooth hb A (branch sign)

theorem basePotential_metric (hb : b.Smooth) (sign : Bool) (i : κ) (y : ι → ℂ)
    (hy : y ∈ (a.e i).source) :
    (h.basePotential hb sign).metric i y = b.baseForm A (branch sign) i y :=
  b.basePrimitive_gram hb A (branch sign) i y hy

include h in
theorem scaled_form_pos (sign : Bool) (hc : 0 < c) (i : κ) (y : ι → ℂ)
    (hy : y ∈ (a.e i).source) :
    ((c : ℂ) • b.baseForm A (branch sign) i y).PosDef := by
  rw [Complex.coe_smul]
  exact (h.form_pos sign i y hy).smul hc

def scaledBasePotential (hb : b.Smooth) (sign : Bool) (hc : 0 < c) : a.Potential :=
  b.basePotentialOfPos hb (c*A) (c*branch sign) fun i y hy => by
    rw [b.baseForm_scale]
    exact h.scaled_form_pos sign hc i y hy

theorem scaledBasePotential_smooth (hb : b.Smooth) (sign : Bool) (hc : 0 < c) :
    (h.scaledBasePotential hb sign hc).Smooth :=
  b.scaledBasePrimitive_smooth hb A (branch sign) c

theorem scaledBasePotential_metric (hb : b.Smooth) (sign : Bool) (hc : 0 < c)
    (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) :
    (h.scaledBasePotential hb sign hc).metric i y = (c : ℂ) • b.baseForm A (branch sign) i y :=
  b.scaledBasePrimitive_gram hb A (branch sign) c i y hy

end ContactSize
end Kahler.ComplexCover.Potential
