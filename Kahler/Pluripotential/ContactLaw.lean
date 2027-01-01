module

public import Kahler.UpperEnvelope
public import Kahler.TestForm
public import Kahler.Pluripotential.ContactRebase

/-! # The contact-set formula and changes of the obstacle

These external hypotheses concern one background. They require
smooth Kähler forms, identification of the upper tests with psh
functions and a realization of the Monge–Ampère measure in the
same units as the reference probability.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M] [Fintype κ]
  [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}
  (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (θ : κ → (ι → ℂ) → Matrix ι ι ℂ) (MA : (M → ℝ) → Measure M)

/-- The last field is the restriction identity of Di Nezza–Trapani,
Theorem 1, applied to C² obstacles. Support on the coincidence set
is used separately, only for an envelope. -/
structure ContactIdentity : Prop where
  supported : ∀ f w, a.Twice f → a.IsUpperEnvelope θ f w →
    MA w = (MA w).restrict {x | w x = f x}
  restricted : ∀ f w, a.Twice f → Continuous w → a.UpperTest θ w → w ≤ f →
    (MA w).restrict {x | w x = f x} = b.formVolume ν (a.testForm θ f) {x | w x = f x}

/-- The unscaled form also needs existence and the mass of
continuous admissible potentials. -/
structure ContactLaw : Prop extends b.ContactIdentity ν θ MA where
  envelope : ∀ f, a.Twice f → ∃ w, a.IsUpperEnvelope θ f w
  full : ∀ w, Continuous w → a.UpperTest θ w →
    MA w univ = b.formVolume ν θ univ univ

theorem formVolume_congr {η : κ → (ι → ℂ) → Matrix ι ι ℂ} (D : Set M)
    (eq : ∀ i y, y ∈ (a.e i).source → θ i y = η i y) :
    b.formVolume ν θ D = b.formVolume ν η D := by
  unfold formVolume
  congr 1
  funext x
  rw [detRatio, detRatio, eq _ _ (a.point_mem x)]

namespace ContactIdentity
variable {b ν θ MA} {f w : M → ℝ}

theorem formula (law : b.ContactIdentity ν θ MA) (hf : a.Twice f) (hw : a.IsUpperEnvelope θ f w) :
    MA w = b.formVolume ν (a.testForm θ f) {x | w x = f x} :=
  (law.supported f w hf hw).trans (law.restricted f w hf hw.cont hw.test hw.le)


/-- Positive affine changes preserve the coincidence set. The
determinant gives the full power of the scaling factor, even if
the touching form is singular. -/
theorem affine {c : ℝ} (law : b.ContactIdentity ν (fun i y => (c : ℂ) • θ i y) MA)
    (hf : a.Twice f) (hw : a.IsUpperEnvelope θ f w) (hc : 0 < c) (s : ℝ) :
    MA (fun x => c * w x - s) =
      ENNReal.ofReal (c ^ Fintype.card ι) • b.formVolume ν (a.testForm θ f) {x | w x = f x} := by
  rw [law.formula (hf.affine c s) (hw.affine hc s)]
  have eq : {x | c * w x - s = c * f x - s} = {x | w x = f x} := by
    ext x
    simp only [mem_ofPred_eq, sub_left_inj, mul_right_inj' hc.ne']
  rw [eq, ← b.formVolume_scale ν _ _ hc.le]
  exact b.formVolume_congr ν _ _ fun _ _ hy => hf.testForm_affine θ c s hy

end ContactIdentity
end Kahler.ComplexCover.Potential
