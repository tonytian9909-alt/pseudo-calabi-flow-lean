module

public import Kahler.FiberEnergy
public import Kahler.FiberSublevel
public import Kahler.PlanarFiber
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A cutoff moment on the union of low-energy fibers

In Tian–Zheng Claim 5.15 each complex line is measured in Euclidean
area. The base may have any Haar normalization. The constant is
exactly the planar Sobolev constant for the chosen exponent.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set
open scoped ContDiff

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  {ν : Measure Y} [ν.IsAddHaarMeasure]

/-- The energy sublevel may vary with the cutoff. No uniform regularity
or size assumption on the individual sections of D is needed. -/
theorem fiber_sublevel_moment (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ : Y × ℂ → ℝ} {D : Set (Y × ℂ)},
      ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ p, 0 ≤ χ p) →
      MeasurableSet D → IsCompact (closure D) → tsupport χ ⊆ D →
      ∀ τ : ℝ, 0 ≤ τ →
        (∫ x in D ∩ {x | fiberEnergy χ n x.1 ≤ τ}, χ x ^ n ∂ν.prod volume) ≤
          C * τ * (ν.prod volume).real D := by
  obtain ⟨C,hC,plane⟩ := planar_fiber n hn
  refine ⟨C,hC,?_⟩
  intro χ D reg compact nn meas closed inside τ ht
  have pow : HasCompactSupport (fun x => χ x ^ n) :=
    compact.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_comp_subset (g := fun t : ℝ => t ^ n) (zero_pow (zero_lt_two.trans_le hn).ne') χ)
  have finite : (ν.prod (volume : Measure ℂ)) D ≠ ⊤ :=
    ne_top_of_le_ne_top closed.measure_lt_top.ne (measure_mono subset_closure)
  refine setIntegral_fiber_sublevel_of_nonneg meas finite
    (contDiff_fiberEnergy reg compact n).continuous.measurable
    ((reg.continuous.pow n).integrable_of_hasCompactSupport pow)
    (ae_of_all _ fun x => pow_nonneg (nn x) n) hC.le ht (ae_of_all _ fun y => ?_)
  let f : ℂ → ℝ := fun z => χ (y,z)
  let S := {z : ℂ | (y,z) ∈ D}
  have fiber : tsupport f ⊆ S := fun _ hz => inside
    (tsupport_comp_subset_preimage (f := fun z : ℂ => (y,z)) χ
      (continuous_const.prodMk continuous_id) hz)
  have sub : S ⊆ Prod.snd '' closure D := fun z hz => ⟨(y,z),subset_closure hz,rfl⟩
  have domain := closed.image continuous_snd
  have small : volume S ≠ ⊤ := ne_top_of_le_ne_top domain.measure_lt_top.ne (measure_mono sub)
  have support : HasCompactSupport f :=
    domain.of_isClosed_subset (isClosed_tsupport f) (fiber.trans sub)
  have smooth : ContDiff ℝ 1 f :=
    (reg.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  exact (plane smooth support (fun _ => nn _) small fiber).trans_eq
    (mul_right_comm C (volume.real S) (fiberEnergy χ n y))

end Kahler
