module

public import PCF.Equation.Poisson.CanonicalKernel
public import PCF.Equation.Poisson.CanonicalRicci
public import PCF.ShortTime.Normalization
public import Kahler.ConstantSplitting

/-! # Poisson data in fixed coordinates modulo constants

Evaluation at a fixed point chooses representatives of the quotient.
The moving probability determines the compatible right-hand side before
solving the scalar equation. The energy gauge fixes the pressure itself.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory
open scoped ContDiff

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)

def proj (x₀ : X) : F →L[ℝ] (c.ev x₀).ker :=
  ConstantSplitting.projection (c.ev_unit x₀)

omit [CompactSpace X] in
theorem ev_proj (x₀ : X) (f : F) (x : X) :
    c.ev x (c.proj x₀ f) = c.ev x f - c.ev x₀ f := by
  rw [proj, ConstantSplitting.projection_val, map_sub, map_smul, c.ev_unit, smul_eq_mul, mul_one]

def projectedLap (x₀ : X) (u : E) : E →L[ℝ] (c.ev x₀).ker :=
  (c.proj x₀).comp (c.lap u)

def projectedRicci (x₀ : X) (u : E) : (c.ev x₀).ker :=
  c.proj x₀ (c.canonicalRicci u)

theorem smooth_projectedLap (x₀ : X) : ContDiffOn ℝ ∞ (c.projectedLap x₀) c.domain :=
  (contDiffOn_const (c := c.proj x₀)).clm_comp c.smooth_lap

theorem smooth_projectedRicci (x₀ : X) : ContDiffOn ℝ ∞ (c.projectedRicci x₀) c.domain :=
  (c.proj x₀).contDiff.comp_contDiffOn c.smooth_canonicalRicci

theorem projectedLap_unit (x₀ : X) {u : E} (hu : u ∈ c.domain) :
    c.projectedLap x₀ u c.unit = 0 := by
  let := c.completeStrong
  rw [projectedLap, ContinuousLinearMap.comp_apply, c.lap_unit hu, map_zero]

variable [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

def gauge : PCF.ParabolicTheory.Normalization c.domain c.unit :=
  PCF.ParabolicTheory.Normalization.energy (c.family.b.probability ν) (c.scalar.comp ι)
    (c.scalar ∘ c.canonicalLog) c.scalar_unit
    (fun u hu => c.scalar.contDiff.contDiffAt.comp u
      (c.smooth_canonicalLog.contDiffAt (c.open_domain.mem_nhds hu)))

/-- Solvability is tested on the original scalar function space. -/
def SolvableAt (u : E) : Prop :=
  ∀ f : F, c.integralAt ν u (c.scalar f) = 0 → ∃ v, c.lap u v = f

def Solvable : Prop := ∀ u ∈ c.domain, c.SolvableAt ν u

theorem mean_unit {u : E} (hu : u ∈ c.domain) :
    ((c.integralAt ν u).comp c.scalar) (ι c.unit) = 1 := by
  let := c.completeStrong
  rw [ContinuousLinearMap.comp_apply, c.scalar_unit, c.integral_one ν hu]

/-- The quotient coordinate is fixed, only the scalar component varies. -/
def movingSplit (x₀ : X) {u : E} (hu : u ∈ c.domain) : F ≃L[ℝ] (c.ev x₀).ker × ℝ :=
  ConstantSplitting.split (c.ev_unit x₀) (c.mean_unit ν hu)

theorem movingSplit_apply (x₀ : X) {u : E} (hu : u ∈ c.domain) (f : F) :
    c.movingSplit ν x₀ hu f = (c.proj x₀ f, c.integralAt ν u (c.scalar f)) :=
  ConstantSplitting.split_apply (c.ev_unit x₀) (c.mean_unit ν hu) f

theorem movingSplit_symm_proj (x₀ : X) {u : E} (hu : u ∈ c.domain) (f : F) :
    (c.movingSplit ν x₀ hu).symm (c.proj x₀ f, 0) =
      f - c.integralAt ν u (c.scalar f) • ι c.unit :=
  ConstantSplitting.split_symm_projection (c.ev_unit x₀) (c.mean_unit ν hu) f

theorem movingSplit_lap (x₀ : X) {u : E} (hu : u ∈ c.domain) (v : E) :
    c.movingSplit ν x₀ hu (c.lap u v) = (c.projectedLap x₀ u v, 0) := by
  let := c.completeStrong
  rw [c.movingSplit_apply, c.integral_lap ν hu]
  rfl

include ν in
theorem projectedLap_kernel (x₀ : X) {u : E} (hu : u ∈ c.domain) (v : E)
    (hv : c.projectedLap x₀ u v = 0) : ∃ t : ℝ, v = t • c.unit := by
  let := c.completeStrong
  obtain ⟨k,hk⟩ := (ConstantSplitting.projection_eq_zero_iff (c.ev_unit x₀) (c.lap u v)).mp hv
  exact c.lap_kernel ν hu v k hk

theorem solvableAt_iff_onto (x₀ : X) {u : E} (hu : u ∈ c.domain) :
    c.SolvableAt ν u ↔ Function.Surjective (c.projectedLap x₀ u) := by
  constructor
  · intro sol y
    obtain ⟨f,hf⟩ := (c.movingSplit ν x₀ hu).surjective (y,0)
    rw [c.movingSplit_apply] at hf
    obtain ⟨v,hv⟩ := sol f (congrArg Prod.snd hf)
    exact ⟨v,(congrArg (c.proj x₀) hv).trans (congrArg Prod.fst hf)⟩
  · intro onto f hf
    obtain ⟨v,hv⟩ := onto (c.proj x₀ f)
    refine ⟨v,(c.movingSplit ν x₀ hu).injective ?_⟩
    rw [c.movingSplit_lap, c.movingSplit_apply, hv, hf]

theorem solvable_iff_onto (x₀ : X) :
    c.Solvable ν ↔ ∀ u ∈ c.domain, Function.Surjective (c.projectedLap x₀ u) :=
  forall_congr' fun _ => forall_congr' fun hu => c.solvableAt_iff_onto ν x₀ hu

def poisson (x₀ : X) (sol : c.Solvable ν) :
    PCF.ParabolicTheory.Poisson E (c.ev x₀).ker where
  U := c.domain
  op := c.open_domain
  one := c.unit
  lap := c.projectedLap x₀
  rhs := c.projectedRicci x₀
  gauge := (c.gauge ν).value
  constants _ hu := c.projectedLap_unit x₀ hu
  kernel _ hu := c.projectedLap_kernel ν x₀ hu
  onto := (c.solvable_iff_onto ν x₀).mp sol
  shift := (c.gauge ν).shift
  smoothLap _ hu := (c.smooth_projectedLap x₀).contDiffAt (c.open_domain.mem_nhds hu)
  smoothRhs _ hu := (c.smooth_projectedRicci x₀).contDiffAt (c.open_domain.mem_nhds hu)
  smoothGauge := (c.gauge ν).smooth

end PCF.Flow.CoverChart
