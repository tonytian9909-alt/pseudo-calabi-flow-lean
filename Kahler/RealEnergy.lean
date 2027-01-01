module

public import Kahler.CoverEnergy
public import Kahler.RiemannianVolume
public import Kahler.RealDifferential

/-! # The real Dirichlet integral in probability units

The operator norm of the differential and the normalized Riemannian volume
are intrinsic. Switching to the complex gradient costs exactly two, even
for the first-order tests used by the moving inequalities.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Bundle
open scoped Manifold

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (b : a.Potential) {f : X → ℝ}

local notation "J" => 𝓘(ℝ, (ι → ℂ))

private theorem op_norm_scale {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (d : ℝ) (D : Y →L[ℝ] ℝ) : ‖d • D‖ = |d| * ‖D‖ := by
  rw [norm_smul, Real.norm_eq_abs]

theorem continuous_differentialNorm
    (hf : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) :
    Continuous (b.differentialNorm f) := by
  rw [funext (b.differentialNorm_eq_of_charts le_rfl hf)]
  exact continuous_const.mul (b.continuous_length hf)

/-- The same scalar chain rule controls affine normalizations and
integer powers of centered tests. -/
theorem differentialNorm_comp
    (hf : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) (x : X)
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {d : ℝ} (hdG : HasDerivAt G d (f x)) :
    b.differentialNorm (G ∘ f) x = |d| * b.differentialNorm f x := by
  let := a.realAtlas
  let := b.tangentMetric
  let D (g : X → ℝ) := (tangentSpaceCastModel 𝓘(ℝ) (g x)).toContinuousLinearMap.comp
    (mfderiv J 𝓘(ℝ) g x)
  let g := G ∘ f
  have hg (i) : ContDiffOn ℝ 1 (g ∘ a.e i) (a.e i).source :=
    hG.comp_contDiffOn (hf i)
  have hd : DifferentiableAt ℝ (f ∘ a.e (a.index x)) (a.point x) :=
    ((hf _).contDiffAt ((a.e _).open_source.mem_nhds (a.point_mem x))).differentiableAt one_ne_zero
  have eq : D g = d • D f := by
    ext v
    change tangentSpaceCastModel 𝓘(ℝ) (g x) (mfderiv J 𝓘(ℝ) g x v) =
      d * tangentSpaceCastModel 𝓘(ℝ) (f x) (mfderiv J 𝓘(ℝ) f x v)
    rw [mfderiv_apply_of_charts le_rfl hg, mfderiv_apply_of_charts le_rfl hf]
    have der := hdG.comp_hasFDerivAt_of_eq _ hd.hasFDerivAt
      (show f x = (f ∘ a.e (a.index x)) (a.point x) by rw [Function.comp_apply, a.point_eq])
    change fderiv ℝ (G ∘ f ∘ a.e (a.index x)) (a.point x) _ = _
    rw [der.fderiv]
    rfl
  change ‖D g‖ = |d| * ‖D f‖
  rw [eq, op_norm_scale]

theorem differentialNorm_affine
    (hf : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) (d c : ℝ) (x : X) :
    b.differentialNorm (fun y => d * (f y - c)) x = |d| * b.differentialNorm f x := by
  exact b.differentialNorm_comp hf x (G := fun t => d * (t - c))
    (contDiff_const.mul (contDiff_id.sub contDiff_const)) (by
      simpa only [mul_one] using ((hasDerivAt_id' (f x)).sub_const c).const_mul d)

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X]

def realEnergy (f : X → ℝ) : ℝ :=
  ∫ x, b.differentialNorm f x ^ 2 ∂b.riemannianProbability

theorem realEnergy_affine
    (hf : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) (d c : ℝ) :
    b.realEnergy (fun y => d * (f y - c)) = d^2 * b.realEnergy f := by
  unfold realEnergy
  simp_rw [b.differentialNorm_affine hf d c, mul_pow, sq_abs]
  rw [integral_const_mul]

variable [CompactSpace X] [Nonempty X] (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem energy_riemannian (v : b.SameClass) :
    (b.energyFamily w ν v).volume = v.val.riemannianProbability :=
  (b.energy_volume w ν v).trans (v.val.probability_eq_riemannian ν)

theorem realEnergy_eq (v : b.SameClass)
    (hf : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) :
    v.val.realEnergy f = 2 * (b.energyFamily w ν v).energy f := by
  rw [realEnergy, ← b.energy_riemannian w ν v, MovingSlice.energy, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change v.val.differentialNorm f x ^ 2 = 2 * v.val.length f x ^ 2
  rw [v.val.differentialNorm_eq_of_charts le_rfl hf, mul_pow, Real.sq_sqrt zero_le_two]

end Kahler.ComplexCover.Potential
