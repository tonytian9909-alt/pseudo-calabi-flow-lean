module

public import Kahler.FormPotential
public import Kahler.SpeedDual
import Kahler.CauchyRiemann
import Kahler.GramLinear
import Kahler.HolomorphicSmooth
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic.NormNum

/-! # Smoothness of pluriharmonic differences

A C² function with zero complex Hessian has holomorphic first
Wirtinger derivatives. For real functions these recover the full
real differential. This gives regularity of any C² choice of local
potential once a smooth primitive is known near each point.
-/
@[expose] public section
namespace Kahler
open Set Matrix ComplexHessian ComplexCoordinates
open PotentialChart (complexify smooth_complexify)
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {U : Set (ι → ℂ)} {f g : (ι → ℂ) → ℝ}
local notation "W" => (ι → ℂ)

/-- Complex-valued pluriharmonic functions also have holomorphic ∂ components. -/
theorem holomorphic_dz_of_gram_zero {u : W → ℂ} (op : IsOpen U)
    (reg : ContDiffOn ℝ 2 u U) (zero : ∀ y ∈ U, gram X Y u y = 0) (i : ι) :
    DifferentiableOn ℂ (dz (X i) (Y i) u) U := by
  intro y hy
  have d := reg.contDiffAt (op.mem_nhds hy)
  have df := (contDiff_dz (X i) (Y i) d (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine (hasFDerivAt_of_dbar_zero df ?_).differentiableAt.differentiableWithinAt
  intro j
  rw [← dz_dbar _ _ _ _ d]
  exact congrArg (fun A : Matrix ι ι ℂ => A i j) (zero y hy)

/-- No positivity, compactness, or global primitive is required. -/
theorem smooth_of_gram_zero (op : IsOpen U) (reg : ContDiffOn ℝ 2 f U)
    (zero : ∀ y ∈ U, gram X Y (complexify f) y = 0) : ContDiffOn ℝ ∞ f U := by
  have sm (i : ι) : ContDiffOn ℝ ∞ (dz (X i) (Y i) (complexify f)) U :=
    (smooth_of_complex_differentiable op
      (holomorphic_dz_of_gram_zero op (smooth_complexify reg) zero i)).restrict_scalars ℝ
  rw [contDiffOn_infty_iff_fderiv_of_isOpen op, contDiffOn_clm_apply]
  refine ⟨reg.differentiableOn (by norm_num),fun v => ?_⟩
  have pair : ContDiffOn ℝ ∞ (fun y => v ⬝ᵥ ScalarHessian.grad X Y (complexify f) y) U :=
    ContDiffOn.sum fun i _ => contDiffOn_const.mul (sm i)
  exact (contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn pair)).congr
    fun y hy => fderiv_real_apply ((reg.contDiffAt (op.mem_nhds hy)).differentiableAt
      (by norm_num)) v

/-- A smooth comparison function need only have the same complex Hessian. -/
theorem smooth_of_gram_eq (op : IsOpen U) (reg : ContDiffOn ℝ 2 f U)
    (sm : ContDiffOn ℝ ∞ g U)
    (eq : EqOn (gram X Y (complexify g)) (gram X Y (complexify f)) U) :
    ContDiffOn ℝ ∞ f U := by
  have dg : ContDiffOn ℝ 2 g U := sm.of_le (by simp)
  have sub : ContDiffOn ℝ ∞ (f - g) U := by
    apply smooth_of_gram_zero (f := f - g) op (reg.sub dg)
    intro y hy
    have h : complexify (f - g) = complexify f - complexify g := by
      funext z
      exact Complex.ofReal_sub _ _
    rw [h,gram_sub X Y ((smooth_complexify reg).contDiffAt (op.mem_nhds hy))
      ((smooth_complexify dg).contDiffAt (op.mem_nhds hy)),eq hy,sub_self]
  exact (sub.add sm).congr fun z _ => (sub_add_cancel (f z) (g z)).symm

/-- The comparison potential and open neighbourhood may vary with the point. -/
theorem smooth_of_local_gram (reg : ContDiffOn ℝ 2 f U)
    (h : ∀ y ∈ U, ∃ (V : Set W) (g : W → ℝ),
      IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ g V ∧
        EqOn (gram X Y (complexify g)) (gram X Y (complexify f)) V) :
    ContDiffOn ℝ ∞ f U := by
  intro y hy
  obtain ⟨V,g,op,mem,sub,sm,eq⟩ := h y hy
  exact ((smooth_of_gram_eq op (reg.mono sub) sm eq).contDiffAt
    (op.mem_nhds mem)).contDiffWithinAt

namespace ComplexCover
variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M}
  {T : κ → (ι → ℂ) → Matrix ι ι ℂ}

theorem LocalGram.smooth_potential (h : a.LocalGram T) {f : κ → W → ℝ}
    (reg : ∀ i, ContDiffOn ℝ 2 (f i) (a.e i).source)
    (eq : ∀ i, EqOn (gram X Y (complexify (f i))) (T i) (a.e i).source) (i : κ) :
    ContDiffOn ℝ ∞ (f i) (a.e i).source := by
  apply smooth_of_local_gram (reg i)
  intro y hy
  obtain ⟨V,g,op,mem,sub,sm,e⟩ := h i y hy
  exact ⟨V,g,op,mem,sub,sm,fun _ hz => (e hz).trans (eq i (sub hz)).symm⟩

theorem LocalGram.smoothScalar {φ : M → ℝ} (h : a.LocalGram (a.hessian φ))
    (reg : a.Twice φ) : a.SmoothScalar φ :=
  h.smooth_potential (f := fun i => φ ∘ a.e i) reg (fun _ _ _ => rfl)

/-- A metric with local smooth primitives has smooth potentials in
the given gauges, including gauges initially known only to be C⁴. -/
theorem Potential.smooth_iff_localGram (b : a.Potential) :
    b.Smooth ↔ a.LocalGram b.metric :=
  ⟨fun hb => (Form.locallyKahler_metric hb).primitive,
    fun h => h.smooth_potential (f := b.v) (fun i => (b.smooth i).of_le (by norm_num))
      (fun _ _ _ => rfl)⟩

end ComplexCover
end Kahler
