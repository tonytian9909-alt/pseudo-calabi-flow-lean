module

public import Kahler.RealFlux

/-! # A common curve for the cutoff derivatives

A complex flux specifies one real direction at the chart center.
Every cutoff is differentiated along the same line. The auxiliary
continuity lemma only uses local sections over the cutoff support.
-/

@[expose] public section
noncomputable section
namespace Kahler
open ComplexHessian MatrixCalculus Filter
open scoped Matrix.Norms.Operator Topology

variable {ι κ E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M]

namespace RealFlux
variable [Fintype ι] (X Y : ι → E) (B : ι → ι → E → ℂ)

/-- Sum the real components of the flux against their coordinate
directions at one point. No choice of basis in E is required. -/
def vector (z : E) : E :=
  ∑ k, components B k z • dirs X Y k

theorem fderiv_vector {u : E → ℝ} {z : E} (hu : DifferentiableAt ℝ u z) :
    fderiv ℝ u z (vector X Y B z) =
      (∑ j, ∑ i, dz (X i) (Y i) (fun y => (u y : ℂ)) z * B j i z).re := by
  rw [← along X Y hu, vector, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- q can be the inverse of a single coordinate map at the chosen
point. Only the germ of q and of each pullback is used. -/
theorem cutoff_curve {z : E} {q : E → M} {χ : κ → M → ℝ} {e : κ → ℝ}
    (hq : ContinuousAt q z) (hd : ∀ i, DifferentiableAt ℝ (χ i ∘ q) z)
    (he : ∀ i, (∑ j, ∑ l, dz (X l) (Y l) (fun y => (χ i (q y) : ℂ)) z *
      B j l z).re = e i) :
    ∃ γ : ℝ → M, γ 0 = q z ∧ ContinuousAt γ 0 ∧
      ∀ i, HasDerivAt (χ i ∘ γ) (e i) 0 := by
  let v := vector X Y B z
  let line := fun t : ℝ => z + t • v
  have h₀ : line 0 = z := by simp [line]
  have hl : HasDerivAt line v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z)
  refine ⟨q ∘ line, congrArg q h₀, hq.comp_of_eq hl.continuousAt h₀, fun i => ?_⟩
  have h : HasFDerivAt (χ i ∘ q) (fderiv ℝ (χ i ∘ q) z) (line 0) := by
    rw [h₀]
    exact (hd i).hasFDerivAt
  have hv : fderiv ℝ (χ i ∘ q) z v = e i := (fderiv_vector X Y B (hd i)).trans (he i)
  rw [← hv]
  exact h.comp_hasDerivAt 0 hl

/-- Continuity of the real contraction, in a fixed chart. -/
theorem continuousAt_pair {C : E → Matrix ι ι ℂ} {f : E → ℂ} {u : E → ℝ} {z : E}
    (hc : ContDiffAt ℝ 1 C z) (hf : ContDiffAt ℝ 2 f z) (hu : ContDiffAt ℝ 1 u z) :
    ContinuousAt (pair X Y C f u) z := by
  have h : ContDiffAt ℝ 1 (fun y => (u y : ℂ)) z := Complex.ofRealCLM.contDiff.contDiffAt.comp z hu
  unfold pair
  refine ContinuousAt.re (K := ℂ) (f := fun x => ∑ j, ∑ i,
    dz (X i) (Y i) (fun y => (u y : ℂ)) x * coeff X Y C f j i x)
      (ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0) ?_)
  apply ContDiffAt.sum
  intro j _
  apply ContDiffAt.sum
  exact fun i _ => (contDiff_dz (X i) (Y i) h (by norm_num)).mul
    ((coeff_smooth_at X Y hc hf j i).of_le (by norm_num))

end RealFlux

namespace Cutoff
variable {χ : M → ℝ}

/-- A derivative taken along any continuous curve vanishes away
from the topological support of the cutoff. -/
theorem derivative_zero {γ : ℝ → M} {e : ℝ} (h : γ 0 ∉ tsupport χ)
    (hc : ContinuousAt γ 0) (hd : HasDerivAt (χ ∘ γ) e 0) : e = 0 :=
  hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    ((notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto hc.tendsto))

variable [TopologicalSpace V] {U : Set V} {param : V → M}

/-- A local right inverse on the support suffices to transport
continuity. No global inverse or continuous extension is needed. -/
def Sections (χ : M → ℝ) (param : V → M) (U : Set V) : Prop :=
  ∀ x ∈ tsupport χ, ∃ r : M → V, r x ∈ U ∧ ContinuousAt r x ∧ param ∘ r =ᶠ[𝓝 x] id

theorem Sections.of_openPartialHomeomorph (p : OpenPartialHomeomorph V M)
    (h : tsupport χ ⊆ p.target) : Sections χ p p.source := by
  intro x hx
  refine ⟨p.symm, p.map_target (h hx), p.continuousAt_symm (h hx), ?_⟩
  filter_upwards [p.open_target.mem_nhds (h hx)] with y hy
  exact p.right_inv hy

theorem Sections.continuousAt {e : M → ℝ} (h : Sections χ param U)
    (hc : ∀ y ∈ U, ContinuousAt (e ∘ param) y) {x : M} (hx : x ∈ tsupport χ) :
    ContinuousAt e x := by
  obtain ⟨r, hr, cr, er⟩ := h x hx
  exact ((hc _ hr).comp cr).congr (er.fun_comp e)

theorem Sections.continuous {e : M → ℝ} (h : Sections χ param U)
    (hc : ∀ y ∈ U, ContinuousAt (e ∘ param) y)
    (he : ∀ x ∉ tsupport χ, e x = 0) : Continuous e := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ tsupport χ
  · exact h.continuousAt hc hx
  · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
    exact he y hy

end Cutoff
end Kahler
