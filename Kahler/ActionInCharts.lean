module

public import Kahler.TranslationSmooth
public import Kahler.InverseJet
public import Kahler.LinearizedPotential

/-! # Evaluating a real change of coordinates in two charts

The source and target chart need not coincide. Choose a single compact
source neighborhood valid for all nearby parameters. The evaluation
point of the inverse jet moves with the forward translation.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Set Filter Metric Function ComplexHessian ComplexCoordinates
open scoped ContDiff Topology Matrix.Norms.Operator

variable {I κ M P : Type*} [Fintype I] [TopologicalSpace M]
  {a : ComplexCover I κ M}
  {σ : P → M ≃ₜ M} {i j : κ} {p : P} {z : I → ℂ}

local notation "W" => I → ℂ

def actionInChart (a : ComplexCover I κ M) (σ : P → M ≃ₜ M) (i j : κ) (p : P) (z : W) : W :=
  (a.e j).symm (σ p (a.e i z))

theorem action_patch [TopologicalSpace P] (cont : Continuous (fun q : P × M => σ q.1 q.2))
    (hi : z ∈ (a.e i).source) (hj : σ p (a.e i z) ∈ (a.e j).target) :
    ∃ D : Set W, IsCompact D ∧ D ⊆ (a.e i).source ∧ D ∈ 𝓝 z ∧
      ∀ᶠ b in 𝓝 p, ∀ x ∈ D, σ b (a.e i x) ∈ (a.e j).target := by
  have e : ContinuousAt (fun q : P × W => σ q.1 (a.e i q.2)) (p,z) :=
    cont.continuousAt.comp (f := fun q : P × W => (q.1,a.e i q.2))
      (continuousAt_fst.prodMk ((a.e i).continuousAt hi |>.comp continuousAt_snd))
  obtain ⟨U,hU,V,hV,inc⟩ := mem_nhds_prod_iff.mp
    (e.preimage_mem_nhds ((a.e j).open_target.mem_nhds hj))
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem ((a.e i).open_source.mem_nhds hi) hV)
  refine ⟨closedBall z r, isCompact_closedBall _ _, fun _ hx => (h hx).1, closedBall_mem_nhds z hr, ?_⟩
  filter_upwards [hU] with b hb
  exact fun x hx => inc (show (b,x) ∈ U ×ˢ V from ⟨hb,(h hx).2⟩)


local notation "φ" => actionInChart a σ i j
local notation "ψ" => actionInChart a (fun b => Homeomorph.symm (σ b)) j i

theorem actionInChart_mem (hj : σ p (a.e i z) ∈ (a.e j).target) :
    φ p z ∈ (a.e j).source := (a.e j).map_target hj

theorem actionInChart_apply (hj : σ p (a.e i z) ∈ (a.e j).target) :
    a.e j (φ p z) = σ p (a.e i z) := (a.e j).right_inv hj

theorem actionInChart_back (hi : z ∈ (a.e i).source) (hj : σ p (a.e i z) ∈ (a.e j).target) :
    (σ p).symm (a.e j (φ p z)) ∈ (a.e i).target := by
  rw [actionInChart_apply hj, Homeomorph.symm_apply_apply]
  exact (a.e i).map_source hi

variable [DecidableEq I] [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem hessian_through_inverse {v w : M → ℝ} (eq : ∀ x, w x = v ((σ p).symm x))
    (hv : a.Twice v) (reg : a.SmoothAction (fun b => (σ b).symm))
    (hi : z ∈ (a.e i).source) (hj : σ p (a.e i z) ∈ (a.e j).target) :
    a.hessian w j (φ p z) = inverseHessian
      ((fderiv ℝ (v ∘ a.e i) z, fderiv ℝ (fderiv ℝ (v ∘ a.e i)) z),
       (fderiv ℝ (ψ p) (φ p z), fderiv ℝ (fderiv ℝ (ψ p)) (φ p z))) := by
  have src := actionInChart_mem hj
  have back := actionInChart_back hi hj
  have left : ψ p (φ p z) = z := by
    change (a.e i).symm ((σ p).symm (a.e j (φ p z))) = z
    rw [actionInChart_apply hj, Homeomorph.symm_apply_apply,(a.e i).left_inv hi]
  have inv : ContDiffAt ℝ 2 (ψ p) (φ p z) :=
    ((reg p j i _ src back).comp (f := fun y : W => (p,y)) (φ p z)
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  rw [← gram_eq_inverseHessian_of_eq left ((hv i).contDiffAt ((a.e i).open_source.mem_nhds hi)) inv]
  apply gram_congr
  have ct := (σ p).symm.continuous.continuousAt.comp ((a.e j).continuousAt src)
  filter_upwards [ct.eventually ((a.e i).open_target.eventually_mem back)] with y hy
  exact congrArg Complex.ofReal ((eq _).trans (congrArg v ((a.e i).right_inv hy).symm))

end Kahler.ComplexCover

