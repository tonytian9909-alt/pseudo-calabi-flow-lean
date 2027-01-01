module

public import Kahler.FormPotentials
public import Kahler.LocalKahlerRegularity
public import Kahler.SmoothKahlerPath
public import Kahler.PerturbedForm
import Kahler.RealDifferential

/-! # Other forms on the fixed atlas of primitives

The domains are chosen once from the original background. A second
form, for example a rescaling of the first one, need only agree with
its given representative inside those same domains.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form
open Set
open scoped ContDiff Manifold

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} {f g : M → ℝ} {φ : ℝ → M → ℝ}

theorem smoothPotential_charts_iff {d : ℝ} :
    G.smoothPotential d f ↔ a.SmoothScalar f ∧ G.positivePerturbation (d⁻¹ • f) := by
  let := a.realAtlas
  exact and_congr_left' ⟨fun hf i => contMDiffOn_iff_contDiffOn.mp
    (hf.comp_contMDiffOn (a.contMDiffOn_param_smooth i)),contMDiff_of_charts⟩

theorem smoothPotential.charts {d : ℝ} (hf : G.smoothPotential d f) : a.SmoothScalar f :=
  (smoothPotential_charts_iff.mp hf).1

theorem SmoothPath.smoothPotential (p : G.SmoothPath φ) (t : ℝ) :
    G.smoothPotential 1 (φ t) := by
  rw [smoothPotential_charts_iff, inv_one, one_smul]
  exact ⟨p.slice t,p.positive t⟩

theorem smoothPath_charts_iff : G.SmoothPath φ ↔
    (∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (ι → ℂ) => φ z.1 (a.e i z.2))
      (univ ×ˢ (a.e i).source)) ∧ ∀ t, G.smoothPotential 1 (φ t) := by
  let := a.realAtlas
  refine ⟨fun p => ⟨p.charts,p.smoothPotential⟩,fun ⟨reg,pos⟩ => ⟨?_,?_⟩⟩
  · rw [← contMDiffOn_univ, ← univ_prod_univ]
    exact (a.joint_contMDiffOn_iff le_rfl univ (Function.uncurry φ)).mpr reg
  · intro t
    simpa only [inv_one,one_smul] using (smoothPotential_charts_iff.mp (pos t)).2

namespace LocallyKahler
open Matrix ComplexCoordinates
open scoped ComplexOrder
variable [CompactSpace M]

def Restricts (h : G.LocallyKahler) (S : a.Form) (T : h.atlas.Form) : Prop :=
  ∀ j y, y ∈ (h.atlas.e j).source → T.coeff j y = S.coeff (h.old j) y

theorem restricts_metric (h : G.LocallyKahler) : h.Restricts G (Form.metric h.potential) :=
  fun _ _ hy => h.metric hy

namespace Restricts
variable {h : G.LocallyKahler} {S : a.Form} {T : h.atlas.Form}
  (r : h.Restricts S T) {f : M → ℝ} {φ : ℝ → M → ℝ}

include r

theorem recover {i : κ} {j : h.centers} {y : ι → ℂ}
    (hy : y ∈ (a.e i).source) (hj : a.e i y ∈ (h.atlas.e j).target) :
    S.coeff i y = jac (a.tr i (h.old j)) y *
      T.coeff j (a.tr i (h.old j) y) * (jac (a.tr i (h.old j)) y)ᴴ := by
  have src : a.tr i (h.old j) y ∈ (h.atlas.e j).source := (h.atlas.e j).map_target hj
  rw [r j _ src]
  exact S.change hy (h.target hj)

theorem addHessian (sf : a.SmoothScalar f) :
    h.Restricts (S.addHessian sf) (T.addHessian (h.compatible.smoothScalar_iff.mpr sf)) := by
  intro j y hy
  change T.coeff j y + h.atlas.hessian f j y = S.coeff (h.old j) y + a.hessian f (h.old j) y
  rw [r j y hy]
  rfl

theorem positive_iff :
    (∀ j y, y ∈ (h.atlas.e j).source → (T.coeff j y).PosDef) ↔
      ∀ i y, y ∈ (a.e i).source → (S.coeff i y).PosDef := by
  constructor
  · intro pos i y hy
    obtain ⟨j,hj⟩ := h.atlas.covers (a.e i y)
    rw [r.recover hy hj]
    exact PosDef.mul_mul_conjTranspose_same (pos j _ ((h.atlas.e j).map_target hj))
      (vecMul_injective_of_isUnit
        ((jac _ _).isUnit_iff_isUnit_det.mpr (a.tr_unit hy (h.target hj))))
  · intro pos j y hy
    rw [r j y hy]
    exact pos _ _ (h.mem hy)

theorem positivePerturbation_iff (hf : a.SmoothScalar f) :
    T.positivePerturbation f ↔ S.positivePerturbation f :=
  (r.addHessian hf).positive_iff

theorem smoothPotential_iff {d : ℝ} :
    T.smoothPotential d f ↔ S.smoothPotential d f := by
  rw [smoothPotential_charts_iff,smoothPotential_charts_iff,h.compatible.smoothScalar_iff]
  exact and_congr_right fun hf => r.positivePerturbation_iff fun i =>
    contDiffOn_const.mul (hf i)

theorem smoothPath_iff : T.SmoothPath φ ↔ S.SmoothPath φ := by
  rw [smoothPath_charts_iff,smoothPath_charts_iff,h.compatible.joint_iff le_rfl univ φ]
  exact and_congr_right' (forall_congr' fun _ => r.smoothPotential_iff)

end Restricts
end LocallyKahler
end Kahler.ComplexCover.Form
