module

public import Kahler.Parabolic.ParabolicPerturbation
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # A local chart for the nonlinear pseudo-Calabi equation

Here H is the log density, P has the Chen–Zheng sign, and ι embeds the
domain E into F. Freeze only DH at a. The pressure term has no derivative
loss and is treated in E. All assertions concern the specified Banach
realization of the spatial operators.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory
open Filter Set Metric Kahler.Parabolic Kahler.WeightedPath
open scoped NNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Operator (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  ι : E →L[ℝ] F
  U : Set E
  H : E → F
  P : E → E

namespace Operator
variable {G : Operator E F} {a b : E} {T L C : ℝ} {x y : ℝ → E}
  {D : E →L[ℝ] F}

def velocity (G : Operator E F) (u : E) := G.H u - G.ι (G.P u)

/-- Continuous strong paths with continuously differentiable weak
realization. The identity at the initial time uses a right derivative. -/
structure Solution (G : Operator E F) (x : ℝ → E) (I : Set ℝ) : Prop where
  cont : ContinuousOn x I
  adm : MapsTo x I G.U
  deriv : ∀ t ∈ I, HasDerivWithinAt (fun r => G.ι (x r)) (G.velocity (x t)) I t

theorem Solution.restrict {I J : Set ℝ} (h : G.Solution x I) (sub : J ⊆ I) :
    G.Solution x J :=
  ⟨h.cont.mono sub, fun _ ht => h.adm (sub ht), fun t ht => (h.deriv t (sub ht)).mono sub⟩

def principal (G : Operator E F) (a : E) (D : E →L[ℝ] F) (_ : ℝ) (v : E) :=
  G.H (a+v) - D v

def lower (G : Operator E F) (a : E) (_ : ℝ) (v : E) := -G.P (a+v)

def forcing (G : Operator E F) (a : E) (D : E →L[ℝ] F) :=
  source G.ι (G.principal a D) (G.lower a) 0

theorem residual (G : Operator E F) (a : E) (D : E →L[ℝ] F) (x : ℝ → E) (t : ℝ) :
    D (x t) + G.forcing a D x t = G.velocity (a+x t) := by
  simp only [forcing, source, Pi.zero_apply, principal, lower, velocity, map_neg]
  abel

/-- The time horizon and both tolerances are fixed at the centre. -/
structure Chart (G : Operator E F) (a : E) (L : ℝ) where
  D : E →L[ℝ] F
  C : ℝ
  heat : Heat G.ι D L C
  ρ : ℝ
  pos : 0 < ρ
  inside : closedBall a ρ ⊆ G.U
  η : ℝ≥0
  M : ℝ≥0
  small : C * η ≤ 1/4
  log : ApproximatesLinearOn G.H D (closedBall a ρ) η
  pressure : LipschitzOnWith M G.P (closedBall a ρ)

/-- Strict differentiability gives the two-point remainder required by
(5.9). A pointwise first-order expansion would not suffice. -/
theorem chart_of_strict (h : Heat G.ι D L C) (op : G.U ∈ 𝓝 a)
    (hh : HasStrictFDerivAt G.H D a) {J : E →L[ℝ] E} (hp : HasStrictFDerivAt G.P J a) :
    Nonempty (G.Chart a L) := by
  have hc := h.pos
  let η : ℝ≥0 := ⟨1/(4*C), by positivity⟩
  have he : 0 < η := by change (0:ℝ) < 1/(4*C); positivity
  obtain ⟨V,hv,v⟩ := hh.approximates_deriv_on_nhds (Or.inr he)
  obtain ⟨W,hw,w⟩ := hp.approximates_deriv_on_nhds (Or.inr (one_pos : (0:ℝ≥0) < 1))
  obtain ⟨ρ,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem op (inter_mem hv hw))
  refine ⟨⟨D,C,h,ρ,hr,fun _ ht => (sub ht).1,η,‖J‖₊+1,?_,
    v.mono_set (fun _ ht => (sub ht).2.1),?_⟩⟩
  · change C * (1/(4*C)) ≤ 1/4
    exact le_of_eq (by field_simp)
  · exact (lipschitzOnWith_iff_restrict.mpr w.lipschitzWith).mono (fun _ ht => (sub ht).2.2)

namespace Chart
variable (c : G.Chart a L)

theorem perturbation (T : ℝ) :
    Perturbation (closedBall 0 c.ρ) T c.C c.η c.M (G.principal a c.D) (G.lower a) := by
  have m : MapsTo (fun z : ℝ × E => a+z.2) (Icc 0 T ×ˢ closedBall 0 c.ρ)
      (closedBall a c.ρ) := fun z hz => by simpa [mem_closedBall] using hz.2
  have ca : ContinuousOn (fun z : ℝ × E => a+z.2) (Icc 0 T ×ˢ closedBall 0 c.ρ) :=
    continuousOn_const.add continuousOn_snd
  have mem {v : E} (hv : v ∈ closedBall 0 c.ρ) : a+v ∈ closedBall a c.ρ := by
    simpa [mem_closedBall] using hv
  refine ⟨c.η.coe_nonneg,c.M.coe_nonneg,c.small,
    (c.log.continuousOn.comp ca m).sub (c.D.continuous.comp_continuousOn continuousOn_snd),
    (c.pressure.continuousOn.comp ca m).neg,?_,?_⟩
  · intro t _ v hv w hw
    have e := c.log _ (mem hv) _ (mem hw)
    rw [add_sub_add_left_eq_sub, map_sub] at e
    unfold principal
    rw [sub_sub_sub_comm]
    exact e
  · intro t _ v hv w hw
    have e := lipschitzOnWith_iff_norm_sub_le.mp c.pressure (mem hv) (mem hw)
    rw [add_sub_add_left_eq_sub] at e
    unfold lower
    rw [neg_sub_neg, norm_sub_rev]
    exact e

end Chart
end Operator
end PCF.ParabolicTheory
