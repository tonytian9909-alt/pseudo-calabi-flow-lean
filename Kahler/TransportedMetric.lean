module

public import Kahler.ActionFields
public import Kahler.HolderSpaces.LittleMatrixFamily
public import Kahler.GluingCharts
public import Kahler.HolderSpaces.LittleLogDensity

/-! # Two smooth moving fields for a real action on a complex atlas

At each point choose a compact patch whose translates stay in one
target chart. The source chart stays fixed when taking the Hölder
norm. Positivity is only needed at the central parameter to apply the
matrix operations.
-/
@[expose] public section
namespace Kahler.ComplexCover.Coordinates
open Set Filter Function Little MatrixCalculus
open scoped ContDiff Topology ComplexOrder Matrix.Norms.Operator

variable {I κ M P E F : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [MetricSpace M] [CompactSpace M] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : ComplexCover I κ M} {ι : E →L[ℝ] F} {r : Realization M F}
  (c : Coordinates a ι r) {b : a.Potential} (sm : b.Smooth)
  {σ : P → M ≃ₜ M} {p : P} (reg : a.SmoothAction (fun t => σ t))
  (inv : a.SmoothAction (fun t => (σ t).symm)) {v w : P → E}
  (hv : ContDiffAt ℝ ∞ v p)
  (act : ∀ t x, r.ev x (ι (w t)) = r.ev ((σ t).symm x) (ι (v t)))
  (pos : w p ∈ b.positiveDomain ι r)

local notation "W" => I → ℂ

/-- Both formulas are evaluated at a moving point in the target chart. -/
noncomputable def tensor (r : Realization M F) (ι : E →L[ℝ] F) (b : a.Potential) (u : E) (i : κ) (y : W) :=
  b.metric i y + a.hessian (fun x => r.ev x (ι u)) i y

include c sm reg inv hv act pos

section Patch
variable {i j : κ} {D : Set (I → ℂ)} [CompactSpace ↥D] (sub : D ⊆ (a.e i).source)
  (img : ∀ᶠ t in 𝓝 p, ∀ x ∈ D, σ t (a.e i x) ∈ (a.e j).target)
local notation "moved" => actionInChart a σ i j
include sub img

theorem patchFields :
    SmoothFamilyAt r.β (fun t (z : D) =>
      (Complex.log (tensor r ι b (w t) j (moved t z)).det).re -
        (Complex.log (b.metric j (moved t z)).det).re) p ∧
    SmoothFamilyAt r.β (fun t (z : D) =>
      relativeReal (tensor r ι b (w t) j (moved t z)) (b.chartRicci j (moved t z))) p := by
  have m := img.self_of_nhds
  have base := SmoothAction.field (σ := σ) reg r sub m
    (f := b.metric j) (fun _ h => sm.chart_metric h)
  have ric := SmoothAction.field (σ := σ) reg r sub m
    (f := b.chartRicci j) (fun _ h => sm.chart_ricci h)
  have metric := base.add (c.inverseHessianField reg inv sub img hv act)
  have ok (z : D) := pos j _ (actionInChart_mem (m _ z.property))
  have fixed := base.logDetReal (fun z => b.positive _ _ (actionInChart_mem (m _ z.property)))
  refine ⟨?_, metric.traceReal ric ok⟩
  exact ((metric.logDetReal ok).prod fixed).map
    (show ContDiff ℝ ∞ (fun y : ℝ × ℝ => y.1 - y.2) from contDiff_fst.sub contDiff_snd)

end Patch



/-- Recover global smoothness of two weak fields from their formulas
on the moving points. The inverse pullback itself need not be smooth
in the strong norm. -/
theorem transportedFields (lip : ∀ i, ChartBiLip (a.e i))
    (cont : Continuous (fun q : P × M => σ q.1 q.2))
    {f g : P → F}
    (eq : ∀ᶠ t in 𝓝 p, ∀ j y, y ∈ (a.e j).source →
      r.ev ((σ t).symm (a.e j y)) (f t) =
        (Complex.log (tensor r ι b (w t) j y).det).re - (Complex.log (b.metric j y).det).re ∧
      r.ev ((σ t).symm (a.e j y)) (g t) =
        relativeReal (tensor r ι b (w t) j y) (b.chartRicci j y)) :
    ContDiffAt ℝ ∞ f p ∧ ContDiffAt ℝ ∞ g p := by
  have loc (x : M) : ∃ D : Set W, ∃ _ : CompactSpace ↥D,
      D ⊆ (a.e (a.index x)).source ∧ D ∈ 𝓝 (a.point x) ∧
      SmoothFamilyAt r.β (fun t (z : D) => r.ev (a.e (a.index x) z) (f t)) p ∧
      SmoothFamilyAt r.β (fun t (z : D) => r.ev (a.e (a.index x) z) (g t)) p := by
    let j := a.index (σ p x)
    have tgt : σ p (a.e (a.index x) (a.point x)) ∈ (a.e j).target := by
      rw [a.point_eq]
      exact a.mem _
    obtain ⟨D,hD,sub,nb,img⟩ := action_patch cont (a.point_mem x) tgt
    let : CompactSpace ↥D := isCompact_iff_compactSpace.mp hD
    obtain ⟨h₁,h₂⟩ := c.patchFields sm reg inv hv act pos sub img
    refine ⟨D,inferInstance,sub,nb,h₁.congr ?_,h₂.congr ?_⟩
    · filter_upwards [eq,img] with t e m
      intro z
      have h := (e _ _ (actionInChart_mem (m _ z.property))).1
      rwa [actionInChart_apply (m _ z.property), Homeomorph.symm_apply_apply,eq_comm] at h
    · filter_upwards [eq,img] with t e m
      intro z
      have h := (e _ _ (actionInChart_mem (m _ z.property))).2
      rwa [actionInChart_apply (m _ z.property), Homeomorph.symm_apply_apply,eq_comm] at h
  constructor
  · apply smoothAt_of_charts r lip
    intro x
    obtain ⟨D,hD,sub,nb,h,_⟩ := loc x
    exact ⟨D,hD,sub,nb,h⟩
  · apply smoothAt_of_charts r lip
    intro x
    obtain ⟨D,hD,sub,nb,_,h⟩ := loc x
    exact ⟨D,hD,sub,nb,h⟩

end Kahler.ComplexCover.Coordinates

