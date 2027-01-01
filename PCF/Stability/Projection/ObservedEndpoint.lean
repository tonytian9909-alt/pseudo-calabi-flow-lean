module

public import PCF.CkAlphaEstimate.ChartSmoothing
public import PCF.CkAlphaEstimate.Endpoint

/-! # Smooth spatial observations on the last slice of a strong solution

The extension below uses the given endpoint itself. No positive lower
bound on the length of this extension is used for any derivative bound.
-/
@[expose] public section
namespace PCF.ParabolicTheory.Operator
open Set Filter Metric Kahler.Spatial
open scoped Topology ContDiff

variable {E F W κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {G : Operator E F} {t : ℝ} {v : ℝ → E}

theorem Theory.smooth_last_slice (th : G.Theory) (sol : G.Solution v (Icc 0 t))
    (ht : 0 < t) {e : κ → W → F →L[ℝ] ℝ}
    (tr : ∀ i, ∀ y ∈ closedBall (0:W) 1, G.Translates (e i) y) :
    OnBalls (fun i z => e i z (G.ι (v t))) ∧ OnBalls (fun i z => e i z (G.velocity (v t))) := by
  obtain ⟨T,hT,u,su,eq⟩ := th.ready.extend_closed ht.le sol
  rw [eq (right_mem_Icc.mpr ht.le)]
  refine ⟨?_,fun i y hy => (tr i y hy).smooth_velocity th su ⟨ht,hT⟩⟩
  intro i y hy
  obtain ⟨p,read⟩ := tr i y hy
  let q := fun z : W => (t,z-y)
  have dq : ContDiffAt ℝ ∞ q y := contDiffAt_const.prodMk (contDiffAt_id.sub contDiffAt_const)
  have reg := p.interior th (su.restrict Ico_subset_Icc_self) (show t ∈ Ioo 0 T from ⟨ht,hT⟩)
  rw [show (t,0) = q y by simp [q]] at reg
  refine (((e i y).comp G.ι).contDiff.contDiffAt.comp y (reg.comp y dq)).congr_of_eventuallyEq ?_
  have near := dq.snd.continuousAt.tendsto
  change Tendsto (fun z => z-y) (𝓝 y) (𝓝 (y-y)) at near
  rw [sub_self] at near
  filter_upwards [near.eventually read] with z hz
  simpa only [add_sub_cancel] using! (hz (u t)).symm

end PCF.ParabolicTheory.Operator
