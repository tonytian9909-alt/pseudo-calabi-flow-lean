module

public import PCF.Linearization.Trajectory
public import Kahler.SmoothLift

/-! # Smoothness of a transformed family of strong paths

The parameter may act on the entire path. At zero the velocity reduces
locally to the original autonomous velocity. Only continuity of the
transformed paths and their equation are needed to identify the branch
of the inverse function theorem.
-/
@[expose] public section
namespace PCF.ParabolicTheory.Operator.Theory
open Set Function Filter Kahler.Parabolic Kahler.Parabolic.TimePath Kahler.Superposition
open scoped ContDiff Topology

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {G : Operator E F} {t : ℝ} {u : ℝ → E}

/-- Allow smooth variation of the initial value as well as the
equation. The parameter enters the second residual by translation, so
the same linearized initial value problem is inverted. -/
theorem parameter_path_with_initial (th : G.Theory) (ht : 0 < t) (sol : G.Solution u (Icc 0 t))
    (V : A × TimePath t E → TimePath t F) (w : A → TimePath t E)
    (base : w 0 = pack sol.cont) (ct : ContinuousAt w 0)
    (reg : ContDiffAt ℝ ∞ V (0,w 0))
    (slice : ∀ᶠ z in 𝓝 (w 0), V (0,z) = subst G.velocity z)
    (g : A → E) (dg : ContDiffAt ℝ ∞ g 0)
    (init : ∀ᶠ a in 𝓝 0, read (w a) 0 = g a)
    (eq : ∀ᶠ a in 𝓝 0, ∀ r ∈ Icc 0 t,
      HasDerivWithinAt (fun s => G.ι (read (w a) s)) (read (V (a,w a)) r) (Icc 0 t) r) :
    ContDiffAt ℝ ∞ w 0 := by
  let D := fderiv ℝ G.H (u 0)
  obtain ⟨C,h⟩ : ∃ C, Heat G.ι D t C := th.heat _ (sol.adm (left_mem_Icc.mpr ht.le)) t ht
  obtain ⟨R,heat⟩ := h.coordinates ht le_rfl
  let L : TimePath t E →L[ℝ] TimePath t F := applyFamily (ContinuousMap.const _ D)
  let z := fun a => (V (a,w a) - L (w a),g a)
  have cz : ContinuousAt z 0 :=
    ((reg.continuousAt.comp (f := fun a => (a,w a)) (continuousAt_id.prodMk_nhds ct)).sub
      (L.continuous.continuousAt.comp ct)).prodMk_nhds dg.continuousAt
  have recover : ∀ᶠ a in 𝓝 0, R (z a) = w a := by
    filter_upwards [init,eq] with a ha da
    have sw : Solves G.ι D t (z a).2 (read (z a).1) (read (w a)) := by
      refine ⟨cont _, ha, cont _, fun r hr => ?_⟩
      have d := da r hr
      rw [at_mem _ hr] at d
      rw [at_mem (z a).1 hr, at_mem (w a) hr]
      change HasDerivWithinAt _ (D (w a ⟨r,hr⟩) +
        (V (a,w a) ⟨r,hr⟩ - D (w a ⟨r,hr⟩))) _ _
      rw [add_sub_cancel]
      exact d
    exact TimePath.ext (h.unique ht le_rfl (heat (z a)) sw)
  have e := recover.self_of_nhds
  let Φ := fun q : A × (TimePath t F × E) =>
    (q.2.1 - (V (q.1,R q.2) - L (R q.2)), q.2.2 - g q.1)
  have smooth : ContDiffAt ℝ ∞ Φ (0,z 0) := by
    have r : ContDiffAt ℝ ∞ (fun q : A × (TimePath t F × E) => R q.2) (0,z 0) :=
      R.contDiff.contDiffAt.comp _ contDiffAt_snd
    have dv : ContDiffAt ℝ ∞ V (0,R (z 0)) := by rwa [e]
    exact (contDiffAt_snd.fst.sub ((dv.comp (0,z 0) (f := fun q => (q.1,R q.2))
      (contDiffAt_fst.prodMk r)).sub (L.contDiff.contDiffAt.comp _ r))).prodMk
        (contDiffAt_snd.snd.sub (dg.comp (0,z 0) contDiffAt_fst))
  have vu : ∀ r, w 0 r ∈ G.U := by rw [base]; exact fun r => sol.adm r.2
  obtain ⟨dV,df⟩ := (contDiffOn_infty_iff_fderiv_of_isOpen th.op).mp th.smooth
  let B := applyFamily (subst (fderiv ℝ G.velocity) (w 0))
  have ds : HasFDerivAt (fun v => V (0,v)) B (R (z 0)) := by
    rw [e]
    exact (derivative th.op dV df.continuousOn (w 0) vu).congr_of_eventuallyEq slice
  have ev (v : TimePath t E) (r : Icc (0:ℝ) t) :
      (B - L) v r = fderiv ℝ G.velocity (u r) (v r) - D (v r) := by
    change B v r - D (v r) = _
    unfold B
    rw [applyFamily_apply, subst_apply df.continuousOn vu, base]
    rfl
  have bij := residual_bijective (th.linearized ht sol.cont sol.adm) h ht le_rfl R heat (B - L) ev
  have dΦ := (hasFDerivAt_fst.sub ((ds.sub L.hasFDerivAt).comp (z 0) R.hasFDerivAt)).prodMk
    ((hasFDerivAt_snd (p := z 0)).sub_const (g 0))
  have level : ∀ᶠ a in 𝓝 0, Φ (a,z a) = (0,0) := by
    filter_upwards [recover] with a ha
    simp only [Φ, ha]
    exact Prod.ext (sub_self _) (sub_self _)
  have dz := Kahler.SmoothBranch.smooth_level smooth dΦ bij cz level
  exact (R.contDiff.contDiffAt.comp 0 dz).congr_of_eventuallyEq
    (recover.mono fun _ ha => ha.symm)

/-- Smooth dependence on a parameter for strong paths with fixed initial value. -/
theorem parameter_path (th : G.Theory) (ht : 0 < t) (sol : G.Solution u (Icc 0 t))
    (V : A × TimePath t E → TimePath t F) (w : A → TimePath t E)
    (base : w 0 = pack sol.cont) (ct : ContinuousAt w 0)
    (reg : ContDiffAt ℝ ∞ V (0,w 0))
    (slice : ∀ᶠ z in 𝓝 (w 0), V (0,z) = subst G.velocity z)
    (init : ∀ᶠ a in 𝓝 0, read (w a) 0 = u 0)
    (eq : ∀ᶠ a in 𝓝 0, ∀ r ∈ Icc 0 t,
      HasDerivWithinAt (fun s => G.ι (read (w a) s)) (read (V (a,w a)) r) (Icc 0 t) r) :
    ContDiffAt ℝ ∞ w 0 :=
  th.parameter_path_with_initial ht sol V w base ct reg slice (fun _ => u 0)
    contDiffAt_const init eq

end PCF.ParabolicTheory.Operator.Theory
