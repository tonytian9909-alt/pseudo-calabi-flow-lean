module

public import PCF.Linearization.InverseEstimate
public import PCF.ShortTime.Dependence
public import PCF.ShortTime.Spatial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Linearization along a compact path (5.22) and smooth dependence (5.3)

The base Laplacian changes from one interval to the next. No approximation by
smooth potentials in the full Hölder norm and no global coefficient smallness
are needed. The reference estimates are hypotheses for the frozen operators.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory
open Set Function Filter Kahler.Parabolic
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι D : E →L[ℝ] F} {T L C η M : ℝ}
  {A W : ℝ → E →L[ℝ] F} {Q : ℝ → E →L[ℝ] E}

theorem Coefficients.wellPosed [CompleteSpace E] (c : Coefficients A Q T C η M)
    (h : Heat ι D L C) (ht : 0 < T) (hl : T ≤ L)
    (eq : ∀ t ∈ Icc 0 T, ∀ x, W t x = D x + A t x + ι (Q t x)) :
    WellPosed ι W 0 T := by
  intro a f hf
  obtain ⟨u,hu⟩ := c.solve h ht hl a hf
  have e (x t) (ts : t ∈ Icc 0 T) :
      D (x t) + linearSource ι A Q f x t = W t (x t) + f t := by
    rw [eq t ts]
    unfold linearSource source
    abel
  refine ⟨u, hu.initial, ⟨hu.cont, ?_⟩, ?_⟩
  · intro t ts
    rw [← e u t ts]
    exact hu.deriv t ts
  intro v va hv
  apply c.unique h ht hl hu
  refine ⟨hv.cont, va, ?_, ?_⟩
  · exact (hf.add (c.continuousA.clm_apply hv.cont)).add
      (ι.continuous.comp_continuousOn (c.continuousQ.clm_apply hv.cont))
  · intro t ts
    rw [e v t ts]
    exact hv.deriv t ts

/-- The lower order term may be large. Its norm is bounded on the whole
path before local principal tolerances are chosen. -/
theorem trajectory [CompleteSpace E] (ht : 0 < T)
    (ca : ContinuousOn A (Icc 0 T)) (cq : ContinuousOn Q (Icc 0 T))
    (heat : ∀ t ∈ Icc 0 T, ∃ C, Heat ι (A t) T C)
    (eq : ∀ t ∈ Icc 0 T, ∀ x, W t x = A t x + ι (Q t x)) :
    WellPosed ι W 0 T := by
  obtain ⟨K,b⟩ := isCompact_Icc.exists_bound_of_continuousOn cq
  apply WellPosed.of_local ht.le
  intro t ts
  obtain ⟨C,h⟩ := heat t ts
  have hc := h.pos
  let δ := 1/(4*C)
  have hp : 0 < δ := by unfold δ; positivity
  let V := {s | ‖A s - A t‖ < δ}
  have nh : V ∈ 𝓝[Icc 0 T] t := by
    have c := (ca.sub (continuousOn_const (c := A t))).norm t ts
    exact c.preimage_mem_nhdsWithin (Iio_mem_nhds (by simpa using hp))
  refine ⟨Icc 0 T ∩ V,inter_mem self_mem_nhdsWithin nh,fun i j ij sub => ?_⟩
  have m : MapsTo (i + ·) (Icc 0 (j-i)) (Icc 0 T ∩ V) := by
    intro x hx
    exact sub ⟨le_add_of_nonneg_right hx.1, by linarith [hx.2]⟩
  have n : MapsTo (i + ·) (Icc 0 (j-i)) (Icc 0 T) := fun _ hx => (m hx).1
  have co : Coefficients (fun x => A (i+x) - A t) (fun x => Q (i+x)) (j-i) C δ K := by
    have p : ContinuousOn (i + ·) (Icc 0 (j-i)) := (continuous_const.add continuous_id).continuousOn
    refine ⟨(ca.comp p n).sub continuousOn_const,cq.comp p n,hp.le,
      (norm_nonneg _).trans (b _ ts), fun x hx => le_of_lt (m hx).2,
      fun _ hx => b _ (n hx), ?_⟩
    unfold δ
    exact le_of_eq (by field_simp)
  apply WellPosed.shift
  apply co.wellPosed h (sub_pos.mpr ij) (by
    have a := (sub (left_mem_Icc.mpr ij.le)).1.1
    have d := (sub (right_mem_Icc.mpr ij.le)).1.2
    linarith)
  intro x hx y
  rw [eq _ (n hx)]
  change A (i+x) y + ι (Q (i+x) y) = A t y + (A (i+x) y - A t y) + ι (Q (i+x) y)
  abel

namespace Operator
variable {G : Operator E F} {u : ℝ → E}

/-- Smooth spatial maps and reference heat inputs for each fixed finite
horizon. No solvability of the perturbed or linearized problem is assumed. -/
structure Theory (G : Operator E F) : Prop where
  op : IsOpen G.U
  log : ContDiffOn ℝ ∞ G.H G.U
  pressure : ContDiffOn ℝ ∞ G.P G.U
  heat : ∀ a ∈ G.U, ∀ T : ℝ, 0 < T → ∃ C, Heat G.ι (fderiv ℝ G.H a) T C

namespace Theory
variable (th : G.Theory)
include th

theorem ready : G.Ready := by
  intro a ha
  obtain ⟨C,h⟩ := th.heat a ha 1 one_pos
  have v := th.log.contDiffAt (th.op.mem_nhds ha)
  have p := th.pressure.contDiffAt (th.op.mem_nhds ha)
  exact ⟨1,one_pos,chart_of_strict h (th.op.mem_nhds ha)
    (v.hasStrictFDerivAt (v.differentiableAt (by simp)).hasFDerivAt (by simp))
    (p.hasStrictFDerivAt (p.differentiableAt (by simp)).hasFDerivAt (by simp))⟩

theorem smooth : ContDiffOn ℝ ∞ G.velocity G.U :=
  th.log.sub (G.ι.contDiff.comp_contDiffOn th.pressure)

/-- The negative pressure variation enters the derivative with a plus
sign. This identity is independent of all time and heat estimates. -/
theorem velocity_derivative {z : E} (hz : z ∈ G.U) (x : E) :
    fderiv ℝ G.velocity z x =
      fderiv ℝ G.H z x + G.ι ((-fderiv ℝ G.P z) x) := by
  have h := th.op.mem_nhds hz
  have dh := ((th.log.contDiffAt h).differentiableAt (by simp)).hasFDerivAt
  have dp := ((th.pressure.contDiffAt h).differentiableAt (by simp)).hasFDerivAt
  have d := dh.sub (G.ι.hasFDerivAt.comp _ dp)
  change fderiv ℝ (G.H - G.ι ∘ G.P) z x = _
  rw [d.fderiv]
  change _ - G.ι (fderiv ℝ G.P z x) = _ + G.ι (-(fderiv ℝ G.P z x))
  rw [map_neg, sub_eq_add_neg]
  rfl

variable [CompleteSpace E]

/-- Linearization along any continuous admissible path, including paths
which do not solve the nonlinear equation. -/
theorem linearized (ht : 0 < T) (cu : ContinuousOn u (Icc 0 T)) (mu : MapsTo u (Icc 0 T) G.U) :
    WellPosed G.ι (fun t => fderiv ℝ G.velocity (u t)) 0 T := by
  have dH := ((contDiffOn_infty_iff_fderiv_of_isOpen th.op).mp th.log).2.continuousOn
  have dP := ((contDiffOn_infty_iff_fderiv_of_isOpen th.op).mp th.pressure).2.continuousOn
  apply trajectory ht (dH.comp cu mu) (dP.comp cu mu).neg
    (fun t ts => th.heat _ (mu ts) T ht)
  exact fun _ ts => th.velocity_derivative (mu ts)

/-- The solution and its weak velocity depend smoothly on the datum on
the entire closed interval of the given solution. -/
theorem dependence [CompleteSpace F] (ht : 0 < T) (s : G.Solution u (Icc 0 T)) :
    G.SmoothFamily T u := by
  obtain ⟨_,h⟩ := th.heat (u 0) (s.adm (left_mem_Icc.mpr ht.le)) T ht
  apply smooth_family th.op th.smooth s ht le_rfl h (th.linearized ht s.cont s.adm)
  intro t ts
  exact ((th.smooth.contDiffAt (th.op.mem_nhds (s.adm ts))).differentiableAt
    (by simp)).hasFDerivAt.sub (ContinuousLinearMap.hasFDerivAt _)

end Theory
end Operator

theorem Poisson.theory {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [CompleteSpace E] (P : Poisson E Y) (ι : E →L[ℝ] F) {H : E → F}
    (log : ContDiffOn ℝ ∞ H P.U)
    (heat : ∀ a ∈ P.U, ∀ T : ℝ, 0 < T → ∃ C, Heat ι (fderiv ℝ H a) T C) :
    (P.evolution ι H).Theory :=
  ⟨P.op,log,fun _ ha => (P.smooth_pressure ha).contDiffWithinAt,heat⟩

end PCF.ParabolicTheory
