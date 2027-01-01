module

public import PCF.Equation.PointwiseFlow
public import PCF.Continuation.ScalarGlobal
import Kahler.SmoothOrbit
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Uniqueness against geometric solutions smooth up to time zero

A smooth competing potential lifts to a strongly differentiable curve.
On each slice the log volume has a strong representative. Subtracting
the strong velocity recovers the given pointwise pressure by uniqueness
of the scalar derivative, including at a one-sided endpoint. This avoids
assuming Hölder regularity of the pressure or an additional Poisson solver.
-/
@[expose] public section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory Set
open scoped ContDiff

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F}
  {c : CoverChart H a ι}

omit [CompactSpace X] in
theorem domain_of_represents {z : E} {g : a.Potential}
    (rep : c.family.b.Represents g (fun x => c.ev x (ι z))) : z ∈ c.domain :=
  (c.family.b.admissible_iff.mp ⟨g,rep⟩).2

/-- A smooth represented slice gains a strong log volume, even though
the canonical log on the full open cone takes values in the weak space. -/
theorem strong_log_of_represents (hb : c.family.b.Smooth) {z : E} {g : a.Potential}
    (rep : c.family.b.Represents g (fun x => c.ev x (ι z)))
    (smooth : a.SmoothScalar (fun x => c.ev x (ι z))) :
    ∃ L : E, ι L = c.canonicalLog z := by
  have hg := hb.of_represents rep smooth
  have reg (i : κ) : ContDiffOn ℝ 3 (c.family.b.ratio g ∘ a.e i) (a.e i).source :=
    c.family.b.smooth_ratio_of g (by simp) (hb i) (hg i)
  let L := c.coordinates.pieces.ofContDiff c.distance c.lower.pos c.lower.lt reg
  refine ⟨c.coordinates.equiv.symm L,c.lower.sep _ _ fun x => ?_⟩
  have hz := domain_of_represents (c := c) rep
  rw [← c.coordinates.ev,c.coordinates.equiv.apply_symm_apply]
  exact (c.coordinates.pieces.ev_ofContDiff c.distance c.lower.pos c.lower.lt reg x).trans
    ((c.canonicalLog_apply hz x).trans (congrFun rep.relativeDensity_eq_ratio x)).symm

variable [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure] {I : Set ℝ} {V : ℝ → X → ℝ}

/-- Recover the strong pressure and the original energy gauge directly
from the competing scalar equation. This direction only uses a strong
first derivative of the curve and spatial smoothness of each slice. -/
theorem evolves_of_scalarFlow (hb : c.family.b.Smooth) (unique : UniqueDiffOn ℝ I)
    {v : ℝ → E} (dv : DifferentiableOn ℝ v I)
    (val : ∀ t ∈ I, ∀ x, c.ev x (ι (v t)) = V t x)
    (reg : ∀ t ∈ I, a.SmoothScalar (V t))
    (eq : ∀ t ∈ I, ScalarFlowAt c.family.b ν V t I) : c.Evolves ν v I := by
  have rep {t : ℝ} (ht : t ∈ I) {g : a.Potential} (p : c.family.b.Represents g (V t)) :
      c.family.b.Represents g (fun x => c.ev x (ι (v t))) := by
    rw [funext (val t ht)]
    exact p
  have adm : MapsTo v I c.domain := by
    intro t ht
    obtain ⟨g,p,_⟩ := eq t ht
    exact domain_of_represents (c := c) (rep ht p)
  refine ⟨dv.continuousOn,adm,fun t ht => ?_⟩
  obtain ⟨g,represented,Q,_,lap,mean,vel⟩ := eq t ht
  have p := rep ht represented
  have log (x : X) : c.ev x (c.canonicalLog (v t)) = c.family.b.ratio g x :=
    (c.canonicalLog_apply (adm ht) x).trans (congrFun p.relativeDensity_eq_ratio x)
  obtain ⟨L,hL⟩ := strong_log_of_represents (c := c) hb p (by
    rw [funext (val t ht)]
    exact reg t ht)
  let w := derivWithin v I t
  let q := L - w
  have d : HasDerivWithinAt (fun s => ι (v s)) (ι w) I t :=
    ι.hasFDerivAt.comp_hasDerivWithinAt t (dv t ht).hasDerivWithinAt
  have pressure (x : X) : c.ev x (ι q) = Q x := by
    have point : HasDerivWithinAt (fun s => V s x) (c.ev x (ι w)) I t :=
      ((c.ev x).hasFDerivAt.comp_hasDerivWithinAt t d).congr_of_mem
        (fun s hs => (val s hs x).symm) ht
    rw [show q = L - w from rfl,map_sub,hL,map_sub,log,
      (unique t ht).eq_deriv _ point (vel x),sub_sub_cancel]
  refine ⟨q,c.lower.sep _ _ fun x => ?_,?_,?_⟩
  · have hq : ⇑(c.scalar (ι q)) = Q := funext pressure
    rw [c.lap_represents (adm ht) p,hq,lap,map_sub,
      c.canonicalRicci_represents (adm ht) p,map_smul,c.ev_unit,smul_eq_mul,mul_one]
  · rw [c.gauge_value ν (adm ht),c.integral_represents ν (adm ht) p]
    simpa only [map_sub,sub_apply,c.scalar_apply,pressure,log] using mean
  · rw [show q = L - w from rfl,map_sub,hL,sub_sub_cancel]
    exact d

/-- A geometric solution on a convex time interval lifts to the strong
equation. At a closed endpoint all derivatives are taken within the interval. -/
theorem lift_scalarFlow (hb : c.family.b.Smooth) (cv : Convex ℝ I) (unique : UniqueDiffOn ℝ I)
    (reg : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => V z.1 (a.e i z.2))
      (I ×ˢ (a.e i).source))
    (eq : ∀ t ∈ I, ScalarFlowAt c.family.b ν V t I) :
    ∃ v : ℝ → E, c.Evolves ν v I ∧ ∀ t ∈ I, ∀ x, c.ev x (ι (v t)) = V t x := by
  obtain ⟨v,dv,val⟩ := c.coordinates.lift_order c.distance.chartBiLip cv unique 1
    (f := V) (fun i => (reg i).of_le (by simp))
  refine ⟨v,evolves_of_scalarFlow hb unique (dv.differentiableOn (by simp)) val ?_ eq,val⟩
  exact fun t ht i => (reg i).comp (f := fun z => (t,z))
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => ⟨ht,hz⟩)

/-- Only the competing curve needs joint regularity at zero. The two
initial potentials agree exactly, with no additive renormalization. -/
theorem GlobalSolution.unique_geometric {z : E} {u : ℝ → E} {φ : X → ℝ}
    (sol : c.GlobalSolution ν z u) (hb : c.family.b.Smooth)
    (init : (fun x => c.ev x (ι z)) = φ) (start : V 0 = φ)
    (reg : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × (Fin n → ℂ) => V q.1 (a.e i q.2))
      (Ici 0 ×ˢ (a.e i).source))
    (eq : ∀ t ∈ Ici 0, ScalarFlowAt c.family.b ν V t (Ici 0)) :
    EqOn (fun t x => c.ev x (ι (u t))) V (Ici 0) := by
  obtain ⟨v,path,val⟩ := lift_scalarFlow hb (convex_Ici _) (uniqueDiffOn_Ici _) reg eq
  have zero : v 0 = z := c.coordinates.injective (c.lower.sep _ _ fun x =>
    (val 0 self_mem_Ici x).trans (congrFun (start.trans init.symm) x))
  exact fun t ht => funext fun x =>
    (congrArg (fun w => c.ev x (ι w)) (sol.2.2.1 v zero path ht)).trans (val t ht x)

end PCF.Flow.CoverChart
