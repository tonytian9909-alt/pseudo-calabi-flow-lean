module

public import PCF.Properness.CoverAction
public import PCF.Flow.FiniteTimeEstimates

/-! # Log-density bounds on bounded pieces of a fixed orbit

First bound the displacement of the background and its inverse. The two
resulting bounds on J control the potential on both sides. The representative
of the orbit is fixed, so the transfer of density bounds only needs a
singleton set. The constants are chosen before the group element.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set

namespace ChangeInputs
variable {H X G : Type*} [PseudoMetricSpace H] [TopologicalSpace X]
  [Group G] [MulAction G H] {m : Model H X} {base : H} {b p : ℝ}
  (c : ChangeInputs G m base) (a : MomentInputs m b p)
  (isom : ∀ g : G, ∀ x y : H, dist (g • x) (g • y) = dist x y)
include c a isom

/-- The same displacement radius works for the change and its inverse. -/
theorem orbit_potential_bound (D : ℝ) :
    ∃ B : ℝ, ∀ g : G, dist base (g • base) ≤ D → ∀ x, |m.potential (g • base) x| ≤ B := by
  obtain ⟨R,hR⟩ := c.boundJ D
  refine ⟨R + b,fun g hg x => abs_le.mpr ⟨?_,?_⟩⟩
  · have hi := (inverse_displacement isom base g).le.trans hg
    exact (neg_le_neg (add_le_add_left (hR _ hi) b)).trans (c.potential_lower a g x)
  · exact (a.supPotential _ x).trans (add_le_add_left (hR _ hg) b)

/-- The center of the ball and the orbit representative may differ.
No compactness of the orbit or continuous choice of gauges is required. -/
theorem orbit_fBound [CompactSpace X] (l z : H) (D : ℝ) :
    m.FBound {y | (∃ g : G, g • l = y) ∧ dist z y ≤ D} := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((a.contPotential l).prodMk (a.contF l)).continuousOn
  have fixed (h : H) (hh : h ∈ ({l} : Set H)) (x : X) :
      |m.potential h x| ≤ max 0 C ∧ |m.F h x| ≤ max 0 C := by
    obtain rfl := mem_singleton_iff.mp hh
    simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] using
      (hC x (mem_univ _)).trans (le_max_right 0 C)
  obtain ⟨B,cap⟩ := c.orbit_potential_bound a isom (dist base z + D + dist base l)
  obtain ⟨L,pos,bound⟩ := c.orbitDensity a.toMomentData {l} _ (le_max_left _ _) fixed (B + max 0 C)
  refine ⟨L,pos,?_⟩
  rintro _ ⟨⟨g,rfl⟩,hg⟩
  have hd : dist base (g • base) ≤ dist base z + D + dist base l := by
    have step := (dist_triangle base z (g • l)).trans (add_le_add le_rfl hg)
    have shift := transition_displacement isom base l 1 g
    rw [inv_one,mul_one,one_smul] at shift
    exact shift.trans (add_le_add step le_rfl)
  refine bound _ ⟨⟨g⁻¹,mem_singleton_iff.mpr (inv_smul_smul g l)⟩,fun x => ?_⟩
  rw [c.potential g l]
  exact (abs_add_le _ _).trans (add_le_add (cap g hd x) (fixed l (mem_singleton l) _).1)

end ChangeInputs

namespace CoverModel.Action
variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  [PseudoMetricSpace H] {G : Type*} [Group G] [MulAction G H] {base : H}

/-- The contact estimates suffice to instantiate the change-of-variables
inputs. No spatial LCMA estimates or long-time solution enter this step. -/
theorem orbit_fBound_of_endpoints {A : PCF.ParabolicTheory.Operator E F} {c : CoverModel H a ν A}
    (act : c.Action G base) (e : c.ContactEstimates)
    (normal : c.charts.Normalized ν (haar := haar)) (endpoints : c.charts.ThroughBoundary)
    (l z : H) (D : ℝ) :
    c.model.FBound {x | (∃ g : G, g • l = x) ∧ dist z x ≤ D} := by
  let energy := c.energyInputs normal endpoints (mabuchi_of_normalized normal)
  let data := (c.geometryAt normal endpoints one_lt_two).of_volume _ c.mean
  let inputs := (e.envelopeInputs normal data).toMomentInputs data energy
  let change := act.change normal c.size.lowerA c.size.upperA c.invariant
  exact change.orbit_fBound inputs act.isom l z D

variable {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace Y]
  (act : c.Action G base) (e : c.Estimates) (r : c.Analysis)

include act e r

/-- Uniform bound on the translates of a fixed state in a prescribed ball. -/
theorem orbit_fBound_at (l z : H) (D : ℝ) :
    c.model.FBound {x | (∃ g : G, g • l = x) ∧ dist z x ≤ D} :=
  act.orbit_fBound_of_endpoints e.toContactEstimates r.normalized (r.data.endpoints r.theory) l z D

theorem orbit_fBound (D : ℝ) :
    c.model.FBound {x | (∃ g : G, g • base = x) ∧ dist base x ≤ D} :=
  act.orbit_fBound_at e r base base D

end CoverModel.Action
end PCF.Flow
