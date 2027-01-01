module

public import PCF.Equation.Poisson.CanonicalLaplacian
public import PCF.Flow.CoverModel

/-! # Static reconstruction of a smooth potential up to constants -/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set Function
open scoped ContDiff ComplexOrder

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  (c : CoverModel H a ν (P.evolution ι log))

omit [Nonempty X] in
theorem pos (u : E) : u ∈ P.U ↔ ∀ x, (c.metric x u).PosDef :=
  (Set.ext_iff.mp c.domain_eq u).trans (c.domain_iff u)

omit [Nonempty X] in
theorem log_density {u : E} (hu : u ∈ P.U) (x : X) :
    c.ev x (log u) = c.family.b.relativeDensity (fun y => c.ev y (ι u)) x :=
  (congrArg (c.ev x) (c.log_eq hu)).trans
    (c.canonicalLog_apply (c.domain_eq.subset hu) x)

def read : F →L[ℝ] C(X,ℝ) := c.scalar

/-- An admissible coordinate whose metric and log density both have
a chart realization. No gauge choice is involved in density. -/
def geometricDomain : Set E :=
  {u | u ∈ P.U ∧ ∃ v, c.family.b.Represents v (c.read (ι u)) ∧
    c.family.b.ratio v = c.read (log u)}

/-- Regularity modulo constants. No log density identity is needed. -/
def regularDomain : Set E :=
  {u | ∃ h, ∃ k : ℝ, u = c.coord h - k • P.one}

omit [Nonempty X] in
theorem regular_of_smooth (unit : ∀ x, c.ev x (ι P.one) = 1) {u : E}
    (pos : ∀ x, (c.metric x u).PosDef)
    (hs : a.SmoothScalar (fun x => c.ev x (ι u))) : u ∈ c.regularDomain := by
  obtain ⟨h, d, e⟩ := c.complete _ hs (c.represents_of_pos hs pos)
  refine ⟨h, -d, ?_⟩
  apply (show Injective ι from c.injective)
  apply c.sep
  intro x
  rw [map_sub, map_smul, map_sub, map_smul, unit, smul_eq_mul, mul_one]
  change _ = c.ev x ((P.evolution ι log).ι (c.coord h)) - -d
  rw [c.potential, e, sub_neg_eq_add, sub_add_cancel]

end PCF.Flow.CoverModel
