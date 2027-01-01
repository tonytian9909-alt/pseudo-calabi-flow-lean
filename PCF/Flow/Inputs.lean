module

public import PCF.Convergence.Convergence
public import PCF.ShortTime.MaximalSolution
public import PCF.Equation.Normalization
public import PCF.Properness.Change
public import PCF.C0Estimate.Envelope
public import LCMA.Smoothing

/-!
# Assembly of the existence and convergence estimates

Tian–Zheng §6.3 from the individual analytic inputs.

We use the same energy variation for the finite-time estimate and for
dissipation at infinity. The LCMA argument starts at the oscillation
recurrence, without positing a Hölder bound on the pressure.
-/

@[expose] public section
namespace PCF.Flow
open Set Filter

variable {H X : Type*} {m : Model H X} {b : ℝ} {q : Observables H X}

/-- (6.32) is the extra testing inequality needed beyond the variations
already used in Lemma 6.3. -/
theorem EnergyInputs.law (g : EnergyInputs m b) (same : ∀ h, g.diss h = q.diss h)
    (test : ∀ h, q.calabi h ^ 2 ≤ q.gradR h * q.diss h) : EnergyLaw m q where
  continuous := by
    intro φ sol t ht
    have c := (g.dissipation φ _ sol 0 (t+1) Icc_subset_Ici_self).1
    have h : t < t + 1 := lt_add_one t
    apply (c t ⟨ht, h.le⟩).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h))
  derivative := by
    intro φ sol t ht
    rw [← same]
    exact (g.dissipation φ _ sol 0 (t+1) Icc_subset_Ici_self).2 t ⟨ht, lt_add_one t⟩
  nonneg := fun h => (g.diss_nonneg h).trans_eq (same h)
  test := test

variable [MetricSpace X]

/-- Conditional Theorem 6.5. No group, properness or stability assumption. -/
theorem long_time_of_inputs (loc : LocalInputs m) (ext : Continuation m)
    (g : EnergyInputs m b) (data : MomentData m b) (env : EnvelopeInputs m b)
    (wait : Waiting m)
    (lcma : LCMA.ScaleResolvent m.toFamily) (initial : H) :
    ∃ φ : ℝ → H, φ 0 = initial ∧ m.Solution φ (Ici 0) ∧
      ∀ ψ, ψ 0 = initial → m.Solution ψ (Ici 0) → EqOn φ ψ (Ici 0) :=
  long_time_of_estimates loc.localTheory (g.toEstimates (env.toMomentInputs data g) wait)
    ext lcma.uniform initial

variable [PseudoMetricSpace H] {G : Type*} [Group G] [MulAction G H]
variable {base : H} {err : Errors H}

/-- Geometric action laws (6.6)–(6.8). -/
structure ActionLaws (G : Type*) [Group G] [MulAction G H] (m : Model H X) : Prop where
  isom : ∀ g : G, ∀ x y : H, dist (g • x) (g • y) = dist x y
  pull : ∀ g : G, ∀ φ, m.Solution φ (Ici 0) → m.Solution (fun t => g • φ t) (Ici 0)
  invariant : (∃ b, ∀ x, b ≤ m.mabuchi x) → ∀ g : G, ∀ x,
    m.mabuchi (g • x) = m.mabuchi x

theorem ActionLaws.gauge {p : ℝ} (act : ActionLaws G m) (change : ChangeInputs G m base)
    (g : EnergyInputs m b) (a : MomentInputs m b p) : Gauge G m base p :=
  ⟨act.isom, act.pull, act.invariant, change.control g, change.distance a, change.change a⟩

/-- Conditional Theorems 6.5 and 6.6, sharing all finite-time estimates. -/
theorem global_and_convergence_of_inputs
    (loc : LocalInputs m) (ext : Continuation m)
    (g : EnergyInputs m b) (data : MomentData m b) (env : EnvelopeInputs m b)
    (wait : Waiting m)
    (lcma : LCMA.ScaleResolvent m.toFamily)
    (act : ActionLaws G m) (change : ChangeInputs G m base)
    (same : ∀ h, g.diss h = q.diss h)
    (test : ∀ h, q.calabi h ^ 2 ≤ q.gradR h * q.diss h)
    (cov : Covariant G m q) (ct : Smoothing m q) (compact : Compactness m q)
    (stab : Stability m q err)
    (rates : ∀ ψ, m.Solution ψ (Ici 0) → RateInputs G err ψ) (initial : H) :
    ∃ φ : ℝ → H, φ 0 = initial ∧ m.Solution φ (Ici 0) ∧
      (∀ ψ, ψ 0 = initial → m.Solution ψ (Ici 0) → EqOn φ ψ (Ici 0)) ∧
      (ProperModulo G base m.mabuchi → ∃ y, IsCscK m q y ∧ Exponential err φ y) :=
  let a := env.toMomentInputs data g
  global_and_convergence_of_estimates loc.localTheory (g.toEstimates a wait) ext lcma.uniform
    (act.gauge change g a) (g.law same test) cov ct compact stab rates initial

end PCF.Flow
