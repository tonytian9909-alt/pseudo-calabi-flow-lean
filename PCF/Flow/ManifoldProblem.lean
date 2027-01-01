module

public import PCF.Flow.FormProblem
public import PCF.Equation.ManifoldMetric
public import Kahler.ManifoldJoint
public import Kahler.ClosedManifold
public import PCF.Convergence.CovariantLimit

/-! # The given manifold and its real differentiable structure

Apply `global_of_form` or `convergence_of_form` with `h.toForm`, where
`h : g.IsKahler` checks smoothness and dω = 0 in the original charts.
A real C⁴ initial value enters through `ComplexCover.test4_of_contMDiff`.
Here we return the solution and limit to the original charted space.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set
open scoped Manifold ContDiff ComplexOrder

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
  {g : HermitianField (Fin n) X}
  {h : g.IsKahler}
  {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure] {φ : X → ℝ} {U : ℝ → X → ℝ}
local notation "A" => ComplexCover.of_manifold (Fin n) X
local notation "H" => h.toForm.locallyKahler
local notation "J" => 𝓘(ℝ, Fin n → ℂ)

/-- No change of charted space, even for the joint time-space statement. -/
theorem FormSolution.manifold (sol : FormSolution (H) ν φ U) :
    ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ) J) 𝓘(ℝ) ∞
      (fun z => U z.1 z.2) (Ioi 0 ×ˢ univ) ∧
    ∀ t ∈ Ici (0 : ℝ), ContMDiff J 𝓘(ℝ) 4 (U t) ∧
      ∀ i y, y ∈ ((A).e i).source → (g.coeff i y + (A).hessian (U t) i y).PosDef :=
  ⟨(ComplexCover.manifold_joint_iff le_rfl (Ioi 0) U).mpr sol.2.1,
    fun t ht => ⟨ComplexCover.test4_iff_contMDiff.mp (sol.2.2 t ht).1,(sol.2.2 t ht).2⟩⟩

/-- An arbitrary smooth scalar competitor is tested on the original
manifold, with no norm or continuous lift assumed for its pressure. -/
theorem UniqueClassical.manifold :
    letI := (H).potential.chartMetric
    UniqueClassical (H).potential ν φ U →
    ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ) J) 𝓘(ℝ) ∞
      (fun z => U z.1 z.2) (Ici 0 ×ˢ univ) ∧
    ∀ V : ℝ → X → ℝ, V 0 = φ →
      ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ) J) 𝓘(ℝ) ∞
        (fun z => V z.1 z.2) (Ici 0 ×ˢ univ) →
      (∀ t ∈ Ici 0, ScalarFlowAt (H).potential ν V t (Ici 0)) → EqOn U V (Ici 0) := by
  let := (H).potential.chartMetric
  intro u
  refine ⟨(ComplexCover.manifold_joint_iff le_rfl (Ici 0) U).mpr
    ((H).compatible.joint le_rfl u.1.smooth),fun V init reg eq => ?_⟩
  exact u.2 V ⟨init,((H).compatible.joint_iff le_rfl (Ici 0) V).mpr
    ((ComplexCover.manifold_joint_iff le_rfl (Ici 0) V).mp reg),eq⟩

/-- For a given initial Hermitian field, competing potentials are compared
through their metrics without any additive normalization. The distinguished
representative has energy zero and the unique pressure of (6.1)–(6.2). -/
theorem UniqueMetricFlow.manifold {g₀ : HermitianField (Fin n) X} :
    letI := (H).potential.chartMetric
    UniqueMetricFlow (H) ν g₀.toForm U →
    ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ) J) 𝓘(ℝ) ∞
      (fun z => U z.1 z.2) (Ici 0 ×ˢ univ) ∧
    HasMetric g.toForm g₀.toForm (U 0) ∧ EnergyLevel (H).potential ν U (Ici 0) 0 ∧
    (∀ t ∈ Ici 0, ∃! P, PressureFlowWith (H).potential ν U t (Ici 0) P) ∧
    ∀ I : Set ℝ, Convex ℝ I → UniqueDiffOn ℝ I → 0 ∈ I → I ⊆ Ici 0 →
    ∀ V : ℝ → X → ℝ, HasMetric g.toForm g₀.toForm (V 0) →
      ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ) J) 𝓘(ℝ) ∞
        (fun z => V z.1 z.2) (I ×ˢ univ) →
      (∀ t ∈ I, ∃ u v, CurvatureAt (H).potential ν V t I u v) →
      (∀ t ∈ I, ∀ i y, y ∈ ((A).e i).source →
        g.coeff i y + (A).hessian (U t) i y = g.coeff i y + (A).hessian (V t) i y) ∧
      (EnergyLevel (H).potential ν V I 0 → EqOn U V I) := by
  let := (H).potential.chartMetric
  intro sol
  refine ⟨(ComplexCover.manifold_joint_iff le_rfl (Ici 0) U).mpr
    ((H).compatible.joint le_rfl sol.path.smooth),sol.initial,sol.normalized,
    sol.path.pressure sol.normalized,fun I cv unique zero sub V init reg eq => ?_⟩
  have path : CurvaturePath (H).potential ν V I :=
    ⟨((H).compatible.joint_iff le_rfl I V).mpr
      ((ComplexCover.manifold_joint_iff le_rfl I V).mp reg),eq⟩
  exact ⟨fun t ht i y _ => sol.metric_eq cv unique zero sub path init t ht i y,sol.eqOn cv unique zero sub path init⟩

/-- The limiting cscK metric is a positive perturbation of the original
tangent form, in the same energy gauge and with the same rate. -/
theorem CscKLimitOn.manifold {E₀ : ℝ} {starts : Set ℝ} :
    letI := (H).potential.chartMetric
    CscKLimitOn (H).potential ν U E₀ starts →
    ∃ (ψ : X → ℝ) (v : (H).atlas.Potential),
      ContMDiff J 𝓘(ℝ) ∞ ψ ∧
      (∀ i y, y ∈ ((A).e i).source → (g.coeff i y + (A).hessian ψ i y).PosDef) ∧
      (H).potential.Represents v ψ ∧ v.Smooth ∧ v.ConstantScalar ∧
      (H).potential.aubinMabuchi ν v ψ = E₀ ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ starts, (H).potential.ExponentialFrom U ψ δ s := by
  let := (H).potential.chartMetric
  rintro ⟨ψ,v,rep,reg,smooth,stat,energy,rate⟩
  exact ⟨ψ,v,ComplexCover.smoothScalar_iff_contMDiff.mp
    ((H).compatible.smoothScalar_iff.mp reg),fun _ _ hy => (H).positive_of_represented rep hy,
    rep,smooth,stat,energy,rate⟩

theorem CscKLimit.manifold {E₀ : ℝ} :
    letI := (H).potential.chartMetric
    CscKLimit (H).potential ν U E₀ →
    ∃ (ψ : X → ℝ) (v : (H).atlas.Potential),
      ContMDiff J 𝓘(ℝ) ∞ ψ ∧
      (∀ i y, y ∈ ((A).e i).source → (g.coeff i y + (A).hessian ψ i y).PosDef) ∧
      (H).potential.Represents v ψ ∧ v.Smooth ∧ v.ConstantScalar ∧
      (H).potential.aubinMabuchi ν v ψ = E₀ ∧ (H).potential.ExponentialTo U ψ := by
  let := (H).potential.chartMetric
  exact CscKLimitOn.manifold (h := h) (starts := Ioi 0)

/-- The zero starting time gives a common exponential rate on the finite atlas. The exponent
is fixed before the chart, compact set and derivative orders. -/
theorem CscKLimitOn.manifold_all_times {E₀ : ℝ} :
    letI := (H).potential.chartMetric
    CscKLimitOn (H).potential ν U E₀ (Ici 0) →
    ∃ (ψ : X → ℝ) (v : (H).atlas.Potential),
      ContMDiff J 𝓘(ℝ) ∞ ψ ∧
      (∀ i y, y ∈ ((A).e i).source → (g.coeff i y + (A).hessian ψ i y).PosDef) ∧
      (H).potential.Represents v ψ ∧ v.Smooth ∧ v.ConstantScalar ∧
      (H).potential.aubinMabuchi ν v ψ = E₀ ∧
      ∃ δ : ℝ, 0 < δ ∧ (H).potential.ExponentialFrom U ψ δ 0 ∧
        (H).atlas.shrink.UniformRate (H).potential U ψ δ 0 := by
  let := (H).potential.chartMetric
  intro conv
  obtain ⟨ψ,v,sm,pos,rep,reg,csc,e,δ,hd,rate⟩ := CscKLimitOn.manifold (h := h) conv
  have full := rate 0 self_mem_Ici
  exact ⟨ψ,v,sm,pos,rep,reg,csc,e,δ,hd,full,full.uniform _⟩

/-- Return the same limiting potential with its intrinsic all-time estimate. -/
theorem CovariantLimit.manifold {E₀ : ℝ} :
    letI := (H).potential.chartMetric
    CovariantLimit (H).potential ν U E₀ →
    ∃ (ψ : X → ℝ) (v : (H).atlas.Potential),
      ContMDiff J 𝓘(ℝ) ∞ ψ ∧
      (∀ i y, y ∈ ((A).e i).source → (g.coeff i y + (A).hessian ψ i y).PosDef) ∧
      (H).potential.Represents v ψ ∧ v.Smooth ∧ v.ConstantScalar ∧
      (H).potential.aubinMabuchi ν v ψ = E₀ ∧
      ∃ δ : ℝ, 0 < δ ∧ (H).potential.ExponentialFrom U ψ δ 0 ∧
        (H).potential.CovariantExponentialFrom U ψ v δ 0 := by
  let := (H).potential.chartMetric
  rintro ⟨ψ,v,p,sm,reg,csc,e,δ,hd,rate,cap⟩
  exact ⟨ψ,v,ComplexCover.smoothScalar_iff_contMDiff.mp
    ((H).compatible.smoothScalar_iff.mp sm),fun _ _ hy => (H).positive_of_represented p hy,
    p,reg,csc,e,δ,hd,rate 0 le_rfl,cap⟩

/-- At smooth initial data the time bound starts at zero. The exponent
is fixed before the chart, compact set and derivative orders. -/
theorem CscKLimitOn.manifold_from_zero {E₀ : ℝ} (init : ContMDiff J 𝓘(ℝ) ∞ φ) :
    letI := (H).potential.chartMetric
    CscKLimitOn (H).potential ν U E₀ (startTimes (A) φ) →
    ∃ (ψ : X → ℝ) (v : (H).atlas.Potential),
      ContMDiff J 𝓘(ℝ) ∞ ψ ∧
      (∀ i y, y ∈ ((A).e i).source → (g.coeff i y + (A).hessian ψ i y).PosDef) ∧
      (H).potential.Represents v ψ ∧ v.Smooth ∧ v.ConstantScalar ∧
      (H).potential.aubinMabuchi ν v ψ = E₀ ∧
      ∃ δ : ℝ, 0 < δ ∧ (H).potential.ExponentialFrom U ψ δ 0 ∧
        (H).atlas.shrink.UniformRate (H).potential U ψ δ 0 := by
  let := (H).potential.chartMetric
  rw [startTimes_smooth (ComplexCover.smoothScalar_of_contMDiff init)]
  exact CscKLimitOn.manifold_all_times (h := h)

end PCF.Flow
