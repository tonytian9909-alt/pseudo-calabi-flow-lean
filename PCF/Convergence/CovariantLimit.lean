module

public import PCF.Equation.CurvaturePath
public import PCF.Convergence.GeometricLimit
public import Kahler.Covariant.CovariantRate

/-! # Smooth exponential convergence in the background Kähler metric

The original chart estimates and the covariant estimate use the same
limit, normalization and positive exponent. Every time, including zero,
admits a representative by the curvature equation.
-/

@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set

variable {X κ : Type*} [MetricSpace X] [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {b : a.Potential}
  {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure] {U : ℝ → X → ℝ} {E : ℝ}

theorem CurvaturePath.slice {I : Set ℝ} (path : CurvaturePath b ν U I)
    {t : ℝ} (ht : t ∈ I) : a.SmoothScalar (U t) :=
  fun i => (path.smooth i).comp (f := fun y => (t,y))
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨ht,hy⟩)

/-- The two norms in Theorem 6.6 are suprema in the fixed background.
The error estimates apply to every choice of local representatives. -/
def CovariantLimit (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (U : ℝ → X → ℝ) (E : ℝ) : Prop :=
  ∃ (ψ : X → ℝ) (v : a.Potential),
    b.Represents v ψ ∧ a.SmoothScalar ψ ∧ v.Smooth ∧ v.ConstantScalar ∧
    b.aubinMabuchi ν v ψ = E ∧
    ∃ δ : ℝ, 0 < δ ∧ (∀ s ≥ 0, b.ExponentialFrom U ψ δ s) ∧
      b.CovariantExponentialFrom U ψ v δ 0

theorem CovariantLimit.charts (conv : CovariantLimit b ν U E) :
    CscKLimitOn b ν U E (Ici 0) := by
  obtain ⟨ψ,v,p,sm,reg,csc,e,δ,hd,rate,_⟩ := conv
  exact ⟨ψ,v,p,sm,reg,csc,e,δ,hd,rate⟩

theorem CscKLimitOn.covariant [CompactSpace X] (conv : CscKLimitOn b ν U E (Ici 0))
    (hb : b.Smooth) (path : CurvaturePath b ν U (Ici 0)) : CovariantLimit b ν U E := by
  obtain ⟨ψ,v,p,sm,reg,csc,e,δ,hd,rate⟩ := conv
  exact ⟨ψ,v,p,sm,reg,csc,e,δ,hd,rate,
    (rate 0 self_mem_Ici).covariant hb (fun _ ht => path.slice ht) p sm⟩

/-- In particular each time admits actual smooth representatives for
which the estimate and curvature equation hold simultaneously. -/
theorem CovariantLimit.realized (conv : CovariantLimit b ν U E)
    (hb : b.Smooth) (path : CurvaturePath b ν U (Ici 0)) :
    ∃ (ψ : X → ℝ) (v : a.Potential),
      b.Represents v ψ ∧ a.SmoothScalar ψ ∧ v.Smooth ∧ v.ConstantScalar ∧
      b.aubinMabuchi ν v ψ = E ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0,
          ∃ (u : a.Potential) (w : X → ℝ), u.Smooth ∧ CurvatureAt b ν U t (Ici 0) u w ∧
          b.scalarNorm (U t - ψ) (k+2) + b.formNorm u v k ≤ C * Real.exp (-δ * t) := by
  obtain ⟨ψ,v,p,sm,reg,csc,e,δ,hd,_,cap⟩ := conv
  refine ⟨ψ,v,p,sm,reg,csc,e,δ,hd,fun k => ?_⟩
  obtain ⟨C,hc,est⟩ := cap k
  refine ⟨C,hc,fun t ht => ?_⟩
  obtain ⟨u,w,eq⟩ := path.equation t ht
  exact ⟨u,w,hb.of_represents eq.represented (path.slice ht),eq,est t ht u eq.represented⟩

end PCF.Flow
