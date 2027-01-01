module

public import PCF.ShortTime.MetricUniqueness
public import Kahler.HermitianVariation
public import Kahler.JointHessian
import Mathlib.Tactic.Choose

/-! # The unique family of Hermitian forms on the original tangent spaces -/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set
open scoped Manifold ContDiff Matrix.Norms.Operator ComplexOrder

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
  {g g₀ : HermitianField (Fin n) X} {h : g.IsKahler}
  {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure] {U : ℝ → X → ℝ}
local notation "W" => (Fin n → ℂ)
local notation "A" => ComplexCover.of_manifold (Fin n) X
local notation "D" => ComplexCover.fullAtlas (Fin n) X
local notation "H" => h.toForm.locallyKahler

/-- Realize the solution as a family of tangent tensors. Smoothness and
the potential formula hold in every preferred chart. Testing the equation
of a competing field on the selected cover suffices for equality. -/
theorem UniqueMetricFlow.tangent :
    letI := (H).potential.chartMetric
    UniqueMetricFlow (H) ν g₀.toForm U →
    ∃ m : ℝ → HermitianField (Fin n) X, m 0 = g₀ ∧
      (∀ t ∈ Ici 0, (m t).IsKahler) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × W => (m z.1).matrix i z.2)
        (Ici 0 ×ˢ (chartAt W i).target)) ∧
      (∀ t ∈ Ici 0, ∀ i y, y ∈ (chartAt W i).target →
        (m t).matrix i y = g.matrix i y + (D).hessian (U t) i y) ∧
      UniqueMetricEvolution (H) ν g₀.toForm (fun t => (m t).toForm) ∧
      ∀ I : Set ℝ, Convex ℝ I → UniqueDiffOn ℝ I → 0 ∈ I → I ⊆ Ici 0 →
        ∀ k : ℝ → HermitianField (Fin n) X, k 0 = g₀ →
          MetricEvolution (H) ν (fun t => (k t).toForm) I → EqOn m k I := by
  let := (H).potential.chartMetric
  intro sol
  have original := (H).compatible.joint (u := U) le_rfl sol.path.smooth
  have full := (ComplexCover.fullAtlas_compatible (Fin n) X).joint (u := U) le_rfl original
  have sm (t) (ht : t ∈ Ici 0) : (A).SmoothScalar (U t) :=
    ComplexCover.regular_slice (u := U) original ht
  have pos (t) (ht : t ∈ Ici 0) : ∀ i y, y ∈ ((A).e i).source →
      (g.coeff i y + (A).hessian (U t) i y).PosDef := by
    obtain ⟨_,_,e⟩ := sol.path.equation t ht
    exact fun _ _ hy => (H).positive_of_represented e.represented hy
  let : Nonempty (HermitianField (Fin n) X) := ⟨g⟩
  choose! m kahler coeff using fun t (ht : t ∈ Ici 0) => h.perturb (sm t ht) (pos t ht)
  have eq (t) (ht : t ∈ Ici 0) : HasMetric g.toForm (m t).toForm (U t) :=
    fun i y hy => (coeff t ht i.val y hy).symm
  have init : m 0 = g₀ := HermitianField.ext_of_coeff ((eq 0 self_mem_Ici).coeff_eq sol.initial)
  have joint (i : X) : ContDiffOn ℝ ∞ (fun z : ℝ × W => (m z.1).matrix i z.2)
      (Ici 0 ×ˢ (chartAt W i).target) := by
    have base : ContDiffOn ℝ ∞ (fun z : ℝ × W => g.matrix i z.2)
        (Ici 0 ×ˢ (chartAt W i).target) := (h.smooth i).comp contDiffOn_snd fun _ hz => hz.2
    exact (base.add (ComplexCover.joint_hessian (a := D) (U := U) full i)).congr
      fun z hz => coeff z.1 hz.1 i z.2 hz.2
  have path : MetricPath g.toForm (fun t => (m t).toForm) (Ici 0) :=
    ⟨fun t ht => (kahler t ht).toForm.locallyKahler,
      fun t ht => (eq t ht).exact (sm t ht), fun i => joint i.val⟩
  obtain ⟨L,law,read⟩ := sol.coefficients
  have unique : UniqueMetricEvolution (H) ν g₀.toForm (fun t => (m t).toForm) := by
    refine ⟨(eq 0 self_mem_Ici).coeff_eq sol.initial,
      (metricEvolution_iff (convex_Ici _) (uniqueDiffOn_Ici _) eq original path).mpr sol.path,
      fun I cv ud zero sub k p same t ht i y hy => ?_⟩
    exact ((eq t (sub ht)).coeff_eq (read t (sub ht)) i y hy).trans
      (law.compare I cv ud zero sub k p same t ht i y hy)
  refine ⟨m,init,kahler,joint,coeff,unique,fun I cv ud zero sub k same p t ht => ?_⟩
  exact HermitianField.ext_of_coeff (unique.compare I cv ud zero sub _ p
    (by rw [same]; exact fun _ _ _ => rfl) t ht)

end PCF.Flow
