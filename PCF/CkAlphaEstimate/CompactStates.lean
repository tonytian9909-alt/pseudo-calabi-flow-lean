module

public import PCF.Convergence.LimitPotential
public import PCF.Continuation.CoverAnalysis
public import Kahler.AtlasFamily
import Mathlib.Tactic.NormNum

/-! # Compactness of normalized states in the restart topology

First compactify the values in the product topology. Recover every
spatial derivative on the unit balls, then the strong coordinates on
all the pieces of the partition. The two covers need not coincide.
-/
@[expose] public section
namespace PCF.Flow.CoverModel
open Kahler Spatial MeasureTheory Set Metric
open scoped Matrix.Norms.Operator ComplexOrder

universe u
variable {H : Type*} {X : Type u} {κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}

variable (s : c.SliceGeometry) (w : a.UnitAtlas) {U : Set H}
  (bounds : ∀ k : ℕ, ∃ C : ℝ, ∀ h ∈ U, ballNorm (a.localScalar (c.family.φ h)) k ≤ C)

omit [Nonempty X] [CompleteSpace E] [CompleteSpace F] in
include w bounds in
theorem pointwise_compact :
    IsCompact (closure (c.family.φ '' U)) := by
  obtain ⟨B,hb⟩ := bounds 0
  apply compact_pointwise_closure (C := B)
  rintro _ ⟨h,hh,rfl⟩ x
  exact (w.point (c.smoothGeometry.smooth h) 0 x).trans (hb h hh)

include s w bounds in
theorem SliceGeometry.compact_parameters
    {M : Matrix (Fin n) (Fin n) ℂ} (pos : M.PosDef)
    (low : ∀ h ∈ U, ∀ i, ∀ x ∈ ball 0 1, ((c.family.u h).metric i x - M).PosSemidef) :
    let K := closure (c.family.φ '' U)
    let D := (Subtype.val : K → X → ℝ) ⁻¹' (c.family.φ '' U)
    ∃ g : K → H, Continuous (c.coord ∘ g) ∧ U ⊆ range g ∧
      (∀ p : K, c.family.φ (g p) = p.val) ∧
      ∀ i, BallFamily D (fun p => a.localScalar (c.family.φ (g p)) i) := by
  intro K D
  have dense : Dense D := by
    simp [D,K,Subtype.dense_iff,inter_eq_right.mpr subset_closure]
  have reg : ∀ p ∈ D, a.SmoothScalar p.val := by
    intro p hp
    obtain ⟨h,_,e⟩ := hp
    rw [← e]
    exact c.smoothGeometry.smooth h
  have cap (k) : ∃ B : ℝ, ∀ p ∈ D, ballNorm (a.localScalar p.val) k ≤ B := by
    obtain ⟨B,hb⟩ := bounds k
    refine ⟨B,fun p hp => ?_⟩
    obtain ⟨h,hh,e⟩ := hp
    rw [← e]
    exact hb h hh
  have fam := w.ballfamily_of (f := Subtype.val) dense
    (fun x => (continuous_apply x).comp continuous_subtypeVal) reg cap
  obtain ⟨v,cv,ev⟩ := w.lift_family fam c.coordinates c.distance.chartBiLip
  have eq (p : K) (h : H) (e : c.family.φ h = p.val) : v p = c.coord h := by
    apply c.coordinates.injective
    apply c.lower.sep
    intro x
    exact (ev p x).trans ((congrFun e.symm x).trans (c.potential h x).symm)
  have realized (p : K) (hp : p ∈ D) : ∃ h, v p = c.coord h := by
    obtain ⟨h,_,e⟩ := hp
    exact ⟨h,eq p h e⟩
  have admissible : ∀ p, v p ∈ c.domain := by
    apply c.positive_limit w dense cv pos
    intro p hp i x hx
    obtain ⟨h,hh,e⟩ := hp
    rw [eq p h e, c.metric_coord]
    exact low h hh i x hx
  have smooth (p : K) : a.SmoothScalar (fun x => c.ev x (ι (v p))) := by
    rw [show (fun x => c.ev x (ι (v p))) = p.val from funext (ev p)]
    exact w.smooth_of_family fam p
  have left := s.recover_limits dense cv admissible smooth realized
  let g := c.state ∘ v
  have val (p : K) : c.family.φ (g p) = p.val := by
    funext x
    rw [← c.potential,show c.coord (g p) = v p from left p]
    exact ev p x
  refine ⟨g,cv.congr (fun p => (left p).symm),?_,val,?_⟩
  · intro h hh
    let p : K := ⟨c.family.φ h,subset_closure (mem_image_of_mem _ hh)⟩
    exact ⟨p,c.faithful (val p)⟩
  · intro i
    simp only [val]
    exact fam i

include s w bounds in
/-- A scalar continuous on smooth parameter families descends to
the compact enclosure in the strong topology. -/
theorem SliceGeometry.compact_with
    {M : Matrix (Fin n) (Fin n) ℂ} (pos : M.PosDef)
    (low : ∀ h ∈ U, ∀ i, ∀ x ∈ ball 0 1, ((c.family.u h).metric i x - M).PosSemidef)
    (J : H → ℝ)
    (cont : ∀ {A : Type u} [TopologicalSpace A] {D : Set A} {g : A → H},
      (∀ i, BallFamily D (fun p => a.localScalar (c.family.φ (g p)) i)) →
      Continuous (c.coord ∘ g) → Continuous (J ∘ g)) :
    letI := TopologicalSpace.induced c.coord inferInstance
    ∃ L, IsCompact L ∧ U ⊆ L ∧ ContinuousOn J L := by
  let : TopologicalSpace H := TopologicalSpace.induced c.coord inferInstance
  let : T2Space H := T2Space.of_injective_continuous c.coord_injective continuous_induced_dom
  let : CompactSpace ↥(closure (c.family.φ '' U)) :=
    isCompact_iff_compactSpace.mp (pointwise_compact w bounds)
  obtain ⟨g,cg,sub,_,fam⟩ := s.compact_parameters w bounds pos low
  have cg' : Continuous g := continuous_induced_rng.mpr cg
  refine ⟨range g,isCompact_range cg',sub,?_⟩
  have quotient := cg'.rangeFactorization.isClosedMap.isQuotientMap
    cg'.rangeFactorization (rangeFactorization_surjective (f := g))
  exact continuousOn_iff_continuous_domRestrict.mpr (quotient.continuous_iff.mpr (cont fam cg))

end PCF.Flow.CoverModel
