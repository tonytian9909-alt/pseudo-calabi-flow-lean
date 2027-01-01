module

public import Kahler.CoverTensor
public import Kahler.CoverShrink
import Mathlib.Tactic.Choose

/-! # Background covariant Cᵏ norm

Take the maximum over orders and the supremum over the entire cover.
Zero gives the empty base its usual norm. A finite shrinking is used
only in the proof of boundedness. It does not enter the definition.
-/

@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Module Set Kahler.Covariant
open scoped ContDiff

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {m : ℕ}
local notation "W" => (ι → ℂ)

def covariantValues (b : a.Potential) (T : κ → W → Tensor W m) (k : ℕ) : Set ℝ :=
  insert 0 {z | ∃ i y, y ∈ (a.e i).source ∧ ∃ e, IsFrame (b.realChart i y) e ∧
    ∃ j ≤ k, z = normInFrame (b.realChart i) (T i) j y e}

def covariantNorm (b : a.Potential) (T : κ → W → Tensor W m) (k : ℕ) : ℝ :=
  sSup (b.covariantValues T k)

variable {T : κ → (ι → ℂ) → Tensor (ι → ℂ) m} {k : ℕ} {C : ℝ}

theorem covariantNorm_le (h : C ∈ upperBounds (b.covariantValues T k)) :
    b.covariantNorm T k ≤ C :=
  csSup_le ⟨0, mem_insert _ _⟩ h

theorem exists_frame (b : a.Potential) {i : κ} {y : W} (hi : y ∈ (a.e i).source) :
    ∃ e, IsFrame (b.realChart i y) e :=
  exists_frame_realMetricForm (b.positive i y hi)

variable [Finite κ] [CompactSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The comparison constant is independent of f, its derivative bound and the evaluation point. -/
theorem Smooth.covariant_bound (hb : b.Smooth) (r : a.Shrink)
    (L : F →L[ℝ] Tensor W m) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : κ → W → F, (∀ i, ContDiffOn ℝ ∞ (f i) (a.e i).source) →
      a.IsTensorField (fun i => L ∘ f i) → ∀ A : ℝ, 0 ≤ A →
      (∀ i, ∀ y ∈ closure (r.atlas.e i).source, DerivativeBoundAt (f i) k y A) →
      D * A ∈ upperBounds (b.covariantValues (fun i => L ∘ f i) k) := by
  have reg (i) : ContDiffOn ℝ ∞ (b.realChart i) (a.e i).source :=
    fun _ hy => (hb.realChart_at hy).contDiffWithinAt
  choose B _ cap using fun i =>
    normInFrame_through (a.e i).open_source (reg i) (fun _ hy => (b.realChart_metric hy).2)
      (r.compact_source i).1 (r.compact_source i).2 L k
  obtain ⟨D,le⟩ := (finite_range B).bddAbove
  refine ⟨max 0 D,le_max_left _ _,fun f sm field A ha bound z hz => ?_⟩
  rcases hz with rfl | ⟨i,y,hi,e,he,l,hl,rfl⟩
  · exact mul_nonneg (le_max_left _ _) ha
  obtain ⟨j,hj⟩ := r.atlas.covers (a.e i y)
  have hx := r.target hj
  have hy : a.tr i j y ∈ closure (r.atlas.e j).source :=
    subset_closure ((r.atlas.e j).map_target hj)
  have he' := b.frame_transition hi hx he
  rw [normInFrame_transition hb (fun i => L.contDiff.comp_contDiffOn (sm i)) field hi hx he he']
  exact (cap j _ (sm j) _ hy A (bound j _ hy) _ he' l hl).trans
    (mul_le_mul_of_nonneg_right ((le (mem_range_self j)).trans (le_max_right _ _)) ha)

variable [T2Space X]

theorem covariantValues_bddAbove (hb : b.Smooth)
    (sm : ∀ i, ContDiffOn ℝ ∞ (T i) (a.e i).source) (field : a.IsTensorField T) (k : ℕ) :
    BddAbove (b.covariantValues T k) := by
  let r := a.shrink
  choose B _ est using fun i => DerivativeBoundAt.on_compact (a.e i).open_source (sm i)
    (r.compact_source i).1 (r.compact_source i).2 k
  obtain ⟨D,le⟩ := (finite_range B).bddAbove
  obtain ⟨C,_,cap⟩ := hb.covariant_bound r (ContinuousLinearMap.id ℝ (Tensor W m)) k
  exact ⟨_,cap T sm field (max 0 D) (le_max_left _ _) fun i y hy =>
    (est i y hy).mono le_rfl ((le (mem_range_self i)).trans (le_max_right _ _))⟩

theorem normInFrame_le_covariantNorm (hb : b.Smooth)
    (sm : ∀ i, ContDiffOn ℝ ∞ (T i) (a.e i).source) (field : a.IsTensorField T)
    {i : κ} {y : W} (hi : y ∈ (a.e i).source) {e : Fin (finrank ℝ W) → W}
    (he : IsFrame (b.realChart i y) e) {j : ℕ} (hj : j ≤ k) :
    normInFrame (b.realChart i) (T i) j y e ≤ b.covariantNorm T k :=
  le_csSup (covariantValues_bddAbove hb sm field k) (Or.inr ⟨i,y,hi,e,he,j,hj,rfl⟩)

end Kahler.ComplexCover.Potential
