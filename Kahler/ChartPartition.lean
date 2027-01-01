module

public import Kahler.PartitionSmoothing

/-! # Smooth cutoffs for an atlas of open parametrizations

The covering condition involves only the targets. Differentiating
a cutoff in a particular chart uses C¹ regularity on its source. The
point parametrizations need only be C¹ at their chosen centers.
-/
@[expose] public section
noncomputable section
namespace Kahler
open scoped Manifold ContDiff
open Set

variable {D H M V E κ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V]

/-- A partition indexed by the original charts, without a refinement. -/
structure ChartPartition (I : ModelWithCorners ℝ D H) (e : κ → OpenPartialHomeomorph V M) where
  ρ : SmoothPartitionOfUnity κ I M univ
  subordinate : ρ.IsSubordinate (fun i => (e i).target)

namespace ChartPartition

/-- A compact Hausdorff manifold meets these hypotheses. The choice
of partition is independent of all subsequent point charts. -/
def of_cover (I : ModelWithCorners ℝ D H) [FiniteDimensional ℝ D]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (e : κ → OpenPartialHomeomorph V M) (cover : ∀ x, ∃ i, x ∈ (e i).target) :
    ChartPartition I e :=
  let h := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i => (e i).target) (fun i => (e i).open_target)
    (fun x _ => mem_iUnion.mpr (cover x))
  ⟨h.choose, h.choose_spec⟩

variable {I : ModelWithCorners ℝ D H} {e : κ → OpenPartialHomeomorph V M}
  (p : ChartPartition I e)

def w (i : κ) : M → ℝ := p.ρ i

theorem smooth (i : κ) : ContMDiff I 𝓘(ℝ) ∞ (p.w i) :=
  (p.ρ i).contMDiff

theorem continuous (i : κ) : Continuous (p.w i) := (p.smooth i).continuous

theorem nonneg (i : κ) (x : M) : 0 ≤ p.w i x := p.ρ.nonneg i x

theorem le_one (i : κ) (x : M) : p.w i x ≤ 1 := p.ρ.le_one i x

theorem one [Fintype κ] (x : M) : ∑ i, p.w i x = 1 := by
  rw [← finsum_eq_sum_of_fintype]
  exact p.ρ.sum_eq_one (mem_univ x)

theorem support (i : κ) : tsupport (p.w i) ⊆ (e i).target := p.subordinate i

section
variable [NormedSpace ℝ V]

theorem smooth_on (i : κ) (he : ContMDiffOn 𝓘(ℝ,V) I ∞ (e i) (e i).source) :
    ContDiffOn ℝ ∞ (p.w i ∘ e i) (e i).source :=
  ((p.smooth i).comp_contMDiffOn he).contDiffOn

theorem cutoff (i : κ) (he : ContMDiffOn 𝓘(ℝ,V) I 1 (e i) (e i).source) :
    ContDiffOn ℝ 1 (p.w i ∘ e i) (e i).source :=
  (((p.smooth i).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn he).contDiffOn

/-- For inverse charts the smoothness premise follows from membership
of the coordinate map in the maximal atlas. -/
theorem cutoff_of_chart [ChartedSpace V M] (r : ChartPartition 𝓘(ℝ,V) e) (i : κ)
    (he : (e i).symm ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ M) :
    ContDiffOn ℝ 1 (r.w i ∘ e i) (e i).source :=
  (r.smooth_on i (contMDiffOn_symm_of_mem_maximalAtlas he)).of_le (by simp)

end

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → M} {y : E}

theorem smooth_at (i : κ) (hq : ContMDiffAt 𝓘(ℝ,E) I ∞ q y) :
    ContDiffAt ℝ ∞ (p.w i ∘ q) y :=
  (((p.smooth i) (q y)).comp y hq).contDiffAt

theorem diff (i : κ) (hq : ContMDiffAt 𝓘(ℝ,E) I 1 q y) :
    DifferentiableAt ℝ (p.w i ∘ q) y :=
  ((((p.smooth i) (q y)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp y hq).contDiffAt.differentiableAt
    one_ne_zero

end ChartPartition
end Kahler
