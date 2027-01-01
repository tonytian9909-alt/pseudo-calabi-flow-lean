module

public import Kahler.ExactHessian
public import Kahler.FormDifference
public import Kahler.GlobalPrimitive
public import Kahler.LocalRefinement
public import Kahler.ReindexForm
public import Kahler.RechartDescent
public import Kahler.RechartVolume
import Kahler.CompatibleRegularity
import Mathlib.Tactic.Choose

/-! # Global real potentials for de Rham exact (1,1)-forms

The local decompositions may require several restrictions of one chart.
We repeat its index and then shrink the repeated charts. The only Poisson
solver used is the given one on the original background.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Set
open scoped ContDiff

variable {ι κ M J : Type*} [Fintype ι] [DecidableEq ι]

section Refinement
variable [TopologicalSpace M] [CompactSpace M] [T2Space M]
  {a : ComplexCover ι κ M} {T G : a.Form}

/-- A subordinate finite cover carrying holomorphic jumps. -/
theorem Form.DeRhamPrimitive.refine (p : T.DeRhamPrimitive) (hT : a.LocalGram T.coeff) :
    ∃ (s : Finset M) (cov : ∀ x, ∃ i : s, x ∈ (a.e (a.index i.val)).target)
      (r : (a.repeatCharts s cov).atlas.Shrink),
      Nonempty (r.pullForm ((a.repeatCharts s cov).reindexForm (fun _ => rfl) T)).DolbeaultPrimitive := by
  choose U f g op mem sub hf hg eq split using
    fun x => p.decompose hT (a.index x) _ (a.point_mem x)
  obtain ⟨s,cov,r,inside⟩ := a.exists_local_refinement U op mem sub
  let S := r.pullForm ((a.repeatCharts s cov).reindexForm (fun _ => rfl) T)
  let q : S.DeRhamPrimitive :=
    { α := fun i => p.α (a.index i.val)
      smooth := fun i => (p.smooth _).mono ((inside i).trans (sub _))
      change := fun i j y hi hj => p.change (a.index i.val) (a.index j.val) y hi.1 hj.1
      exterior := fun i y hi => p.exterior (a.index i.val) y hi.1 }
  refine ⟨s,cov,r,q.dolbeault_of_decomposition (fun i => f i.val) (fun i => g i.val)
    (fun i => (hf _).mono (inside i)) (fun i => (hg _).mono (inside i))
    (fun i => (eq _).mono (inside i)) ?_⟩
  exact fun i z hz => split i.val z (inside i hz)

/-- Restriction to the background atlas keeps the same real covector. -/
noncomputable def Form.DeRhamPrimitive.restrict (p : T.DeRhamPrimitive) (h : G.LocallyKahler) :
    (h.restrictForm T).DeRhamPrimitive where
  α i := p.α (h.old i)
  smooth i := (p.smooth (h.old i)).mono fun _ hy => h.mem hy
  change i j y hi hj := p.change (h.old i) (h.old j) y (h.mem hi) (h.target hj)
  exterior i y hi := p.exterior (h.old i) y (h.mem hi)

end Refinement

section Poisson
variable [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

omit [CompactSpace M] in
theorem Potential.ClassicalPoisson.rechart [Fintype κ] [Fintype J] {b : a.Potential}
    (solve : b.ClassicalPoisson ν) (r : a.Rechart J) : (r.pull b).ClassicalPoisson ν := by
  intro f hf mean
  rw [r.probability] at mean
  obtain ⟨v,hv,e⟩ := solve f (r.twice_iff.mp hf) mean
  refine ⟨v,r.twice hv,?_⟩
  rw [r.laplacian b hv]
  exact e

/-- The form may be indefinite. Only local real Hessians and de Rham
exactness are required, with no convexity requirement on chart sources. -/
theorem Potential.ClassicalPoisson.potential_of_exact [Fintype κ]
    {b : a.Potential} {T : a.Form} (solve : b.ClassicalPoisson ν) (hb : b.Smooth)
    (hT : a.LocalGram T.coeff) (p : T.DeRhamPrimitive) :
    ∃ v : M → ℝ, a.SmoothScalar v ∧
      ∀ i y, y ∈ (a.e i).source → a.hessian v i y = T.coeff i y := by
  obtain ⟨s,cov,r,⟨q⟩⟩ := p.refine hT
  let u := a.repeatCharts s cov
  have localT : u.atlas.LocalGram (u.reindexForm (fun _ => rfl) T).coeff :=
    fun i => hT (a.index i.val)
  obtain ⟨v,hv,e⟩ := (solve.rechart u).global_potential (u.pull_smooth hb) localT r q
  have sm := u.smooth_iff.mp hv
  exact ⟨v,sm,u.hessian_of_reindex (fun _ => rfl) T (fun i => (sm i).of_le (by simp)) e⟩

/-- A smooth initial metric in the background de Rham class yields
a smooth real perturbation on every original chart. -/
theorem Form.LocallyKahler.potential_of_same_class {G H : a.Form}
    (h : G.LocallyKahler) (k : H.LocallyKahler) (solve : h.potential.ClassicalPoisson ν)
    (same : Nonempty (H.diff G).DeRhamPrimitive) :
    ∃ v : M → ℝ, a.SmoothScalar v ∧
      ∀ i y, y ∈ (a.e i).source → G.coeff i y + a.hessian v i y = H.coeff i y := by
  obtain ⟨p⟩ := same
  obtain ⟨v,hv,e⟩ := solve.potential_of_exact h.smooth
    (h.restrictLocalGram (k.primitive.diff h.primitive)) (p.restrict h)
  have sm := h.compatible.smoothScalar_iff.mp hv
  have eq := h.hessian_of_restrict (H := H.diff G) (v := v) (fun i => (sm i).of_le (by simp)) e
  refine ⟨v,sm,fun i y hy => ?_⟩
  rw [eq i y hy]
  change G.coeff i y + (H.coeff i y - G.coeff i y) = _
  rw [add_comm, sub_add_cancel]

/-- The de Rham condition and the global potential condition describe
the same class of smooth metrics. -/
theorem Form.LocallyKahler.same_class_iff {G H : a.Form}
    (h : G.LocallyKahler) (k : H.LocallyKahler) (solve : h.potential.ClassicalPoisson ν) :
    Nonempty (H.diff G).DeRhamPrimitive ↔
      ∃ v : M → ℝ, a.SmoothScalar v ∧
        ∀ i y, y ∈ (a.e i).source → G.coeff i y + a.hessian v i y = H.coeff i y := by
  refine ⟨h.potential_of_same_class k solve,?_⟩
  rintro ⟨v,hv,eq⟩
  apply Form.deRham_of_hessian hv
  intro i y hy
  change a.hessian v i y = H.coeff i y - G.coeff i y
  rw [← eq i y hy, add_comm, add_sub_cancel_right]

end Poisson
end Kahler.ComplexCover
