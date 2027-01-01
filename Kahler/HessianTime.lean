module

public import Kahler.LinearizedPotential
import Kahler.ComplexHessianMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.NormNum

/-! # Time differentiation of the complex Hessian at endpoints

Time derivatives are taken within the given parameter set. Spatial slices
lie in open charts. At a time approached from the interior we can apply
Schwarz symmetry on the product, without extending the potential in time.
-/

@[expose] public section
namespace Kahler
open Set Filter Function
open scoped Topology ContDiff Matrix.Norms.Operator

variable {I : Set ℝ} {t : ℝ}

section Spatial
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {D : Set E} {x : E} {f : ℝ → E → V} {v : E → V}

/-- A prescribed velocity agrees locally with the time component of the
joint derivative, including at endpoints. -/
private theorem time_germ (unique : UniqueDiffOn ℝ I) (op : IsOpen D)
    (sm : ContDiffOn ℝ 1 (uncurry f) (I ×ˢ D)) (ht : t ∈ I) (hx : x ∈ D)
    (dt : ∀ z ∈ D, HasDerivWithinAt (fun r => f r z) (v z) I t) :
    v =ᶠ[𝓝 x] fun z => fderivWithin ℝ (uncurry f) (I ×ˢ D) (t,z) (1,0) := by
  filter_upwards [op.eventually_mem hx] with z hz
  have d := (sm.differentiableOn one_ne_zero (t,z) ⟨ht,hz⟩).hasFDerivWithinAt
  have time := d.comp_hasDerivWithinAt (t := I ×ˢ D) (s := I) t
    (((hasDerivAt_id' t).prodMk (hasDerivAt_const t z)).hasDerivWithinAt)
    (fun _ hr => ⟨hr,hz⟩)
  exact (unique t ht).eq_deriv _ (dt z hz) time

/-- Interchange the time derivative with one spatial derivative in
operator norm. The velocity only needs to be specified at time `t`. -/
theorem hasDerivWithinAt_spatial (unique : UniqueDiffOn ℝ I) (op : IsOpen D)
    (sm : ContDiffOn ℝ 2 (uncurry f) (I ×ˢ D))
    (ht : t ∈ I) (hi : t ∈ closure (interior I)) (hx : x ∈ D)
    (dt : ∀ z ∈ D, HasDerivWithinAt (fun r => f r z) (v z) I t) :
    HasDerivWithinAt (fun r => fderiv ℝ (f r) x) (fderiv ℝ v x) I t := by
  let F := uncurry f
  let S := I ×ˢ D
  let G := fderivWithin ℝ F S
  let L := ContinuousLinearMap.inr ℝ ℝ E
  have us := unique.prod op.uniqueDiffOn
  have hs : (t,x) ∈ closure (interior S) := by
    rw [interior_prod_eq, closure_prod_eq, op.interior_eq]
    exact ⟨hi,subset_closure hx⟩
  have sym := (sm (t,x) ⟨ht,hx⟩).isSymmSndFDerivWithinAt (by simp) us hs ⟨ht,hx⟩
  have reg : ContDiffOn ℝ 1 G S := sm.fderivWithin us (by norm_num)
  have d := (reg.differentiableOn one_ne_zero (t,x) ⟨ht,hx⟩).hasFDerivWithinAt
  have dx := d.comp_hasFDerivAt x (hasFDerivAt_prodMk_right t x)
    ((op.eventually_mem hx).mono fun _ hz => ⟨ht,hz⟩)
  have eq : fderiv ℝ v x = (fderivWithin ℝ G S (t,x) (1,0)).comp L := by
    ext u
    rw [(time_germ unique op (sm.of_le (by norm_num)) ht hx dt).fderiv_eq]
    change fderiv ℝ (fun y => (G ∘ fun z => (t,z)) y (1,0)) x u = _
    rw [fderiv_clm_apply dx.differentiableAt (differentiableAt_const _), dx.fderiv]
    simpa [L] using sym (0,u) (1,0)
  rw [eq]
  have time := d.comp_hasDerivWithinAt (s := I) (t := S) t
    (((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt)
    (fun _ hr => ⟨hr,hx⟩)
  have der := time.clm_comp (hasDerivWithinAt_const t I L)
  rw [ContinuousLinearMap.comp_zero, add_zero] at der
  refine der.congr_of_mem ?_ ht
  intro r hr
  have df := (sm.differentiableOn (by norm_num) (r,x) ⟨hr,hx⟩).hasFDerivWithinAt
  exact (df.comp_hasFDerivAt x (hasFDerivAt_prodMk_right r x)
    ((op.eventually_mem hx).mono fun _ hz => ⟨hr,hz⟩)).fderiv

end Spatial

namespace ComplexCover
open ComplexHessian ComplexCoordinates
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {U : ℝ → M → ℝ} {i : κ} {y : ι → ℂ}

theorem hessian_hasDerivWithinAt (unique : UniqueDiffOn ℝ I)
    (sm : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (ι → ℂ) => U z.1 (a.e i z.2))
      (I ×ˢ (a.e i).source))
    (ht : t ∈ I) (hi : t ∈ closure (interior I)) (hy : y ∈ (a.e i).source) :
    HasDerivWithinAt (fun s => a.hessian (U s) i y)
      (a.hessian (fun x => derivWithin (fun s => U s x) I t) i y) I t := by
  let D := (a.e i).source
  let f := fun s => U s ∘ a.e i
  let v := fun z => derivWithin (fun s => f s z) I t
  have op := (a.e i).open_source
  have reg : ContDiffOn ℝ ∞ (uncurry f) (I ×ˢ D) := sm i
  have dt (z) (hz : z ∈ D) : HasDerivWithinAt (fun s => f s z) (v z) I t := by
    have r : ContDiffOn ℝ ∞ (fun s => f s z) I :=
      reg.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hs => ⟨hs,hz⟩)
    exact (r.differentiableOn (by simp) t ht).hasDerivWithinAt
  have sv : ContDiffAt ℝ 2 v y := by
    have c := reg.fderivWithin (unique.prod op.uniqueDiffOn) (m := 2) (by simp)
    have h : ContDiffOn ℝ 2 (fun z => fderivWithin ℝ (uncurry f) (I ×ˢ D) (t,z)) D :=
      c.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => ⟨ht,hz⟩)
    exact ((h.contDiffAt (op.mem_nhds hy)).clm_apply contDiffAt_const).congr_of_eventuallyEq
      (time_germ unique op (reg.of_le (by simp)) ht hy dt)
  have sf (s) (hs : s ∈ I) : ContDiffAt ℝ 2 (f s) y := by
    have r : ContDiffOn ℝ ∞ (f s) D :=
      reg.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => ⟨hs,hz⟩)
    exact (r.contDiffAt (op.mem_nhds hy)).of_le (by simp)
  have df : ContDiffOn ℝ 2 (uncurry fun s => fderiv ℝ (f s)) (I ×ˢ D) :=
    (reg.of_le (show (2 : WithTop ℕ∞) + 1 ≤ ∞ by simp)).fderiv_right op
  have d := hasDerivWithinAt_spatial unique op df ht hi hy (fun z hz =>
    hasDerivWithinAt_spatial unique op (reg.of_le (by simp)) ht hi hz dt)
  change HasDerivWithinAt _ (gram X Y (PotentialChart.complexify v) y) I t
  rw [gram_eq_fromRealSecond sv]
  refine (fromRealSecond.hasFDerivAt.comp_hasDerivWithinAt t d).congr_of_mem ?_ ht
  intro s hs
  exact gram_eq_fromRealSecond (sf s hs)

theorem hessian_hasDerivWithinAt_of_convex (unique : UniqueDiffOn ℝ I) (cv : Convex ℝ I)
    (sm : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (ι → ℂ) => U z.1 (a.e i z.2))
      (I ×ˢ (a.e i).source))
    (ht : t ∈ I) (hy : y ∈ (a.e i).source) :
    HasDerivWithinAt (fun s => a.hessian (U s) i y)
      (a.hessian (fun x => derivWithin (fun s => U s x) I t) i y) I t := by
  refine hessian_hasDerivWithinAt unique sm ht ?_ hy
  have := accPt_principal_iff_nhdsWithin.mp (unique t ht).accPt
  obtain ⟨s,hs,ne⟩ := Filter.nonempty_of_mem
    (self_mem_nhdsWithin (a := t) (s := I \ {t}))
  have nt : I.Nontrivial := ⟨s,hs,t,ht,ne⟩
  rw [cv.closure_interior_eq_closure_of_nonempty_interior
    (cv.nontrivial_iff_nonempty_interior.mp nt)]
  exact subset_closure ht

end ComplexCover
end Kahler
