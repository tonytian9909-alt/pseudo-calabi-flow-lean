module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smooth evolution with a loss of spatial derivatives

Pointwise evaluations suffice to identify a Banach-valued derivative
once the proposed derivative is norm-continuous. A compact set of
spatial profiles supplies norm-continuity from scalar continuity. The
time induction is simultaneous at every level of a scale of spaces.
-/
@[expose] public section
namespace Kahler.Scale
open Set Filter Topology MeasureTheory
open scoped ContDiff

variable {X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u v : ℝ → F} {I : Set ℝ} {t : ℝ}

theorem continuous_of_evaluations (ev : X → F →L[ℝ] ℝ)
    (sep : ∀ y z, (∀ x, ev x y = ev x z) → y = z)
    {K : Set F} (hc : IsCompact K) (maps : MapsTo u I K)
    (h : ∀ x, ContinuousOn (fun t => ev x (u t)) I) :
    ContinuousOn u I := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let e : K → X → ℝ := fun y x => ev x y
  have c : Continuous e := continuous_pi fun x => (ev x).continuous.comp continuous_subtypeVal
  have emb := (c.isClosedEmbedding (fun y z eq => Subtype.ext
    (sep y z (fun x => congrFun eq x)))).isEmbedding
  let w : I → K := fun t => ⟨u t, maps t.property⟩
  have cw : Continuous w := emb.continuous_iff.mpr
    (continuous_pi fun x => (h x).domRestrict)
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtypeVal.comp cw)

theorem derivative_of_evaluations [CompleteSpace F] (op : IsOpen I) (ord : OrdConnected I)
    (ev : X → F →L[ℝ] ℝ) (sep : ∀ y z, (∀ x, ev x y = ev x z) → y = z)
    (c : ContinuousOn v I)
    (d : ∀ r ∈ I, ∀ x, HasDerivAt (fun s => ev x (u s)) (ev x (v r)) r)
    (ht : t ∈ I) : HasDerivAt u (v t) t := by
  have hv : IntervalIntegrable v volume t t := IntervalIntegrable.refl
  have diff := intervalIntegral.integral_hasDerivAt_right hv
    (c.stronglyMeasurableAtFilter op t ht) (c.continuousAt (op.mem_nhds ht))
  refine (diff.add_const (u t)).congr_of_eventuallyEq ?_
  filter_upwards [op.mem_nhds ht] with r hr
  have sub := ord.uIcc_subset ht hr
  have hvr : IntervalIntegrable v volume t r := (c.mono sub).intervalIntegrable
  apply sep
  intro x
  rw [map_add, ← (ev x).intervalIntegral_comp_comm hvr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => d s (sub hs) x)
      (((ev x).continuous.comp_continuousOn (c.mono sub)).intervalIntegrable), sub_add_cancel]

variable {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
  [∀ j, CompleteSpace (E j)]

/-- Each level can consume the next level to compute its velocity.
For a quasilinear second-order equation one level typically represents
two spatial derivatives. -/
theorem time_smooth (op : IsOpen I) (ord : OrdConnected I)
    (z : ∀ j, ℝ → E j) (A : ∀ j, E (j+1) → E j)
    (ev : ∀ j, X → E j →L[ℝ] ℝ)
    (sep : ∀ j y w, (∀ x, ev j x y = ev j x w) → y = w)
    (precompact : ∀ j, ∃ K, IsCompact K ∧ MapsTo (z j) I K)
    (smooth : ∀ j t, t ∈ I → ContDiffAt ℝ ∞ (A j) (z (j+1) t))
    (scalar : ∀ j t, t ∈ I → ∀ x,
      HasDerivAt (fun s => ev j x (z j s)) (ev j x (A j (z (j+1) t))) t) :
    ∀ j, ContDiffOn ℝ ∞ (z j) I := by
  have ind (k : ℕ) : ∀ j, ContDiffOn ℝ k (z j) I := by
    induction k with
    | zero =>
      intro j
      obtain ⟨K, hc, sub⟩ := precompact j
      exact contDiffOn_zero.mpr (continuous_of_evaluations (ev j) (sep j) hc sub
        (fun x t ht => (scalar j t ht x).continuousAt.continuousWithinAt))
    | succ k ih =>
      intro j
      have h : ContDiffOn ℝ k (fun t => A j (z (j+1) t)) I := by
        intro t ht
        exact (((smooth j t ht).of_le (by simp : (k:WithTop ℕ∞) ≤ ∞)).comp t
          ((ih (j+1)).contDiffAt (op.mem_nhds ht))).contDiffWithinAt
      have d (t) (ht : t ∈ I) := derivative_of_evaluations (u := z j)
        op ord (ev j) (sep j) h.continuousOn (scalar j) ht
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen op]
      exact ⟨fun t ht => (d t ht).differentiableAt.differentiableWithinAt, by simp,
        h.congr fun t ht => (d t ht).deriv⟩
  exact fun j => contDiffOn_infty.mpr fun k => ind k j

/-- A scalar field is jointly smooth if at each finite order it can be
evaluated along a smooth path in a space with evaluation of that order.
The lifts need only agree after evaluation on the specified domain. -/
theorem spacetime [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : ℕ → Type*} [∀ j, NormedAddCommGroup (D j)] [∀ j, NormedSpace ℝ (D j)]
    {U : Set X} {f : ℝ → X → ℝ}
    (ev : ∀ j, D j → X → ℝ)
    (reg : ∀ j : ℕ, ContDiffOn ℝ j (fun z : D j × X => ev j z.1 z.2) (univ ×ˢ U))
    (lift : ∀ j, ∃ v : ℝ → D j, ContDiffOn ℝ ∞ v I ∧
      ∀ t ∈ I, ∀ x ∈ U, f t x = ev j (v t) x) :
    ContDiffOn ℝ ∞ (fun p : ℝ × X => f p.1 p.2) (I ×ˢ U) := by
  refine contDiffOn_infty.mpr fun j => ?_
  obtain ⟨v, hv, eq⟩ := lift j
  have h := (hv.of_le (by simp : (j : WithTop ℕ∞) ≤ ∞)).prodMap (contDiffOn_id (s := U))
  exact ((reg j).comp h (fun _ hp => ⟨mem_univ _, hp.2⟩)).congr
    fun p hp => eq p.1 hp.1 p.2 hp.2

end Kahler.Scale
