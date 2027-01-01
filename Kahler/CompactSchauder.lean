module

public import Kahler.EuclideanSchauder
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! # Restricting the whole-space Schauder estimate to an interior support

The equation is only needed on the closed piece. At every time, including
both endpoints, uniqueness of the derivative forces its source to vanish
where the solution vanishes on a fixed spatial neighbourhood.
-/
@[expose] public section
namespace Kahler.Schauder
open Set Function Filter
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {β : ℝ} {A : W → Hess W →L[ℝ] ℝ} {K D : Set W}

omit [NormedSpace ℝ W] in
private theorem continuousOn_of_support [CompactSpace ↥D] {B : Type*} [TopologicalSpace B]
    [Zero B] (sub : K ⊆ interior D) {f : ℝ → W → B}
    (cont : ContinuousOn (uncurry f) (Icc 0 1 ×ˢ D))
    (out : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ K, f t x = 0) :
    ContinuousOn (uncurry f) (Icc 0 1 ×ˢ univ) := by
  have zero : ContinuousOn (uncurry f) (Icc 0 1 ×ˢ (interior D)ᶜ) :=
    (continuousOn_const (c := 0)).congr fun p hp => out p.1 hp.1 p.2 (mt (@sub p.2) hp.2)
  have closed : IsClosed D := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  apply (cont.union_of_isClosed zero (isClosed_Icc.prod closed)
    (isClosed_Icc.prod isOpen_interior.isClosed_compl)).mono
  intro p hp
  by_cases h : p.2 ∈ interior D
  · exact .inl ⟨hp.1,interior_subset h⟩
  exact .inr ⟨hp.1,h⟩

theorem WholeSpace.on_compact (h : WholeSpace W β) (hp : 0 < β) (ha : Uniform β A)
    [CompactSpace ↥D] (hk : IsCompact K) (sub : K ⊆ interior D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : ℝ → W → ℝ) (p : ℝ → Little.Space β ↥D ℝ),
      ContinuousOn (uncurry v) (Icc 0 1 ×ˢ D) → ContinuousOn p (Icc 0 1) → v 0 = 0 →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : D, ContDiffAt ℝ 2 (v t) x.val) →
      ContinuousOn (fun z : ℝ × W => fderiv ℝ (fderiv ℝ (v z.1)) z.2) (Icc 0 1 ×ˢ D) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ K, v t x = 0) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : D, HasDerivWithinAt (fun s => v s x)
        (A x (fderiv ℝ (fderiv ℝ (v t)) x.val) + Little.ev x (p t)) (Icc 0 1) t) →
      ∀ B : ℝ, 0 ≤ B → (∀ t ∈ Icc 0 1, ‖p t‖ ≤ B) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y,
      ‖fderiv ℝ (fderiv ℝ (v t)) x - fderiv ℝ (fderiv ℝ (v t)) y‖ ≤
        dist x y ^ β * (C * B) := by
  classical
  obtain ⟨C,hC,bound⟩ := h A ha
  obtain ⟨L,hL,ext⟩ := extension_bound hp hk sub
  have nn := zero_le_one.trans hL
  refine ⟨C*L,mul_nonneg hC nn,fun v p cv cp init sp hs out eq => ?_⟩
  let f (t : ℝ) (x : W) := if h : x ∈ D then Little.ev ⟨x,h⟩ (p t) else 0
  have val (t : ℝ) (x : D) : f t x = Little.ev x (p t) := dite_eq_left x.property
  have cf : ContinuousOn (uncurry f) (Icc 0 1 ×ˢ D) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let J := Icc (0 : ℝ) 1
    let m (z : ↥(J ×ˢ D)) : J × D := (⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩)
    have cm : Continuous m :=
      (continuous_subtypeVal.fst.subtype_mk _).prodMk (continuous_subtypeVal.snd.subtype_mk _)
    have joint := (Little.continuous_iff.mp (continuousOn_iff_continuous_domRestrict.mp cp)).1
    exact (joint.comp cm).congr (fun z => (val z.val.1 (m z).2).symm)
  have near (t) (ht : t ∈ Icc (0 : ℝ) 1) (x) (hx : x ∉ K) :
      v t =ᶠ[𝓝 x] (0 : W → ℝ) :=
    (hk.isClosed.isOpen_compl.eventually_mem hx).mono (fun y hy => out t ht y hy)
  have zero (t) (ht : t ∈ Icc (0 : ℝ) 1) (x) (hx : x ∉ K) :
      fderiv ℝ (fderiv ℝ (v t)) x = 0 := by
    rw [(near t ht x hx).fderiv.fderiv_eq, fderiv_zero, fderiv_zero, Pi.zero_apply]
  have dt (t) (ht : t ∈ Icc (0 : ℝ) 1) (x) (hx : x ∉ K) :
      HasDerivWithinAt (fun s => v s x) 0 (Icc 0 1) t :=
    (hasDerivWithinAt_const _ _ (0 : ℝ)).congr_of_mem (fun s hs => out s hs x hx) ht
  have global (t) (ht : t ∈ Icc (0 : ℝ) 1) (x : W) :
      HasDerivWithinAt (fun s => v s x)
        (A x (fderiv ℝ (fderiv ℝ (v t)) x) + f t x) (Icc 0 1) t := by
    by_cases hx : x ∈ D
    · rw [val t ⟨x,hx⟩]
      exact eq t ht ⟨x,hx⟩
    have off : x ∉ K := fun k => hx (interior_subset (sub k))
    rw [zero t ht x off, map_zero, zero_add, show f t x = 0 from dite_eq_right hx]
    exact dt t ht x off
  have vanish (t) (ht : t ∈ Icc (0 : ℝ) 1) (x) (hx : x ∉ K) : f t x = 0 := by
    have uniq := uniqueDiffOn_Icc_zero_one t ht
    have d := ((global t ht x).derivWithin uniq).symm.trans ((dt t ht x hx).derivWithin uniq)
    rwa [zero t ht x hx, map_zero, zero_add] at d
  have problem : Cauchy A v f := by
    refine ⟨⟨K,hk,fun t ht x hx => ⟨out t ht x hx,vanish t ht x hx⟩⟩,
      continuousOn_of_support sub cv out, continuousOn_of_support sub cf vanish, init, ?_,
      continuousOn_of_support (f := fun t => fderiv ℝ (fderiv ℝ (v t))) sub hs zero, global⟩
    intro t ht
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ D
    · exact sp t ht ⟨x,hx⟩
    exact contDiffAt_const.congr_of_eventuallyEq (near t ht x (fun k => hx (interior_subset (sub k))))
  intro B hB cap
  have e (t) (ht : t ∈ Icc (0 : ℝ) 1) := ext (f t) (p t) (val t) (vanish t ht)
  rw [mul_assoc C]
  refine bound v f problem (L * B) (mul_nonneg nn hB) (fun t ht x =>
    ((e t ht).1 x).trans ((cap t ht).trans (le_mul_of_one_le_left hB hL))) ?_
  exact fun t ht x y => ((e t ht).2 x y).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cap t ht) nn) (Real.rpow_nonneg dist_nonneg _))

end Kahler.Schauder
