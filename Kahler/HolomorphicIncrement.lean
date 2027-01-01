module

public import Kahler.LocalExtension
public import Kahler.PluriharmonicConjugate
import Mathlib.Topology.Separation.Regular

/-! # Holomorphic increments near the diagonal of a compact set

Primitives need only exist locally. Two choices have locally constant
difference, so their increments agree near each point of the diagonal.
Shrinking the domains before passing to a finite subcover makes it
possible to choose a single function representing all these germs.
-/
@[expose] public section
namespace Kahler
open Set Filter Metric
open scoped Topology

/-- Realize compatible germs along a compact family of centers by one
function. Agreement is required only near centers in a domain, not on
the entire intersection of two domains. -/
theorem exists_germ_extension_on_compact {I X Y : Type*} [TopologicalSpace X]
    [RegularSpace X] [Nonempty Y] (c : I → X) (compact : IsCompact (range c))
    (V : I → Set X) (near : ∀ i, V i ∈ 𝓝 (c i)) (P : I → X → Y)
    (agree : ∀ i j, c i ∈ V j → P j =ᶠ[𝓝 (c i)] P i) :
    ∃ F : X → Y, ∀ i, F =ᶠ[𝓝 (c i)] P i := by
  classical
  choose W center sub using fun i => (hasBasis_opens_closure (c i)).mem_iff.mp (near i)
  obtain ⟨s,cover⟩ := compact.elim_finite_subcover W (fun i => (center i).2)
    (by rintro _ ⟨i,rfl⟩; exact mem_iUnion.mpr ⟨i,(center i).1⟩)
  let covered (x : X) := ∃ j : s, x ∈ W j.val
  let F (x : X) := if h : covered x then P h.choose.val x else Classical.arbitrary Y
  refine ⟨F,fun i => ?_⟩
  obtain ⟨l,hl,mem⟩ := mem_iUnion₂.mp (cover (mem_range_self i))
  have cov : ∀ᶠ x in 𝓝 (c i), covered x :=
    ((center l).2.eventually_mem mem).mono fun _ h => ⟨⟨l,hl⟩,h⟩
  have all : ∀ᶠ x in 𝓝 (c i), ∀ j : s, x ∈ W j.val → P j.val x = P i x := by
    refine eventually_all.mpr fun j => ?_
    by_cases hx : c i ∈ closure (W j.val)
    · exact (agree i j.val (sub j.val hx)).mono fun _ h _ => h
    · filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hx] with x h
      exact fun hw => (h (subset_closure hw)).elim
  filter_upwards [cov,all] with x h e
  exact (dite_eq_left h).trans (e h.choose h.choose_spec)

namespace ComplexCover
variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] {a : ComplexCover ι κ M}
  {U V K : Set M} {f : M → ℝ} {F G : M → ℂ} {x : M}

/-- Holomorphic in all charts at points of the specified domain. -/
def HolomorphicOn (a : ComplexCover ι κ M) (U : Set M) (H : M → ℂ) : Prop :=
  ∀ i y, y ∈ (a.e i).source → a.e i y ∈ U → DifferentiableAt ℂ (H ∘ a.e i) y

/-- Two lifts on different open sets need not differ by one constant
on the overlap. They do so near each point of that overlap. -/
theorem HolomorphicOn.sub_eventuallyEq (hF : a.HolomorphicOn U F) (hG : a.HolomorphicOn V G)
    (op : IsOpen U) (ov : IsOpen V) (eq : ∀ z ∈ U ∩ V, (F z).re = (G z).re)
    (hu : x ∈ U) (hv : x ∈ V) :
    (F - G) =ᶠ[𝓝 x] fun _ => F x - G x := by
  obtain ⟨i,hi⟩ := a.covers x
  let D := (a.e i).source ∩ a.e i ⁻¹' (U ∩ V)
  have hd : IsOpen D := (a.e i).isOpen_inter_preimage (op.inter ov)
  have mem : (a.e i).symm x ∈ D :=
    ⟨(a.e i).map_target hi, by rw [mem_preimage,(a.e i).right_inv hi]; exact ⟨hu,hv⟩⟩
  have dF : DifferentiableOn ℂ (F ∘ a.e i) D :=
    fun y hy => (hF i y hy.1 hy.2.1).differentiableWithinAt
  have dG : DifferentiableOn ℂ (G ∘ a.e i) D :=
    fun y hy => (hG i y hy.1 hy.2.2).differentiableWithinAt
  have h := sub_eventuallyEq_of_re_eq hd dF dG (fun _ hy => eq _ hy.2) mem
  filter_upwards [((a.e i).symm.continuousAt hi).eventually h,
    (a.e i).open_target.eventually_mem hi] with z hz ht
  simpa only [Pi.sub_apply,Function.comp_apply,(a.e i).right_inv ht,(a.e i).right_inv hi] using hz

variable [DecidableEq ι] (a)

/-- Integrate twice the Wirtinger derivative on a small coordinate ball,
then use holomorphic transitions to obtain a lift in every chart. -/
theorem exists_local_holomorphic (op : IsOpen U) (reg : a.TwiceOn U f)
    (zero : ∀ i y, y ∈ (a.e i).source → a.e i y ∈ U → a.hessian f i y = 0)
    (hx : x ∈ U) :
    ∃ (V : Set M) (H : M → ℂ), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      a.HolomorphicOn V H ∧ ∀ z ∈ V, (H z).re = f z := by
  obtain ⟨i,hi⟩ := a.covers x
  let y := (a.e i).symm x
  have hy : y ∈ (a.e i).source ∩ a.e i ⁻¹' U :=
    ⟨(a.e i).map_target hi, by rwa [mem_preimage,show a.e i y = x from (a.e i).right_inv hi]⟩
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp ((a.e i).isOpen_inter_preimage op) y hy
  obtain ⟨P,dP,p⟩ := exists_holomorphic_of_gram_zero isOpen_ball (convex_ball y r)
    ((reg i).mono sub) (fun z hz => zero i z (sub hz).1 (sub hz).2)
  let V := (a.e i).target ∩ (a.e i).symm ⁻¹' ball y r
  refine ⟨V,P ∘ (a.e i).symm,(a.e i).symm.isOpen_inter_preimage isOpen_ball,
    ⟨hi,mem_ball_self hr⟩,?_,?_,?_⟩
  · intro z hz
    have h : a.e i ((a.e i).symm z) ∈ U := (sub hz.2).2
    rwa [(a.e i).right_inv hz.1] at h
  · intro j w hw hz
    change DifferentiableAt ℂ (P ∘ ((a.e i).symm ∘ a.e j)) w
    exact (dP.differentiableAt (isOpen_ball.mem_nhds hz.2)).comp w
      ((a.transition j i w hw hz.1).differentiableAt (by simp))
  · intro z hz
    exact (p _ hz.2).trans (congrArg f ((a.e i).right_inv hz.1))

variable [RegularSpace M]

/-- One two-point function realizes the holomorphic increment near every
diagonal point over K. Its values away from this neighbourhood are free. -/
theorem exists_holomorphic_increment (op : IsOpen U) (compact : IsCompact K) (sub : K ⊆ U)
    (reg : a.TwiceOn U f)
    (zero : ∀ i y, y ∈ (a.e i).source → a.e i y ∈ U → a.hessian f i y = 0) :
    ∃ F : M → M → ℂ, ∀ x ∈ K, ∃ (V : Set M) (H : M → ℂ), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      a.HolomorphicOn V H ∧ (∀ z ∈ V, (H z).re = f z) ∧
      ∀ᶠ p : M × M in 𝓝 (x,x), F p.1 p.2 = H p.2 - H p.1 := by
  choose V H ov mem inside hol re using fun x : K =>
    a.exists_local_holomorphic op reg zero (sub x.property)
  let : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let c (x : K) : M × M := (x.val,x.val)
  let inc (x : K) (p : M × M) := H x p.2 - H x p.1
  have agree (x y : K) (h : c x ∈ V y ×ˢ V y) : inc y =ᶠ[𝓝 (c x)] inc x := by
    have germ := (hol y).sub_eventuallyEq (hol x) (ov y) (ov x)
      (fun z hz => (re y z hz.1).trans (re x z hz.2).symm) h.1 (mem x)
    exact (germ.prodMk_nhds germ).mono fun _ hz =>
      sub_eq_sub_iff_sub_eq_sub.mpr (hz.2.trans hz.1.symm)
  have cc : IsCompact (range c) := isCompact_range
    (continuous_subtypeVal.prodMk continuous_subtypeVal)
  obtain ⟨F,hF⟩ := exists_germ_extension_on_compact c cc (fun x => V x ×ˢ V x)
    (fun x => ((ov x).prod (ov x)).mem_nhds ⟨mem x,mem x⟩) inc agree
  refine ⟨fun s t => F (s,t),fun x hx => ?_⟩
  let i : K := ⟨x,hx⟩
  exact ⟨V i,H i,ov i,mem i,inside i,hol i,re i,hF i⟩

end ComplexCover
end Kahler
