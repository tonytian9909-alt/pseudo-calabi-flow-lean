module

public import Kahler.FamilyInterior
public import Kahler.FamilyAlgebra
public import Kahler.FamilyComp
public import Kahler.FamilyJet
import Mathlib.Tactic.NormNum

/-! # Local second-order regularity of a parameterized family

The parameter space can be purely topological. The derivatives are
taken only in space, on a neighbourhood of each point.
-/
@[expose] public section
namespace Kahler.Little
open Set Filter Function
open scoped Topology

variable {A W V E : Type*} [TopologicalSpace A]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {β : ℝ} {b : A} {x : W}

structure JetFamilyAt (β : ℝ) (f : A → W → E) (b : A) (x : W) : Prop where
  regular : ∀ᶠ p : A × W in 𝓝 (b,x), ContDiffAt ℝ 2 (f p.1) p.2
  value : FamilyAt β f b x
  first : FamilyAt β (fun a => fderiv ℝ (f a)) b x
  second : FamilyAt β (fun a => fderiv ℝ (fderiv ℝ (f a))) b x

namespace JetFamilyAt
variable {f g : A → W → E} {K : Set W} [CompactSpace ↥K]

theorem congr (h : JetFamilyAt β f b x)
    (eq : ∀ᶠ p : A × W in 𝓝 (b,x), g p.1 p.2 = f p.1 p.2) :
    JetFamilyAt β g b x := by
  have e : ∀ᶠ p : A × W in 𝓝 (b,x), g p.1 =ᶠ[𝓝 p.2] f p.1 := by
    filter_upwards [eventually_eventually_nhds.mpr eq] with p hp
    exact ((continuous_const.prodMk continuous_id).tendsto p.2).eventually hp
  exact ⟨(h.regular.and e).mono fun _ k => k.1.congr_of_eventuallyEq k.2,
    h.value.congr eq, h.first.congr (e.mono fun _ k => k.fderiv_eq),
    h.second.congr (e.mono fun _ k => k.fderiv.fderiv_eq)⟩

theorem of_jet {u : A → Jet β K E} (hu : Continuous u)
    (e : ∀ a, ∀ y : K, f a y = Jet.ev y (u a)) (hx : x ∈ interior K) :
    JetFamilyAt β f b x := by
  refine ⟨?_, FamilyAt.of_interior hx (Jet.value.continuous.comp hu)
    (fun a y hy => e a ⟨y,interior_subset hy⟩),
    FamilyAt.of_interior hx (Jet.first.continuous.comp hu)
      (fun a _ hy => ((u a).hasFDerivAt (e a) hy).fderiv),
    FamilyAt.of_interior hx (Jet.second.continuous.comp hu)
      (fun a _ hy => ((u a).hasFDerivAt_fderiv (e a) hy).fderiv)⟩
  filter_upwards [continuousAt_snd.eventually (isOpen_interior.eventually_mem hx)] with p hp
  exact ((u p.1).contDiffOn (e p.1)).contDiffAt (isOpen_interior.mem_nhds hp)

theorem assemble (h : ∀ a y, y ∈ K → JetFamilyAt β f a y) :
    ∃ u : A → Jet β K E, Continuous u ∧ ∀ a, ∀ y : K, Jet.ev y (u a) = f a y :=
  Jet.exists_continuous_family (fun a y hy => (h a y hy).regular.self_of_nhds)
    (fun a y hy => (h a y hy).value) (fun a y hy => (h a y hy).first)
    (fun a y hy => (h a y hy).second)

end JetFamilyAt

section Smooth
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P} {f : P → W → E}

theorem spatial_fderiv {m n : WithTop ℕ∞} (h : ContDiffAt ℝ n (uncurry f) (p,x))
    (le : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun z : P × W => fderiv ℝ (f z.1) z.2) (p,x) := by
  apply ContDiffAt.fderiv (f := fun z : P × W => f z.1) (g := Prod.snd) _ contDiffAt_snd le
  exact h.comp ((p,x),x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)

theorem JetFamilyAt.of_contDiffAt (hb : 0 < β) (lt : β < 1)
    (h : ContDiffAt ℝ 3 (uncurry f) (p,x)) : JetFamilyAt β f p x := by
  have d := spatial_fderiv (m := 2) h (by norm_num)
  have d₂ := spatial_fderiv (f := fun a => fderiv ℝ (f a)) (m := 1) d (by norm_num)
  refine ⟨?_, FamilyAt.of_contDiffAt hb lt (h.of_le (by norm_num)),
    FamilyAt.of_contDiffAt hb lt (d.of_le (by norm_num)), FamilyAt.of_contDiffAt hb lt d₂⟩
  filter_upwards [h.eventually (by simp)] with z hz
  have fix : ContDiffAt ℝ 3 (f z.1) z.2 :=
    hz.comp (f := fun y => (z.1,y)) z.2 (contDiffAt_const.prodMk contDiffAt_id)
  exact fix.of_le (by norm_num)

end Smooth
end Kahler.Little
