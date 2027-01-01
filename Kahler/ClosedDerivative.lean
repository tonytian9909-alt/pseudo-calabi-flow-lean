module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.ContinuousMap.Compact

/-! # Closed graph of the interior derivative

On a compact set the two continuous fields carry the uniform topology.
The derivative is tested only at interior points. Density of the interior
is needed for uniqueness of the boundary values, not for closedness.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Set Filter
open scoped Topology

variable {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The extension by zero is used only in neighborhoods inside `K`. -/
def HasInteriorDeriv (K : Set X) (f : C(↥K,B)) (g : C(↥K,X →L[ℝ] B)) : Prop :=
  ∀ x, ∀ hx : x ∈ interior K, HasFDerivAt (Function.extend Subtype.val f 0)
    (g ⟨x,interior_subset hx⟩) x

namespace HasInteriorDeriv
variable {K : Set X} {f f₁ : C(↥K,B)} {g g₁ : C(↥K,X →L[ℝ] B)} {f' : X → B}

omit [NormedSpace ℝ X] [NormedSpace ℝ B] in
private theorem near (e : ∀ y : K, f' y = f y) {x : X} (hx : x ∈ interior K) :
    f' =ᶠ[𝓝 x] Function.extend Subtype.val f 0 := by
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  exact (e ⟨y,hy⟩).trans (Subtype.val_injective.extend_apply f 0 ⟨y,hy⟩).symm

theorem hasFDerivAt (h : HasInteriorDeriv K f g) (e : ∀ y : K, f' y = f y)
    {x : X} (hx : x ∈ interior K) : HasFDerivAt f' (g ⟨x,interior_subset hx⟩) x :=
  (h x hx).congr_of_eventuallyEq (near e hx)

theorem of_hasFDerivAt (e : ∀ y : K, f' y = f y)
    (d : ∀ x, ∀ hx : x ∈ interior K, HasFDerivAt f' (g ⟨x,interior_subset hx⟩) x) :
    HasInteriorDeriv K f g :=
  fun x hx => (d x hx).congr_of_eventuallyEq (near e hx).symm

theorem zero : HasInteriorDeriv K (0 : C(↥K,B)) 0 :=
  of_hasFDerivAt (f' := fun _ => 0) (fun _ => rfl) (fun x _ => hasFDerivAt_const 0 x)

theorem add (h : HasInteriorDeriv K f g) (h₁ : HasInteriorDeriv K f₁ g₁) :
    HasInteriorDeriv K (f + f₁) (g + g₁) :=
  of_hasFDerivAt (f' := Function.extend Subtype.val f 0 + Function.extend Subtype.val f₁ 0)
    (fun x => congrArg₂ (· + ·) (Subtype.val_injective.extend_apply f 0 x)
      (Subtype.val_injective.extend_apply f₁ 0 x))
    (fun x hx => (h x hx).add (h₁ x hx))

theorem smul (h : HasInteriorDeriv K f g) (r : ℝ) : HasInteriorDeriv K (r • f) (r • g) :=
  of_hasFDerivAt (f' := r • Function.extend Subtype.val f 0)
    (fun x => congrArg (r • ·) (Subtype.val_injective.extend_apply f 0 x))
    (fun x hx => (h x hx).const_smul r)

theorem unique (h : HasInteriorDeriv K f g) (h' : HasInteriorDeriv K f g₁)
    (dense : K ⊆ closure (interior K)) : g = g₁ := by
  have e : EqOn g g₁ {x : K | x.val ∈ interior K} :=
    fun x hx => (h x hx).unique (h' x hx)
  apply ContinuousMap.ext
  intro x
  apply e.closure g.continuous g₁.continuous
  apply closure_subtype.mpr
  refine closure_mono ?_ (dense x.property)
  exact fun y hy => ⟨⟨y,interior_subset hy⟩,hy,rfl⟩

end HasInteriorDeriv

omit [NormedSpace ℝ X] in
private theorem uniform_extension {Y I : Type*} [NormedAddCommGroup Y] {K : Set X}
    [CompactSpace ↥K] {p : I → C(↥K,Y)} {q : C(↥K,Y)} {l : Filter I} (h : Tendsto p l (𝓝 q)) :
    TendstoUniformlyOn (fun n => Function.extend Subtype.val (p n) 0)
      (Function.extend Subtype.val q 0) l K := by
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  simpa only [Function.comp_def, Subtype.val_injective.extend_apply] using
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp h)

theorem isClosed_hasInteriorDeriv (K : Set X) [CompactSpace ↥K] :
    IsClosed {p : C(↥K,B) × C(↥K,X →L[ℝ] B) | HasInteriorDeriv K p.1 p.2} := by
  refine isClosed_iff_forall_filter.mpr fun q l _ hp h x hx => ?_
  have v := uniform_extension ((continuous_fst.tendsto q).mono_left h)
  have w := uniform_extension ((continuous_snd.tendsto q).mono_left h)
  have near := mem_interior_iff_mem_nhds.mp hx
  have d := w.tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr near)
  rw [← Subtype.val_injective.extend_apply q.2 0 ⟨x,interior_subset hx⟩]
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (x := x) (f := fun p =>
    Function.extend Subtype.val p.1 0) d ?_ (eventually_of_mem near (fun _ => v.tendsto_at))
  refine eventually_of_mem (prod_mem_prod (le_principal_iff.mp hp)
    (isOpen_interior.mem_nhds hx)) ?_
  rintro ⟨p,y⟩ ⟨hp,hy⟩
  exact (hp y hy).congr_fderiv (Subtype.val_injective.extend_apply p.2 0
    ⟨y,interior_subset hy⟩).symm

end Kahler
