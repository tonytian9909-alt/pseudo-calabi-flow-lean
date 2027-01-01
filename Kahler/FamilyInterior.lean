module

public import Kahler.HolderSpaces.LittleFamily

/-! # Reading a continuous family of fields on the interior of a compact piece -/
@[expose] public section
noncomputable section
namespace Kahler.Little
open Set Filter
open scoped Topology NNReal

variable {A X Y E F G : Type*} [TopologicalSpace A] [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {β : ℝ} {b : A} {x : X}

namespace FamilyAt
variable {f g : A → X → E}

theorem of_interior {K : Set X} [CompactSpace ↥K] (hx : x ∈ interior K)
    {u : A → Space β ↥K E} (hu : Continuous u)
    (e : ∀ a y, ∀ hy : y ∈ interior K, f a y = ev ⟨y,interior_subset hy⟩ (u a)) :
    FamilyAt β f b x := by
  classical
  let r : X → ↥K := fun y => if h : y ∈ K then ⟨y,h⟩ else ⟨x,interior_subset hx⟩
  have eq (y : X) (hy : y ∈ interior K) : r y = ⟨y,interior_subset hy⟩ :=
    dite_eq_left (interior_subset hy)
  have cr : ContinuousAt r x := by
    rw [ContinuousAt, tendsto_subtype_rng, eq x hx]
    apply tendsto_id.congr'
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact (congrArg Subtype.val (eq y hy)).symm
  obtain ⟨v,d⟩ := continuous_iff.mp hu
  have hv : ContinuousAt (fun z : A × X => ev (r z.2) (u z.1)) (b,x) :=
    v.continuousAt.comp (f := fun z : A × X => (z.1,r z.2))
      (continuousAt_fst.prodMk_nhds (cr.tendsto.comp continuousAt_snd))
  have hd : ContinuousAt (fun z : A × X × X =>
      quotient β (forget (u z.1)) (r z.2.1,r z.2.2)) (b,x,x) :=
    d.continuousAt.comp (f := fun z : A × X × X => (z.1,r z.2.1,r z.2.2))
      (continuousAt_fst.prodMk_nhds
        ((cr.tendsto.comp (continuous_snd.fst.tendsto (b,x,x))).prodMk_nhds (cr.tendsto.comp (continuous_snd.snd.tendsto (b,x,x)))))
  have near := isOpen_interior.eventually_mem hx
  refine ⟨hv.congr ?_, hd.congr ?_⟩
  · filter_upwards [continuousAt_snd.eventually near] with p hp
    rw [eq _ hp, e _ _ hp]
  · filter_upwards [continuousAt_snd.fst.eventually near, continuousAt_snd.snd.eventually near]
      with p h₁ h₂
    rw [quotient, quotient, eq _ h₁, eq _ h₂, e _ _ h₁, e _ _ h₂]
    rfl

end FamilyAt
end Kahler.Little
