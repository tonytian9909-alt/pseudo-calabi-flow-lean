module

public import Kahler.IncrementGerm
public import Kahler.CoverAutomorphism

/-! # A simultaneous holomorphic cocycle on a finite family of compact sets

Choose the displacement neighbourhood after fixing all pairwise germs.
The same neighbourhood controls both the transported real parts and all
triple relations. No connectivity of the overlaps is needed.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Filter Set
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [T2Space M] [CompactSpace M] {a : ComplexCover ι κ M}

theorem aut₀_hol (a : ComplexCover ι κ M) (g : a.Aut₀) :
    a.MapsHolomorphically (fun x => g • x) :=
  (a.aut₀_complex g).mapsHolomorphically (e := MulAction.toPerm g) (a.aut₀_complex g⁻¹)

theorem IncrementAt.eventually_holomorphic {K : Set M} {f : M → ℝ} {F : M → M → ℂ}
    (hk : IsCompact K) (h : ∀ x ∈ K, a.IncrementAt f F x) :
    ∀ᶠ g : a.Aut₀ in 𝓝 1, ∀ x ∈ K, (F x (g • x)).re = f (g • x) - f x ∧
      ∀ i y, y ∈ (a.e i).source → a.e i y = x →
        DifferentiableAt ℂ ((fun t => F t (g • t)) ∘ a.e i) y := by
  let P (z : M × M) := (F z.1 z.2).re = f z.2 - f z.1 ∧
    ∀ σ : M → M, a.MapsHolomorphically σ → σ z.1 = z.2 →
      ∀ i y, y ∈ (a.e i).source → a.e i y = z.1 →
        DifferentiableAt ℂ ((fun t => F t (σ t)) ∘ a.e i) y
  refine (eventually_graph (G := a.Aut₀) (P := P) hk (fun x hx => (h x hx).along)).mono ?_
  exact fun g e x hx => ⟨(e x hx).1,(e x hx).2 _ (a.aut₀_hol g) rfl⟩

variable [Fintype κ] {f : κ → M → ℝ} {F : κ → κ → M → M → ℂ}
  {K : κ → Set M}

omit [DecidableEq ι] in
theorem IncrementAt.eventually_cocycle (hk : ∀ i, IsCompact (K i))
    (h : ∀ i j x, x ∈ K i ∩ K j → a.IncrementAt (f i - f j) (F i j) x) :
    ∀ᶠ g : a.Aut₀ in 𝓝 1, ∀ i j k x, x ∈ K i → x ∈ K j → x ∈ K k →
      F i k x (g • x) - F j k x (g • x) = F i j x (g • x) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  have c := ((hk i).inter (hk j)).inter (hk k)
  let P (z : M × M) := F i k z.1 z.2 - F j k z.1 z.2 = F i j z.1 z.2
  suffices ∀ x ∈ (K i ∩ K j) ∩ K k, ∀ᶠ z in 𝓝 (x,x), P z from
    (eventually_graph (G := a.Aut₀) c this).mono fun _ e x hi hj hl => e x ⟨⟨hi,hj⟩,hl⟩
  rintro x ⟨⟨hi,hj⟩,hl⟩
  have e := (h i k x ⟨hi,hl⟩).sub (h j k x ⟨hj,hl⟩)
  rw [sub_sub_sub_cancel_right] at e
  exact e.unique (h i j x ⟨hi,hj⟩)

end Kahler.ComplexCover
