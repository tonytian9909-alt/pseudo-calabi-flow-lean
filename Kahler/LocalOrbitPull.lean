module

public import Kahler.FormDifference
public import Kahler.HermitianPullEquiv
import Kahler.PerturbedForm

/-! # Pullback of perturbed forms on the local potential atlas

The point map is kept fixed. Equality on the restricted charts descends
because both the source perturbation and the target pullback are forms
on the original cover. No normalized representative is required.
-/
@[expose] public section
namespace Kahler.ComplexCover
open ComplexCoordinates

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {σ : C(M,M)}

theorem Compatible.biholomorphicMaps_eq {J : Type*} {c : ComplexCover ι J M}
    (compat : a.Compatible c) : c.biholomorphicMaps = a.biholomorphicMaps := by
  rw [← c.automorphisms_range_biholomorphic, ← a.automorphisms_range_biholomorphic,
    compat.automorphisms_eq]

variable [DecidableEq ι]

theorem mapsHolomorphically_of_biholomorphic (hσ : σ ∈ a.biholomorphicMaps) :
    a.MapsHolomorphically σ := by
  rw [← a.automorphisms_range_biholomorphic] at hσ
  obtain ⟨e,rfl⟩ := hσ
  obtain ⟨d,d'⟩ := (a.mem_automorphisms e.val).mp e.property
  exact d.mapsHolomorphically (e := e.val.toEquiv) d'

namespace Form.LocallyKahler

variable [CompactSpace M] {G : a.Form} (h : G.LocallyKahler) {f g : M → ℝ}

theorem biholomorphicMaps_eq : h.atlas.biholomorphicMaps = a.biholomorphicMaps :=
  h.compatible.biholomorphicMaps_eq

/-- Transport a Hermitian pairing identity for arbitrary forms across
the restriction. Neither form needs to be positive. -/
theorem pullsCoefficients_iff (S T : a.Form) (d : a.MapsHolomorphically σ) :
    h.atlas.PullsCoefficients (h.restrictForm S).coeff (h.restrictForm T).coeff σ ↔
      a.PullsCoefficients S.coeff T.coeff σ := by
  constructor
  · intro pull
    have eq : ∀ i y, y ∈ (a.e i).source → S.coeff i y = (T.pullback d).coeff i y := by
      apply h.coeff_eq_of_restrict
      intro i y hi
      obtain ⟨j,hj⟩ := h.atlas.covers (σ (h.atlas.e i y))
      change S.coeff (h.old i) y = (T.pullback d).coeff (h.old i) y
      rw [T.pullback_coeff d (h.mem hi) (h.target hj)]
      exact congruence_of_pair ((h.compatible.symm.holomorphic d).complexDifferentiable.differentiable
        hi hj) (pull i j y hi hj)
    intro i j y hi hj
    exact pair_of_congruence (d.complexDifferentiable.differentiable hi hj)
      ((eq i y hi).trans (T.pullback_coeff d hi hj))
  · intro pull i j y hi hj
    exact pull (h.old i) (h.old j) y (h.mem hi) (h.target hj)

/-- For a holomorphic local isomorphism the pairing comparison uses
only two spatial derivatives of each perturbation. -/
theorem pullsPerturbation_iff_of_holomorphic (hf : a.Twice f) (hg : a.Twice g)
    (d : a.MapsHolomorphically σ) :
    (Form.metric h.potential).pullsPerturbation g f σ ↔ G.pullsPerturbation g f σ := by
  refine Iff.trans ?_ (h.pullsCoefficients_iff (G.add (Form.hess g hg))
    (G.add (Form.hess f hf)) d)
  unfold pullsPerturbation PullsCoefficients
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun y =>
    forall_congr' fun hi => forall_congr' fun hj => ?_
  have mem : h.atlas.inCharts σ i j y ∈ (h.atlas.e j).source := (h.atlas.e j).map_target hj
  simp only [Form.metric,testForm,h.metric hi,h.metric mem]
  rfl

theorem pullsPerturbation_iff (hf : a.SmoothScalar f) (hg : a.SmoothScalar g)
    (hσ : σ ∈ connectedComponentIn a.biholomorphicMaps (ContinuousMap.id M)) :
    (Form.metric h.potential).pullsPerturbation g f σ ↔ G.pullsPerturbation g f σ :=
  h.pullsPerturbation_iff_of_holomorphic (fun i => (hf i).of_le (by simp))
    (fun i => (hg i).of_le (by simp))
    (mapsHolomorphically_of_biholomorphic (connectedComponentIn_subset _ _ hσ))

end Form.LocallyKahler
end Kahler.ComplexCover
