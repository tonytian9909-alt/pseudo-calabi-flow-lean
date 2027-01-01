module

public import Kahler.FormPullback
public import Kahler.LocalKahler

/-! # Differences of forms on the finite local potential atlas

The background form selects the atlas once. An unrelated form can be
restricted to those same charts, and agreement there recovers agreement
on every original chart by the congruence law.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Form
open Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {H G : a.Form}

namespace LocallyKahler
variable [CompactSpace M] (h : G.LocallyKahler)

/-- Only the chart domains and indices change, so the coefficients are unchanged. -/
def restrictForm (H : a.Form) : h.atlas.Form where
  coeff i := H.coeff (h.old i)
  cont i := (H.cont (h.old i)).mono fun _ hy => h.mem hy
  herm i y hy := H.herm (h.old i) y (h.mem hy)
  change {i j y} hi hj := H.change (i := h.old i) (j := h.old j) (y := y) hi.1 hj.1

theorem restrictLocalGram (hH : a.LocalGram H.coeff) :
    h.atlas.LocalGram (h.restrictForm H).coeff := by
  intro i y hy
  obtain ⟨U,f,op,m,_,s,e⟩ := hH (h.old i) y (h.mem hy)
  exact ⟨U ∩ (h.atlas.e i).source, f, op.inter (h.atlas.e i).open_source, ⟨m,hy⟩,
    inter_subset_right, s.mono inter_subset_left, e.mono inter_subset_left⟩

/-- Agreement is needed only on chart domains, including when descending
to original charts omitted by the finite subcover. -/
theorem coeff_eq_of_restrict {S T : a.Form}
    (eq : ∀ i y, y ∈ (h.atlas.e i).source →
      (h.restrictForm S).coeff i y = (h.restrictForm T).coeff i y) :
    ∀ i y, y ∈ (a.e i).source → S.coeff i y = T.coeff i y := by
  intro i y hy
  obtain ⟨j,hj⟩ := h.atlas.covers (a.e i y)
  have e : S.coeff (h.old j) (a.tr i (h.old j) y) = T.coeff (h.old j) (a.tr i (h.old j) y) :=
    eq j _ ((h.atlas.e j).map_target hj)
  rw [S.change hy (h.target hj), T.change hy (h.target hj), e]

theorem hessian_of_restrict {v : M → ℝ} (hv : a.Twice v)
    (eq : ∀ i y, y ∈ (h.atlas.e i).source →
      h.atlas.hessian v i y = (h.restrictForm H).coeff i y) :
    ∀ i y, y ∈ (a.e i).source → a.hessian v i y = H.coeff i y :=
  h.coeff_eq_of_restrict (S := Form.hess v hv) (T := H) eq

end LocallyKahler
end Kahler.ComplexCover.Form
