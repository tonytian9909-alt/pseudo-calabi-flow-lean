module

public import Kahler.Sobolev.MorreyInterior
public import Kahler.HolderSpaces.JetNorm
public import Kahler.SmoothJet
import Mathlib.Tactic.NormNum

/-! # The three applications of the interior Morrey estimate

Use the same compact neighbourhood and the same exponent for the
function, its first derivative and its second derivative.
-/
@[expose] public section
noncomputable section
namespace Kahler.Morrey
open Set Metric MeasureTheory

variable {W B : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [CompleteSpace B] (ν : Measure W) [ν.IsAddHaarMeasure]
  {K D U : Set W} {f : W → B} {x y v : W} {q A r δ α : ℝ}
open Little

/-- Unrooted W³ᵠ bound for a classical field on D. Each of the four
moments is tested once. -/
def ThirdBound (D : Set W) (q A : ℝ) (f : W → B) : Prop :=
  FirstBound ν D q A f ∧ FirstBound ν D q A (fderiv ℝ (fderiv ℝ f))

theorem jet_bound [CompactSpace ↥K] (hk : IsCompact K) (hd : IsCompact D)
    (ho : IsOpen U) (sub : D ⊆ U) (near : K ⊆ interior D)
    (hq : 1 ≤ q) (ha : 0 < α) (lt : α < 1) (gap : α ≤ exponent W q) (hA : 0 ≤ A) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f : W → B, ∀ hf : ContDiffOn ℝ 3 f U, ThirdBound ν D q A f →
      ‖Jet.ofContDiff ha lt hk ho ((near.trans interior_subset).trans sub) hf‖ ≤ L := by
  obtain ⟨L,l,val⟩ := interior_bound (B := B) ν hk hd ho sub near hq ha gap hA
  obtain ⟨M,_,first⟩ := interior_bound (B := W →L[ℝ] B) ν hk hd ho sub near hq ha gap hA
  obtain ⟨N,_,second⟩ := interior_bound (B := W →L[ℝ] W →L[ℝ] B) ν hk hd ho sub near hq ha gap hA
  refine ⟨max L (max M N), l.trans (le_max_left _ _), fun f hf cap => ?_⟩
  have d : ContDiffOn ℝ 2 (fderiv ℝ f) U := hf.fderiv_of_isOpen ho (by norm_num)
  have e : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ f)) U := d.fderiv_of_isOpen ho (by norm_num)
  rw [Jet.norm_def]
  exact max_le_max (val f (hf.of_le (by norm_num)) cap.1 _ (fun _ => rfl))
    (max_le_max (first _ (d.of_le (by norm_num)) ⟨cap.1.2,cap.2.1⟩ _ (fun _ => rfl))
      (second _ e cap.2 _ (fun _ => rfl)))

end Kahler.Morrey
