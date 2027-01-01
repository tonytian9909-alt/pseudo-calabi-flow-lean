module

public import Kahler.HolderSpaces.JetCoordinates
public import Kahler.HolderSpaces.JetLocalBound
public import Kahler.HolderSpaces.JetRemainder
import Kahler.SurjectionPath
import Kahler.CompactProduct

/-! # Control of a strong chart norm by local Hessian differences

Keep only the Hessian increments near the diagonal. The other fields
are compact and the uniform value observation separates elements of
the strong space. The resulting constant depends on the atlas, choice
of norms, exponent and distance threshold, but not on the field.
-/
@[expose] public section
namespace Kahler
open Function

section Finite
variable {E Y κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype κ]
  {H L : κ → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
  [∀ i, NormedAddCommGroup (L i)] [∀ i, NormedSpace ℝ (L i)]

/-- Replace finitely many compact terms in an estimate by a single
injective observation. No common codomain for the fields is required. -/
theorem bound_of_compact_fields (S : E →L[ℝ] Y) (inj : Injective S)
    (high : ∀ i, E →L[ℝ] H i) (low : ∀ i, E →L[ℝ] L i)
    (compact : ∀ i, IsCompactOperator (low i)) {M : ℝ} (hm : 0 ≤ M)
    (bound : ∀ v : E, ∀ A : ℝ, 0 ≤ A → (∀ i, ‖high i v‖ ≤ A) → (∀ i, ‖low i v‖ ≤ A) →
      ‖v‖ ≤ M * A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : E) (B : ℝ), 0 ≤ B → (∀ i, ‖high i v‖ ≤ B) →
      ‖v‖ ≤ C * (B + ‖S v‖) := by
  let T := S.prod (ContinuousLinearMap.pi high)
  let K := ContinuousLinearMap.pi low
  have hk : IsCompactOperator K := compactOperator_pi (f := fun i => ⇑(low i)) compact
  have ht : Injective T := fun _ _ h => inj (congrArg Prod.fst h)
  have est (v : E) : ‖v‖ ≤ M * (‖T v‖ + ‖K v‖) := by
    refine bound _ _ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (fun i => ?_) (fun i => ?_)
    · exact ((norm_le_pi_norm (T v).2 i).trans (norm_snd_le (T v))).trans
        (le_add_of_nonneg_right (norm_nonneg _))
    · exact (norm_le_pi_norm (K v) i).trans (le_add_of_nonneg_left (norm_nonneg _))
  obtain ⟨c,hc,cap⟩ := lower_bound_of_compact_estimate hk ht hm est
  refine ⟨c⁻¹,(inv_pos.mpr hc).le,fun v B hb hh => (le_inv_mul_iff₀ hc).mpr ?_⟩
  exact (cap v).trans (max_le (le_add_of_nonneg_left hb)
    (((pi_norm_le_iff_of_nonneg hb).mpr hh).trans (le_add_of_nonneg_right (norm_nonneg _))))

end Finite

/-- Remove the compact lower fields in the finite jet estimate. -/
theorem Little.Jet.bound_of_local {E Y W κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype κ]
    {β δ : ℝ} (hb : 0 < β) (hd : 0 < δ) {K : κ → Set W} [∀ i, CompactSpace ↥(K i)]
    (S : E →L[ℝ] Y) (inj : Injective S) (P : ∀ i, E →L[ℝ] Little.Jet β (K i) ℝ)
    (compact : ∀ i, IsCompactOperator (Little.Jet.lower.comp (P i)))
    {M : ℝ} (hm : 0 ≤ M) (bound : ∀ v : E, ∀ A : ℝ, 0 ≤ A →
      (∀ i, ‖P i v‖ ≤ A) → ‖v‖ ≤ M * A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : E) (B : ℝ), 0 ≤ B →
      (∀ i, ‖Little.localIncrements δ (Little.Jet.second (P i v))‖ ≤ B) →
      ‖v‖ ≤ C * (B + ‖S v‖) := by
  let high (i : κ) := (Little.localIncrements δ).comp (Little.Jet.second.comp (P i))
  let low (i : κ) := Little.Jet.lower.comp (P i)
  let R := max 1 (2 / δ ^ β)
  have hr : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
  let (i : κ) : NormedSpace ℝ (Little.Jet.LowerFields β (K i) ℝ) :=
    Little.Jet.lowerNorm _ _ _
  apply bound_of_compact_fields
    (H := fun i => Little.Jet.UniformField ↥(Little.closePairs ↥(K i) δ)
      (W →L[ℝ] W →L[ℝ] ℝ)) S inj high low compact (mul_nonneg hm hr)
  intro v A ha hi lo
  rw [mul_assoc]
  exact bound v (R*A) (mul_nonneg hr ha) fun i =>
    Little.Jet.norm_le_of_localHessian hb hd (P i v) (lo i) (hi i)

namespace ComplexCover.Coordinates
open Little
variable {I κ X E F : Type*} [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : ComplexCover I κ X} {ι : E →L[ℝ] F} {r : Realization X F}

theorem bound_of_hessian (c : a.Coordinates ι r) (lip : ∀ i, ChartBiLip (a.e i))
    (S : F →L[ℝ] C(X,ℝ)) (ev : ∀ f x, S f x = r.ev x f) {δ : ℝ} (hp : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : E) (B : ℝ), 0 ≤ B →
      (∀ i, ∀ x y : c.pieces.piece i, dist x y < δ →
        ‖fderiv ℝ (fderiv ℝ (fun z => r.ev (a.e i z) (ι v))) x.val -
          fderiv ℝ (fderiv ℝ (fun z => r.ev (a.e i z) (ι v))) y.val‖ ≤ dist x y ^ r.β * B) →
      ‖v‖ ≤ C * (B + ‖S (ι v)‖) := by
  let P (i : κ) := (c.pieces.pieceJet r.β i).comp c.equiv.toContinuousLinearMap
  have val (i : κ) (v : E) (y : c.pieces.piece i) :
      r.ev (a.e i y) (ι v) = Jet.ev y (P i v) :=
    (c.ev v _).symm.trans (c.pieces.ev_pieceJet _ i y)
  have compact (i : κ) : IsCompactOperator (Jet.lower.comp (P i)) :=
    Jet.compact_lower r.pos r.lt (c.pieces.piece_dense i) (a.e i).open_source
      (c.pieces.piece_subset i) (P i) (fun v => c.regular v i) (val i)
  have inj : Injective (S.comp ι) := by
    intro u v h
    exact c.injective (r.sep _ _ fun x => (ev _ x).symm.trans
      ((DFunLike.congr_fun (show S (ι u) = S (ι v) from h) x).trans (ev _ x)))
  obtain ⟨D,hd,localBound⟩ := c.pieces.norm_le_of_pieceJet lip r.pos
  let U := c.equiv.symm.toContinuousLinearMap
  have hm : 0 ≤ ‖U‖ * D := mul_nonneg (norm_nonneg _) (zero_le_one.trans hd)
  have estimate (v : E) (A : ℝ) (ha : 0 ≤ A) (lo : ∀ i, ‖P i v‖ ≤ A) : ‖v‖ ≤ ‖U‖ * D * A := by
    have le := localBound A ha (c.equiv v) lo
    rw [mul_assoc]
    calc
      ‖v‖ = ‖U (c.equiv v)‖ := congrArg norm (c.equiv.symm_apply_apply v).symm
      _ ≤ _ := (U.le_opNorm _).trans (mul_le_mul_of_nonneg_left le (norm_nonneg _))
  obtain ⟨C,hc,cap⟩ := Jet.bound_of_local (K := c.pieces.piece)
    r.pos (half_pos hp) (S.comp ι) inj P compact hm estimate
  refine ⟨C,hc,fun v B hb h => cap v B hb fun i => ?_⟩
  have eq := (P i v).hessian_eq (c.pieces.piece_dense i) (a.e i).open_source
    (c.pieces.piece_subset i) (c.regular v i) (val i v)
  apply norm_localIncrements_le _ hb
  intro x y hxy
  rw [← eq x, ← eq y]
  exact h i x y (hxy.trans_lt (half_lt_self hp))

end ComplexCover.Coordinates
end Kahler
