module

public import Kahler.Sobolev.MorreyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Choose

/-! # Morrey representatives by completion

Apply the classical bound to differences of approximants, before taking
any limit. The same constant controls all pairs of limiting fields.
Uniform convergence on the compact set identifies the representative
there, including on any part of its boundary carrying positive measure.
-/

@[expose] public section
namespace Kahler.Morrey
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {W B : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {ν : Measure W} [ν.IsAddHaarMeasure] {K U : Set W} {α : ℝ}

/-- Simultaneous representatives for an arbitrary family. There is no
regularity assumption in the parameter and no uniform approximation rate. -/
theorem fields_of_approx [CompactSpace ↥K] {T : Type*}
    (hk : IsCompact K) (ho : IsOpen U) (sub : K ⊆ U)
    (ht : p ≠ ∞) (ha : 0 < α) (lt : α < 1) (gap : α ≤ exponent W p.toReal)
    {v : T → Lp B p (ν.restrict U)} {d : T → Lp (W →L[ℝ] B) p (ν.restrict U)}
    {f : T → ℕ → W → B} {v' : T → ℕ → Lp B p (ν.restrict U)}
    {d' : T → ℕ → Lp (W →L[ℝ] B) p (ν.restrict U)}
    (reg : ∀ i n, ContDiffOn ℝ 1 (f i n) U)
    (val : ∀ i n, ⇑(v' i n) =ᵐ[ν.restrict U] f i n)
    (der : ∀ i n, ⇑(d' i n) =ᵐ[ν.restrict U] fderiv ℝ (f i n))
    (cv : ∀ i, Tendsto (v' i) atTop (𝓝 (v i)))
    (cd : ∀ i, Tendsto (d' i) atTop (𝓝 (d i))) :
    ∃ (L : ℝ) (w : T → Little.Space α ↥K B), 0 ≤ L ∧
      (∀ i j, dist (w i) (w j) ≤ L * max (dist (v i) (v j)) (dist (d i) (d j))) ∧
      ∀ i, (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : K, dist (f i n x) (Little.ev x (w i)) < ε) ∧
        ∀ᵐ x ∂ν.restrict K, ∀ h : x ∈ K, Little.ev ⟨x,h⟩ (w i) = v i x := by
  let g (i : T) (n : ℕ) := Little.Jet.field ha lt hk ho sub (reg i n)
  obtain ⟨L,hL,est⟩ := field_bound_of_lp (B := B) ν hk ho sub ht ha gap
  have diff (i j : T) (n m : ℕ) :
      dist (g i n) (g j m) ≤ L * max (dist (v' i n) (v' j m)) (dist (d' i n) (d' j m)) := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    refine est (f i n - f j m) ((reg i n).sub (reg j m)) (v' i n - v' j m) (d' i n - d' j m)
      ((Lp.coeFn_sub _ _).trans ((val i n).sub (val j m))) ?_ _ (fun x => by rw [map_sub]; rfl)
    refine (Lp.coeFn_sub _ _).trans (((der i n).sub (der j m)).trans ?_)
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact (fderiv_sub (((reg i n).contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero)
      (((reg j m).contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero)).symm
  have cs (i : T) : CauchySeq (g i) := by
    have a := cauchySeq_iff_tendsto_dist_atTop_0.mp (cv i).cauchySeq
    have b := cauchySeq_iff_tendsto_dist_atTop_0.mp (cd i).cauchySeq
    have lim := (a.max b).const_mul L
    rw [max_self, mul_zero] at lim
    exact cauchySeq_iff_tendsto_dist_atTop_0.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun t => diff i i t.1 t.2) lim)
  choose w lim using fun i => cauchySeq_tendsto_of_complete (cs i)
  refine ⟨L,w,hL,fun i j => ?_,fun i => ⟨?_,?_⟩⟩
  · exact le_of_tendsto_of_tendsto' ((lim i).dist (lim j))
      ((((cv i).dist (cv j)).max ((cd i).dist (cd j))).const_mul L) (fun n => diff i j n n)
  · intro ε he
    filter_upwards [Metric.tendsto_nhds.mp (lim i) ε he] with n hn x
    rw [dist_eq_norm] at hn ⊢
    have h := Little.norm_ev_le (g i n - w i) x
    rw [map_sub] at h
    exact h.trans_lt hn
  · obtain ⟨φ,hφ,ae⟩ := (tendstoInMeasure_of_tendsto_Lp (cv i)).exists_seq_tendsto_ae
    have eq : ∀ᵐ x ∂ν.restrict U, ∀ n, v' i n x = f i n x := ae_all_iff.mpr (val i)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub ae,
      ae_restrict_of_ae_restrict_of_subset sub eq] with x hx ex h
    have point : Tendsto (fun n => f i n x) atTop (𝓝 (Little.ev ⟨x,h⟩ (w i))) :=
      ((Little.ev (β := α) (B := B) (⟨x,h⟩ : K)).continuous.tendsto _).comp (lim i)
    exact tendsto_nhds_unique ((point.comp hφ.tendsto_atTop).congr fun n => (ex (φ n)).symm) hx

/-- A C¹ approximation converging strongly in both fields determines a
little Hölder representative on every compact subset of the open set. -/
theorem field_of_approx (hk : IsCompact K) (ho : IsOpen U) (sub : K ⊆ U)
    (ht : p ≠ ∞) (ha : 0 < α) (lt : α < 1) (gap : α ≤ exponent W p.toReal)
    {v : Lp B p (ν.restrict U)} {d : Lp (W →L[ℝ] B) p (ν.restrict U)}
    {f : ℕ → W → B} {v' : ℕ → Lp B p (ν.restrict U)}
    {d' : ℕ → Lp (W →L[ℝ] B) p (ν.restrict U)}
    (reg : ∀ n, ContDiffOn ℝ 1 (f n) U)
    (val : ∀ n, ⇑(v' n) =ᵐ[ν.restrict U] f n)
    (der : ∀ n, ⇑(d' n) =ᵐ[ν.restrict U] fderiv ℝ (f n))
    (cv : Tendsto v' atTop (𝓝 v)) (cd : Tendsto d' atTop (𝓝 d)) :
    ∃ w : Little.Space α ↥K B,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : K, dist (f n x) (Little.ev x w) < ε) ∧
      ∀ᵐ x ∂ν.restrict K, ∀ h : x ∈ K, Little.ev ⟨x,h⟩ w = v x := by
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk
  obtain ⟨_,w,_,_,rep⟩ := fields_of_approx (T := Unit) (v := fun _ => v) (d := fun _ => d)
    (f := fun _ => f) (v' := fun _ => v') (d' := fun _ => d') hk ho sub ht ha lt gap
    (fun _ => reg) (fun _ => val) (fun _ => der) (fun _ => cv) (fun _ => cd)
  exact ⟨w (), rep ()⟩

end Kahler.Morrey
