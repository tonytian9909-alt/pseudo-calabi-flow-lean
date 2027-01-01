module

public import Kahler.InteriorSchauder
public import Kahler.HessianAbsorption
public import Kahler.ChartHessianField
import Kahler.HolderSpaces.JetAbsorption
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A priori estimates for a fixed Laplacian in two-jet coordinates

The scalar bound is independent of Schauder theory. Fix the Laplacian,
choose the global absorption parameter, then choose the constants of
the interior estimates and the Ehrling parameters chart by chart.
-/
@[expose] public section
namespace Kahler.ComplexCover.Coordinates
open Set Parabolic Little ComplexHessian
open scoped Matrix.Norms.Operator ComplexOrder

variable {I κ X E F : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [MetricSpace X] [CompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : ComplexCover I κ X} {ι : E →L[ℝ] F} {r : Realization X F} (c : Coordinates a ι r)
local notation "W" => (I → ℂ)
local notation "J" => Icc (0 : ℝ) 1

include c
omit [DecidableEq I] in
theorem continuous_hessian {v : ℝ → E} {s : Set ℝ} (hv : ContinuousOn v s) {i : κ}
    {D : Set W} (src : D ⊆ (a.e i).source) :
    ContinuousOn (fun z : ℝ × W =>
      fderiv ℝ (fderiv ℝ (fun x => r.ev (a.e i x) (ι (v z.1)))) z.2) (s ×ˢ D) := by
  intro z hz
  have h := (c.chartJet (v z.1) (src hz.2)).second.value
  exact h.comp_continuousWithinAt (f := fun z : ℝ × W => (v z.1,z.2))
    ((hv.comp continuousOn_fst mapsTo_fst_prod).prodMk continuousOn_snd z hz)

/-- The coefficients can be as rough as the Hessian of a strong potential.
The constant is allowed to depend on that potential. -/
theorem apriori_of_schauder [CompleteSpace E] (lip : ∀ i, ChartBiLip (a.e i))
    (S : F →L[ℝ] C(X,ℝ)) (evS : ∀ f x, S f x = r.ev x f)
    (D : E →L[ℝ] F) (b : a.Potential) (u : E)
    (pos : ∀ i z, z ∈ (a.e i).source →
      (b.metric i z + a.hessian (fun x => r.ev x (ι u)) i z).PosDef)
    (lap : ∀ i z, z ∈ (a.e i).source → ∀ w, r.ev (a.e i z) (D w) =
      MatrixCalculus.relativeReal (b.metric i z + a.hessian (fun x => r.ev x (ι u)) i z)
        (a.hessian (fun x => r.ev x (ι w)) i z))
    (sup : ∀ v f, Solves ι D 1 0 f v → ∀ B : ℝ, (∀ t ∈ J, ‖f t‖ ≤ B) →
      ∀ t ∈ J, ‖S (ι (v t))‖ ≤ ‖S‖ * B)
    (sch : Schauder.WholeSpace W r.β) : Apriori ι D := by
  apply c.apriori_of_hessian lip S evS D sup
  intro i ε he
  obtain ⟨U,compact,src,dense,χ,sm,sub,one⟩ :=
    Schauder.cutoff (c.pieces.piece_compact i) (a.e i).open_source (c.pieces.piece_subset i)
  let : CompactSpace ↥U := isCompact_iff_compactSpace.mp compact
  obtain ⟨G,_,eq⟩ := c.metricField src b
  have p (x : U) : (Little.ev x (G u)).PosDef := by
    rw [eq]
    exact pos i x (src x.property)
  obtain ⟨C,hc,est⟩ := sch.complex_interior r.pos r.lt (G u) p sm sub one
  obtain ⟨R,re⟩ := r.restrict_mul (lip i) src sm
  obtain ⟨P,Q,val,grad,ehr⟩ := c.ehrling S evS src dense
  let η := ε / (C + 1)
  have hp : 0 < η := by unfold η; positivity
  have small : C * η ≤ ε := by
    rw [show η = ε / (C + 1) from rfl, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨L,hl,lower⟩ := ehr η hp
  refine ⟨C * (‖R‖ + L * ‖S‖),by positivity,fun v f sol B M hb hm => ?_⟩
  let w (t : ℝ) (z : W) := r.ev (a.e i z) (ι (v t))
  have sp (t : ℝ) (x : U) : ContDiffAt ℝ 2 (w t) x.val :=
    (c.regular (v t) i).contDiffAt ((a.e i).open_source.mem_nhds (src x.property))
  have dt (t) (ht : t ∈ J) (x : U) : HasDerivWithinAt (fun s => χ x * w s x)
      (χ x * principalSymbol (Little.ev x (G u)) (fderiv ℝ (fderiv ℝ (w t)) x.val) +
        Little.ev x (R (f t))) J t := by
    have d := (r.ev (a.e i x)).hasFDerivAt.comp_hasDerivWithinAt t (sol.deriv t ht)
    rw [map_add, lap i x (src x.property)] at d
    rw [re, eq, principalSymbol_apply, ← gram_eq_fromRealSecond (sp t x), ← mul_add]
    exact d.const_mul _
  have init : w 0 = 0 := by funext x; simp only [w,sol.initial,map_zero,Pi.zero_apply]
  have vlo (t : ℝ) (x : U) : Little.ev x (P (v t)) = w t x := by rw [val,evS]
  have dlo (t : ℝ) (x : U) : Little.ev x (Q (v t)) = fderiv ℝ (w t) x.val := by
    simp only [grad,evS,w]
  let N := ‖R‖ * B + (η * M + L * (‖S‖ * B))
  have bd (t) (ht : t ∈ J) : ‖R (f t)‖ + ‖(P (v t), Q (v t))‖ ≤ N := by
    apply add_le_add ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb t ht) (norm_nonneg _)))
    exact (lower _).trans (add_le_add (mul_le_mul_of_nonneg_left (hm t ht) hp.le)
      (mul_le_mul_of_nonneg_left (sup v f sol B hb t ht) hl))
  intro t ht x y
  have bm := (norm_nonneg _).trans (hm t ht)
  have hn := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (bd t ht)
  have cap := est w (fun s => R (f s)) (fun s => (P (v s),Q (v s)))
    (R.continuous.comp_continuousOn sol.data)
    ((P.continuous.comp_continuousOn sol.cont).prodMk (Q.continuous.comp_continuousOn sol.cont))
    init (fun s _ => vlo s) (fun s _ => dlo s) (fun s _ => sp s)
    (c.continuous_hessian sol.cont src) dt N hn bd t ht x y
  apply cap.trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg dist_nonneg _)
  calc
    C * N = C * η * M + C * (‖R‖ + L * ‖S‖) * B := by unfold N; ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right small bm) _

end Kahler.ComplexCover.Coordinates
