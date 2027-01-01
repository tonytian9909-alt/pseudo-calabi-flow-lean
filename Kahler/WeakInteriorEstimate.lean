module

public import Kahler.InteriorPath
public import Kahler.WeakJetApproximation
import Kahler.InteriorContinuity
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Passing a non-divergence form interior estimate to weak jets

The coefficient acts on the Hessian after approximation, so no
derivative of the coefficient is used. The constant is unchanged,
including when this argument is applied to a difference of solutions.
-/
@[expose] public section
namespace Kahler.Schauder
open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U V Ω : Set E}
  {A : E → Hess E →L[ℝ] ℝ} {C : ℝ}
local notation "Jet" => (E →L[ℝ] ℝ) × Hess E

omit [ν.IsAddHaarMeasure] in
theorem InteriorMomentAt.limit (h : InteriorMomentAt ν p.toReal U V A C)
    (ht : p ≠ ∞) (op : IsOpen V) (ck : IsCompact (closure V)) (inc : U ⊆ V)
    (ca : ContinuousOn A (closure V))
    {w : ℕ → E → ℝ} {f : E → ℝ} {D : E → Jet}
    (reg : ∀ n, ContDiff ℝ 2 (w n))
    (v : LpApprox (ν.restrict V) p w f)
    (d : LpApprox (ν.restrict V) p (fun n => derivativePair (w n)) D) :
    (∫ x in U, ‖D x‖ ^ p.toReal ∂ν) ≤ C *
      ((∫ x in V, |f x| ^ p.toReal ∂ν) + ∫ x in V, |A x (D x).2| ^ p.toReal ∂ν) := by
  obtain ⟨M,bound⟩ := ck.exists_bound_of_continuousOn ca
  have lim := (d.mono (Measure.restrict_mono inc le_rfl)).moment ht
  have rhs := (d.map (ContinuousLinearMap.snd ℝ (E →L[ℝ] ℝ) (Hess E))).apply_field
    ((ca.mono subset_closure).aestronglyMeasurable op.measurableSet)
    ((ae_restrict_mem op.measurableSet).mono fun x hx => bound x (subset_closure hx))
  have r := ((v.moment ht).add (rhs.moment ht)).const_mul C
  simp only [Real.norm_eq_abs] at r
  exact le_of_tendsto_of_tendsto' lim r (fun n => h _ (fun _ _ => (reg n).contDiffAt))

/-- The Hessian on the right is the difference of the given weak
Hessians. Neither function needs a classical derivative. -/
theorem InteriorMomentAt.weak_sub (h : InteriorMomentAt ν p.toReal U V A C)
    (ht : p ≠ ∞) (oΩ : IsOpen Ω) (op : IsOpen V) (ck : IsCompact (closure V))
    (sub : closure V ⊆ Ω) (inc : U ⊆ V) (ca : ContinuousOn A (closure V))
    {f g : E → ℝ} {D D' : E → Jet}
    (mf : MemLp f p (ν.restrict Ω)) (mg : MemLp g p (ν.restrict Ω))
    (md : MemLp D p (ν.restrict Ω)) (md' : MemLp D' p (ν.restrict Ω))
    (df : HasWeakDifferentialOn ν Ω f (fun x => (D x).1))
    (dg : HasWeakDifferentialOn ν Ω g (fun x => (D' x).1))
    (hf : HasWeakSecondOn ν Ω (fun x => (D x).1) (fun x => (D x).2))
    (hg : HasWeakSecondOn ν Ω (fun x => (D' x).1) (fun x => (D' x).2)) :
    (∫ x in U, ‖(D - D') x‖ ^ p.toReal ∂ν) ≤ C *
      ((∫ x in V, |(f - g) x| ^ p.toReal ∂ν) +
        ∫ x in V, |A x ((D - D') x).2| ^ p.toReal ∂ν) := by
  obtain ⟨w,sw,vw,gw,bw⟩ :=
    smooth_approximation_of_weak ht oΩ op ck sub mf md.fst md.snd df hf
  obtain ⟨z,sz,vz,gz,bz⟩ :=
    smooth_approximation_of_weak ht oΩ op ck sub mg md'.fst md'.snd dg hg
  have r (n) : ContDiff ℝ 2 (w n) := (sw n).of_le (by simp)
  have s (n) : ContDiff ℝ 2 (z n) := (sz n).of_le (by simp)
  refine h.limit ht op ck inc ca (fun n => (r n).sub (s n)) (vw.sub vz) ?_
  apply ((gw.pair bw).sub (gz.pair bz)).congr _ EventuallyEq.rfl
  exact fun n => ae_of_all _ fun _ =>
    (derivativePair_sub (r n).contDiffAt (s n).contDiffAt).symm

end Kahler.Schauder
