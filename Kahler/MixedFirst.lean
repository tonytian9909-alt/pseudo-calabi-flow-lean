module

public import Kahler.Pluripotential.ContinuousWedgeProduct
public import Kahler.WedgeProbability
import Kahler.PerturbedVolume
import Kahler.MixedPrimitive
import Kahler.LocalPrimitiveTest
import Kahler.LocalVariationDensity
import Kahler.ChartMollify
import Kahler.TraceOrder
import Kahler.CoverLengthTrace
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # First mixed coefficient of a continuous potential

The weak local recursion includes the binomial coefficient. Its first
coefficient is n times the mixed product with a single rough slot.
We compute it on scalar tests by varying only the smooth background.
No regularization of the rough potential is needed.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b c v : a.Potential} {ψ φ ξ : C(X,ℝ)}
  {T : ℕ → a.Potential → C(X,ℝ) →L[ℝ] ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "n" => Fintype.card ι

include w

private theorem LocalPowerRecursion.first_local (R : b.LocalPowerRecursion ψ T)
    (hn : 0 < n) (p : b.Represents c φ) (dir : c.Represents v ξ)
    (i : κ) (hs : tsupport ξ ⊆ (a.e i).target) :
    T 1 c ξ = c.topMass * ((n:ℝ) * (∫ x, ξ x ∂c.probability ν) +
      ∫ x, (ψ x - φ x) * c.laplacian ξ x ∂c.probability ν) := by
  obtain ⟨h,agree,r,z,hr,test,scale⟩ := c.exists_primitive_test i ξ hs
  have ext (x : X) (hx : x ∈ tsupport ξ) :
      (h + (ψ - φ)) x = b.v i ((a.e i).symm x) + ψ x := by
    have e := p i _ ((a.e i).map_target (hs hx))
    rw [(a.e i).right_inv (hs hx)] at e
    rw [_root_.add_apply,_root_.sub_apply,agree x hx,← e]
    ring
  obtain ⟨d,_,_,units⟩ := a.exists_wedgeScale ν
  have mass := topMass_of_wedgeScale units c
  have base (s : ℝ) (f : C(X,ℝ)) :
      T 0 (c.segment v s) f = c.topMass * segmentMean ν c v f s := by
    rw [R.base,units.metric,integral_smul_measure,smul_eq_mul,dir.segment_volume w ν,
      mass,mul_assoc]
  have dh := (dir.mixedPower_primitive c ν w (h := r • h) test hr scale
    (Nat.zero_le n)).const_mul d.toReal
  have raw (s : ℝ) :
      d.toReal * (c.segment v s).mixedPower c ν 0 (r • h) = r * T 0 (c.segment v s) h := by
    rw [mixedPower_zero,← smul_eq_mul,← integral_smul_measure,← units.metric,
      ← R.base,map_smul,smul_eq_mul]
  have val : d.toReal * c.mixedPower c ν 0 ξ =
      c.topMass * ∫ x, ξ x ∂c.probability ν := by
    rw [mixedPower_zero,← smul_eq_mul,← integral_smul_measure,← units.metric,wedge_probability ν,
      integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal c.topMass_pos.le]
  simp only [raw,Nat.cast_zero,sub_zero] at dh
  have df := (dir.segmentMean_right_deriv w ν (ψ - φ).continuous).const_mul c.topMass
  have full := R.step hn p dir i hs _ ext
  simp only [Nat.cast_zero,zero_add,one_mul,map_add] at full
  have diff := (full.sub df).const_mul r
  simp only [← base,Pi.sub_apply,add_sub_cancel_right] at diff
  have same := (uniqueDiffWithinAt_Ici 0).eq_deriv _ diff dh
  rw [pairing,neg_neg] at same
  apply mul_left_cancel₀ hr.ne'
  simp only [_root_.sub_apply] at same
  linear_combination same + (n:ℝ) * r * val

/-- First variation in the same class, written in raw exterior units.
The partition localizes only the test, leaving the current fixed. -/
theorem LocalPowerRecursion.first (R : b.LocalPowerRecursion ψ T)
    (hn : 0 < n) (p : b.Represents c φ) (reg : (ξ : X → ℝ) ∈ a.Test4) :
    T 1 c ξ = b.topMass * ((∫ x, ξ x * Wedge.trace (b.frame c x).w ∂c.probability ν) +
      ∫ x, ψ x * c.laplacian ξ x ∂c.probability ν) := by
  have int {f : X → ℝ} (hc : Continuous f) : Integrable f (c.probability ν) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht : a.Twice ξ := fun i => (reg i).of_le (by norm_num)
  have id : T 1 c ξ = c.topMass * ((n:ℝ) * (∫ x, ξ x ∂c.probability ν) +
      ∫ x, (ψ x - φ x) * c.laplacian ξ x ∂c.probability ν) := by
    obtain ⟨s,f,sum,loc⟩ := localize_test4 (a := a) (g := ξ) reg
    have ht' (j : s) : a.Twice (f j) := fun i => ((loc j).1 i).of_le (by norm_num)
    rw [← sum,map_sum,FunLike.coe_sum]
    simp_rw [c.laplacian_sum _ ht',Finset.sum_apply,Finset.mul_sum]
    erw [integral_finsetSum _ (fun j _ => int (f j).continuous),
      integral_finsetSum _ (fun j _ => int ((ψ.continuous.sub φ.continuous).mul
        (c.continuous_laplacian (ht' j)))),Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨smooth,supp⟩ := loc j
    have small := (c.eventually_admissible ⟨f j,smooth⟩).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨t,hpos,z,hz⟩ := (eventually_mem_nhdsWithin.and small).exists
    have h := R.first_local w ν hn p (ξ := t • f j) hz _
      ((tsupport_smul_subset_right (fun _ => t) (f j)).trans supp)
    have lin (x : X) : c.laplacian (t • f j : C(X,ℝ)) x = t * c.laplacian (f j) x := by
      simpa only [zero_mul,add_zero] using! c.laplacian_linear (ht' j) (ht' j) t 0 x
    simp only [map_smul,lin,_root_.smul_apply,smul_eq_mul,
      mul_left_comm (_ - _) t,integral_const_mul] at h
    apply mul_left_cancel₀ (ne_of_gt hpos)
    rw [h]
    simp only [Pi.mul_apply,Pi.sub_apply]
    ring
  have green := c.pairing_comm w ν p.twice ht
  rw [pairing,pairing,neg_inj] at green
  have tr (x : X) : Wedge.trace (b.frame c x).w = (n:ℝ) - c.laplacian φ x := by
    rw [p.laplacian,b.frame_T_re,sub_sub_cancel]
  rw [id,p.topMass_eq]
  simp_rw [tr,mul_sub,sub_mul]
  erw [integral_sub (int (ψ.continuous.mul (c.continuous_laplacian ht)))
      (int (φ.continuous.mul (c.continuous_laplacian ht))),
    integral_sub (int (ξ.continuous.mul (continuous_const (y := (n : ℝ)))))
      (int (ξ.continuous.mul (c.continuous_laplacian p.twice))),
    integral_mul_const,green]
  simp only [Pi.mul_apply]
  ring

end Kahler.ComplexCover.Potential
