module

public import Kahler.LocalPowerRecursion
public import Kahler.PowerRecursionLimit
import Kahler.MixedPrimitive
import Kahler.LocalPrimitiveTest
import Kahler.PolynomialLimit
import Kahler.CoverPartition
import Mathlib.Tactic.Ring

/-! # Localizing the weak product identity

Replace the relative global potential by the full primitive on one
chart. The cutoff term cancels all n-k background factors, and
changing an extension away from the test support contributes zero.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Filter Set
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential}
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {u : ℕ → a.Potential} {φ : ℕ → C(M,ℝ)} {f : C(M,ℝ)}

local notation "n" => Fintype.card ι

variable {T : ℕ → a.Potential → C(M,ℝ) →L[ℝ] ℝ} {d : ℝ}
  (lim : ∀ k (c : a.Potential) (g : C(M,ℝ)),
    Tendsto (fun i => d * c.mixedPower (u i) ν k g) atTop (𝓝 (T k c g)))
  {k : ℕ} {c v w : a.Potential} {g h : C(M,ℝ)}

include lim

private theorem variation_off (hk : k ≤ n) (dir : c.Represents v g)
    (zero : ∀ x ∈ tsupport g, h x = 0) :
    HasDerivWithinAt (fun s => T k (c.segment v s) h) 0 (Ici 0) 0 := by
  refine (hasDerivWithinAt_const _ _ (T k c h)).congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
  filter_upwards [Icc_mem_nhdsGE zero_lt_one] with s hs
  apply tendsto_nhds_unique (lim k _ h)
  simpa only [fun i => dir.mixedPower_off (u i) ν zero hk hs] using lim k c h

private theorem variation_primitive (hk : k ≤ n) (dir : c.Represents v g)
    {r : ℝ} (hr : 0 < r) (test : c.Represents w (r • h : C(M,ℝ)))
    (scale : ∀ i y, y ∈ (a.e i).source → g (a.e i y) ≠ 0 →
      w.metric i y = (1+r) • c.metric i y) :
    HasDerivWithinAt (fun s => T k (c.segment v s) h)
      (((n:ℝ)-k) * T k c g) (Ici 0) 0 := by
  have d₀ := hasDerivWithinAt_of_polynomial_limit («n» := n)
    (f := fun j s => d * (c.segment v s).mixedPower (u j) ν k (r • h))
    (fun j => by
      obtain ⟨p,hp,e⟩ := c.mixedPower_segment (u j) v ν (r • h) k
      exact ⟨Polynomial.C d * p, (Polynomial.natDegree_C_mul_le _ _).trans hp,
        fun s hs => by rw [Polynomial.eval_mul,Polynomial.eval_C,e s hs]⟩)
    (fun j => (dir.mixedPower_primitive (u j) ν a.cutoffs (h := r • h) test hr scale hk).const_mul d)
    (fun s _ => lim k (c.segment v s) (r • h))
    (D := r * (((n:ℝ)-k) * T k c g))
    (by
      refine (((lim k c g).const_mul ((n:ℝ)-k)).const_mul r).congr fun j => ?_
      ring)
  simp only [map_smul,smul_eq_mul] at d₀
  convert d₀.const_mul r⁻¹ using 1
  · exact funext fun _ => (inv_mul_cancel_left₀ hr.ne' _).symm
  · exact (inv_mul_cancel_left₀ hr.ne' _).symm

theorem PowerRecursion.localize (rec : b.PowerRecursion f T) : b.LocalPowerRecursion f T := by
  refine ⟨rec.base,?_⟩
  intro k hk c v ψ g p dir i hs H agree
  obtain ⟨h,chart,r,w,hr,test,scale⟩ := c.exists_primitive_test i g hs
  have off (x : M) (hx : x ∈ tsupport g) : (H - (f - ψ + h)) x = 0 := by
    have e := p i _ ((a.e i).map_target (hs hx))
    rw [(a.e i).right_inv (hs hx)] at e
    simp only [_root_.sub_apply,_root_.add_apply,agree x hx,chart x hx,← e]
    ring
  have df := rec.step hk p dir
  have dh := variation_primitive ν lim hk.le dir hr (h := h) test scale
  have dz := variation_off ν lim hk.le dir off
  have full := dz.add (df.add dh)
  simp only [zero_add, sub_add_cancel] at full
  convert full using 1
  funext s
  simp only [Pi.add_apply,map_sub,map_add,sub_add_cancel]

end Kahler.ComplexCover.Potential
