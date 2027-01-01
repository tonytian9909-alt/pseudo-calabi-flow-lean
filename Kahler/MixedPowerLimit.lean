module

public import Kahler.MixedPencil
import Kahler.VolumeCauchy
import Kahler.WeakIntegralCLM
import Kahler.CoverPartition

/-! # Mixed powers for a uniformly convergent sequence of potentials

Each fixed convex combination belongs to its own fixed Kähler class.
Its mass is independent of the approximant. Sample at finitely many
such combinations to pass every coefficient to the limit, allowing the
test to vary uniformly as well.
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
local notation "Dual" => C(M,ℝ) →L[ℝ] ℝ

private theorem segment_limit (rep : ∀ i, b.Represents (u i) (φ i))
    (lim : Tendsto φ atTop (𝓝 f)) (c : a.Potential) {r : ℝ} (hr : r ∈ Icc 0 1) :
    ∃ L : Dual, ∀ (g : ℕ → C(M,ℝ)) (h : C(M,ℝ)), Tendsto g atTop (𝓝 h) →
      Tendsto (fun i => ∫ x, g i x ∂(c.segment (u i) r).volume ν) atTop (𝓝 (L h)) := by
  have h (i) : (c.segment b r).Represents (c.segment (u i) r) (r • (φ i : M → ℝ)) := by
    intro j y hy
    rw [segment_v _ _ hr, segment_v _ _ hr, Pi.smul_apply, smul_eq_mul, ← rep i j y hy]
    ring
  have hl := ContinuousMap.tendsto_iff_tendstoUniformly.mp (lim.const_smul r)
  exact exists_integral_clm_limit _ (fun i => (c.segment (u i) r).volume_finite ν)
    (fun i => ((h i).mass_real a.cutoffs ν).symm)
    ((c.segment b r).volume_cauchy a.cutoffs ν h hl)

theorem exists_mixedPower_limit (rep : ∀ i, b.Represents (u i) (φ i))
    (lim : Tendsto φ atTop (𝓝 f)) (k : ℕ) (c : a.Potential) :
    ∃ L : Dual, ∀ (g : ℕ → C(M,ℝ)) (h : C(M,ℝ)), Tendsto g atTop (𝓝 h) →
      Tendsto (fun i => c.mixedPower (u i) ν k (g i)) atTop (𝓝 (L h)) := by
  obtain ⟨x,w,pos,coeff,_⟩ := exists_real_samples n zero_lt_one
  choose L hl using fun j => segment_limit ν rep lim c (pencil_parameter (pos j).1.le)
  let d (j : Fin (n+1)) := w k j * (1+x j)^n
  refine ⟨∑ j, d j • L j,fun g h gh => ?_⟩
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  refine (tendsto_finsetSum _ fun j _ => (hl j g h gh).const_mul (d j)).congr fun i => ?_
  rw [mixedPower,coeff _ (c.testedPolynomial_degree (u i) ν (g i))]
  exact Finset.sum_congr rfl fun j _ => by
    rw [testedPolynomial_eval _ _ _ _ _ (pos j).1.le,volumePencil,← mul_assoc]

end Kahler.ComplexCover.Potential
