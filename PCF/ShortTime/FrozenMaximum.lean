module

public import PCF.Equation.Poisson.CanonicalLaplacian
public import Kahler.Parabolic.ParabolicResponse
import Kahler.Parabolic.ParabolicExtrema
import Kahler.UpperClassical
import Kahler.Pluripotential.ContactDeterminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Uniform scalar estimate for a frozen Laplacian

At a spatial minimum the test uses the positive matrix of the strong
potential itself. The time argument uses only left slopes, including
when the extremum occurs at the final time.
-/
@[expose] public section
namespace PCF.Flow.CoverChart
open Kahler Filter Set
open scoped Topology Matrix.Norms.Operator ComplexOrder

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  {u : E}

theorem lap_nonneg_of_isLocalMin (hu : u ∈ c.domain) {w : E} {x : X}
    (hm : IsLocalMin (fun y => c.ev y (ι w)) x) : 0 ≤ c.ev x (c.lap u w) := by
  let z : Site a := ⟨a.index x,a.point x,a.point_mem x⟩
  have localMin : IsLocalMin ((fun y => c.ev y (ι w)) ∘ a.e (a.index x)) (a.point x) :=
    IsLocalMin.comp_continuous (by rw [a.point_eq]; exact hm)
      ((a.e _).continuousAt (a.point_mem x))
  have sign := ComplexCoordinates.gram_posSemidef_of_isLocalMin
    ((c.coordinates.regular w _).contDiffAt ((a.e _).open_source.mem_nhds (a.point_mem x))) localMin
  have e := c.lap_chart hu z w
  rw [show a.e z.1 z.2 = x from a.point_eq x] at e
  rw [e]
  exact Contact.trace_nonneg ((c.domain_iff u).mp hu z) sign

variable {T : ℝ} {v : ℝ → E} {f : ℝ → F} {B : ℝ}

theorem frozen_sup (hu : u ∈ c.domain)
    (s : Parabolic.Solves ι (c.lap u) T 0 f v)
    (cap : ∀ t ∈ Icc 0 T, ‖c.scalar (f t)‖ ≤ B) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖c.scalar (ι (v t))‖ ≤ B * t := by
  have hb := (norm_nonneg _).trans (cap t ht)
  apply (ContinuousMap.norm_le _ (mul_nonneg hb ht.1)).mpr
  intro x
  let V (r : ℝ) (y : X) := c.ev y (ι (v r))
  have sol := s.restrict ht.2
  have cv : ContinuousOn (Function.uncurry V) (Icc 0 t ×ˢ univ) :=
    (c.lower.continuous_ev.comp continuous_snd).continuousOn.clm_apply
      ((ι.continuous.comp_continuousOn sol.cont).comp continuousOn_fst mapsTo_fst_prod)
  have lower (σ : ℝ) (hσ : |σ| = 1) : 0 ≤ σ * V t x + B * t := by
    have lim : Tendsto (fun A => σ * V t x + A * t) (𝓝[>] B) (𝓝 (σ * V t x + B * t)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousWithinAt
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with A hA
    change B < A at hA
    let G := fun p : ℝ × X => σ * V p.1 p.2 + A * p.1
    have cg : ContinuousOn G (Icc 0 t ×ˢ univ) :=
      (continuousOn_const.mul cv).add (continuous_const.mul continuous_fst).continuousOn
    obtain ⟨⟨r,y⟩,⟨hr,_⟩,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
      ⟨(t,x),right_mem_Icc.mpr ht.1,mem_univ _⟩ cg
    change r ∈ Icc (0 : ℝ) t at hr
    have m (q) (hq : q ∈ Icc (0 : ℝ) t) (z) :
        σ * V r y + A * r ≤ σ * V q z + A * q := hm (a := (q,z)) ⟨hq,mem_univ _⟩
    rcases hr.1.eq_or_lt with eq | pos
    · have start := m t (right_mem_Icc.mpr ht.1) x
      rw [← eq] at start
      simpa only [V, s.initial, map_zero, mul_zero, add_zero] using start
    have d := (c.ev y).hasFDerivAt.comp_hasDerivWithinAt r (sol.deriv r hr)
    have dt := ComplexCover.time_nonpos_of_min (show r ∈ Ioc (0 : ℝ) t from ⟨pos,hr.2⟩)
      ((d.const_mul σ).add ((hasDerivAt_id' r).const_mul A).hasDerivWithinAt)
      (fun q hq => m q hq y)
    have dx := c.lap_nonneg_of_isLocalMin hu (w := σ • v r) (x := y)
      (Eventually.of_forall fun z => by
        simp only [map_smul, smul_eq_mul]
        exact le_of_add_le_add_right (m r hr z))
    have bound : |σ * c.ev y (f r)| ≤ B := by
      rw [abs_mul, hσ, one_mul]
      exact ((c.scalar (f r)).norm_coe_le_norm y).trans
        (cap r (Icc_subset_Icc_right ht.2 hr))
    rw [map_add, mul_add, mul_one] at dt
    rw [map_smul, map_smul, smul_eq_mul] at dx
    linarith only [hA,dt,dx,(abs_le.mp bound).1]
  change |V t x| ≤ B * t
  exact abs_le.mpr ⟨by linarith only [lower 1 abs_one], by linarith only [lower (-1) (by norm_num)]⟩

end PCF.Flow.CoverChart
