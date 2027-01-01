module

public import Kahler.ChartLinked
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # First-order chart distance along a curve

The secant velocity and every point on the straight chord stay in a
single product neighborhood of the initial position and velocity. Thus
one admissible edge suffices, even if the original curve has no derivative
at any other time.
-/

@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set Filter Metric
open scoped Topology

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} (k : a.Potential) {i : κ}

local notation "E" => ι → ℂ

/-- A first-order upper bound for displacements with varying velocities.
The parameter may have either sign, and need not be nonzero. -/
theorem chartDistance_velocity {α : Type*} {p : Filter α} {t : α → ℝ} {w : α → (E)}
    {x v : E} (hx : x ∈ (a.e i).source) (ht : Tendsto t p (𝓝 0)) (hw : Tendsto w p (𝓝 v))
    {L : ℝ} (hl : k.speed i x v < L) :
    ∀ᶠ j in p, k.chartDistance (a.e i x) (a.e i (x + t j • w j)) ≤ |t j| * L := by
  have near : ∀ᶠ q : (E) × (E) in 𝓝 (x,v), k.speed i q.1 q.2 < L :=
    (k.continuousAt_speed hx v).eventually_lt continuousAt_const hl
  obtain ⟨U,hU,V,hV,le⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem ((a.e i).open_source.mem_nhds hx) hU)
  have lim : Tendsto (fun j => x + t j • w j) p (𝓝 x) := by
    simpa only [zero_smul, add_zero] using (ht.smul hw).const_add x
  filter_upwards [lim (ball_mem_nhds x hr), hw hV] with j hj hv
  refine (Chain.edge (mul_nonneg (abs_nonneg (t j))
    ((k.speed_nonneg _ _ _).trans hl.le)) (w := k.step) ?_).distance_le
  refine ⟨i,x,t j • w j,rfl,rfl,fun s hs => ?_⟩
  have inside := (convex_ball x r).add_smul_sub_mem (mem_ball_self hr) hj hs
  rw [add_sub_cancel_left] at inside
  obtain ⟨src,mem⟩ := sub inside
  have h : k.speed i (x + s • t j • w j) (w j) < L := le (mk_mem_prod mem hv)
  refine ⟨src, ?_⟩
  rw [← k.speed_sq src, speed_smul]
  exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (k.speed_nonneg _ _ _))
    (mul_le_mul_of_nonneg_left h.le (abs_nonneg _)) 2

/-- The upper right metric speed is at most the norm of the chart velocity. -/
theorem chartDistance_curve {z : ℝ → (E)} {s : ℝ} {v : E}
    (hz : z s ∈ (a.e i).source) (hd : HasDerivWithinAt z v (Ioi s) s)
    {L : ℝ} (hl : k.speed i (z s) v < L) :
    ∀ᶠ t in 𝓝[>] s, k.chartDistance (a.e i (z s)) (a.e i (z t)) ≤ (t-s) * L := by
  have time : Tendsto (fun t => t-s) (𝓝[>] s) (𝓝 0) := by
    simpa only [id_eq, sub_self] using
      (continuousWithinAt_id (s := Ioi s) (x := s)).tendsto.sub_const s
  have vel := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd
  filter_upwards [k.chartDistance_velocity hz time vel hl, self_mem_nhdsWithin] with t h ht
  simpa only [sub_smul_slope, vsub_eq_sub, add_sub_cancel, abs_of_pos (sub_pos.mpr ht)] using h

end Kahler.ComplexCover.Potential
