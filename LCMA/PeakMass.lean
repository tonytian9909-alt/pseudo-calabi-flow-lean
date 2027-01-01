module

public import LCMA.Spatial
public import Kahler.RelativePeak
public import Kahler.ShiftedL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A local superlevel estimate on the implicit metrics

Tian–Zheng Claim 5.20, the argument after (5.38). The inner radius
is fixed before the amplitude. The cap radius, the scale ratio and
the fraction may then depend on that amplitude, uniformly in the
metric and pole. Neither a heat kernel nor eigenfunctions are used.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler ComplexCover MeasureTheory Set

/-- Reference volume of the unit ball for a distance at scale r. -/
def unitMass {X : Type*} [MeasurableSpace X] (μ : Measure X) (D : ℝ → X → X → ℝ)
    (r : ℝ) (x : X) : ℝ := μ.real {y | D r x y < 1}

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [MeasurableSpace X] {a : ComplexCover ι κ X} {b : a.Potential}
  {d : Family H X} {p : H → b.SameClass} {μ : Measure X}
  {B : ℝ} {δ : H → ℝ → X → X → ℝ}

namespace SpatialControl
variable (c : SpatialControl d p μ B δ)
include c

theorem unitMass_pos [BorelSpace X] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {h : H} (hf : ∀ x, |d.F h x| ≤ B) {r : ℝ} (hr : 0 < r) (hi : r ≤ 1) (x : X) :
    0 < unitMass μ (δ h) r x := by
  have op : IsOpen {y | δ h r x y < 1} := isOpen_lt (c.continuous h hf r hr hi x) continuous_const
  have mem : δ h r x x < 1 := ((c.comparison.metric h hf).diag _ hr hi x).trans_lt zero_lt_one
  exact ENNReal.toReal_pos (op.measure_pos μ ⟨x,mem⟩).ne' (measure_ne_top _ _)

variable [Nonempty X] [IsFiniteMeasure μ]

/-- The inner comparison radius A and its volume loss D are independent
of M. This order permits choosing M from D. -/
theorem peak_mass (density : ∀ h, b.ratio (p h).val = d.F h) :
    ∃ A D : ℝ, 1 ≤ A ∧ 0 < D ∧
      (∀ h, (∀ x, |d.F h x| ≤ B) → ∀ r, 0 < r → r ≤ 1 → ∀ x y, δ h r x y < A →
        unitMass μ (δ h) r x ≤ D * unitMass μ (δ h) r y) ∧
      ∀ M : ℝ, 0 < M → ∃ T η : ℝ, 0 < T ∧ T ≤ 1 ∧ 0 < η ∧
        ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ r, 0 < r → r ≤ T → ∀ x,
        ∀ v : a.Test, 1 ≤ v.val x →
          (∀ y, δ h r x y < A → v.val y ≤ M ∧ -M ≤ r * b.lcmaTest (p h).val v y) →
          η * unitMass μ (δ h) r x ≤ μ.real {y | 1/2 ≤ v.val y} := by
  obtain ⟨A,hA,gains⟩ := c.heat.scales
  obtain ⟨D,hD,shift⟩ := c.growth.shift c.comparison.metric A hA
  refine ⟨A,D,hA,hD,?_,?_⟩
  · intro h hf r hr hi x y close
    exact (measureReal_mono (fun _ hx => lt_of_lt_of_le hx hA)).trans (shift h hf r hr hi x y close)
  intro M hm
  obtain ⟨K,U,hk,hu,_,cap⟩ := c.caps.centered c.continuous density hm
  obtain ⟨R,S,ε,C,θ,_,kr,hs,he,hc,hθ,_,tests⟩ := c.interior K hk
  have hr₁ := hk.trans kr.le
  obtain ⟨T,g,L,ht,hg,hl,gain⟩ := gains R hr₁
  obtain ⟨α,ha,ha₁,nest⟩ := LCMA.comparison (X := X) hg hl
  obtain ⟨N,W,k,hn,hw,hw₁,hkp,vol⟩ := c.heat.unit_volume c.growth
  obtain ⟨l,hp,_,small⟩ := small_radius hθ (2*M*C)
  let β := min ε l
  have hb : 0 < β := lt_min he hp
  have fit : C * β ^ θ < 1 / (4*M) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hb.le (min_le_right _ _) hθ.le) hc) ?_
    rw [lt_div_iff₀ (by positivity)]
    linarith only [small]
  refine ⟨min W (min T (min U S)),β*(k*α^N),lt_min hw (lt_min ht (lt_min hu hs)),
    (min_le_left _ _).trans hw₁,by positivity,?_⟩
  intro h hf r hr rt x v peak bound
  obtain ⟨rw',rt',ru,rs⟩ := show r ≤ W ∧ r ≤ T ∧ r ≤ U ∧ r ≤ S by simpa only [le_min_iff] using rt
  have hi := rw'.trans hw₁
  have hα := mul_pos ha hr
  have ar := mul_le_of_le_one_left hr.le ha₁.le
  have localTest := tests h hf _ hα (ar.trans rs) x
  obtain ⟨G,hG,center,inside,op⟩ := cap h hf _ hα (ar.trans ru) x
  have xmem : δ h (α*r) x x < R :=
    ((c.comparison.metric h hf).diag _ hα (ar.trans hi) x).trans_lt (zero_lt_one.trans_le hr₁)
  have lower := vol h hf r hr rw' _ hα ar x
  rw [mul_div_cancel_right₀ _ hr.ne'] at lower
  rw [mul_assoc]
  have inc : {y | δ h (α*r) x y < 1} ⊆ {y | δ h (α*r) x y < R} :=
    fun _ hx => lt_of_lt_of_le hx hr₁
  refine (mul_le_mul_of_nonneg_left (lower.trans (measureReal_mono inc)) hb.le).trans ?_
  apply localTest.maximum.peak localTest.pos (min_le_left ε l) hc hθ hm fit xmem hG center
    _ (fun y _ => op y) v.property peak
  · intro y hy
    obtain ⟨val,src⟩ := bound y (nest _ _ _ _ (gain h hf) r hr rt' _ hα le_rfl x y hy)
    refine ⟨val,?_⟩
    rw [mul_assoc]
    exact (show -M ≤ α * (-M) from (by rw [mul_neg,neg_le_neg_iff]; exact mul_le_of_le_one_left hm.le ha₁.le)).trans
      (mul_le_mul_of_nonneg_left src ha.le)
  · exact fun _ hx => (inside (closure_mono inter_subset_right hx)).trans_lt kr

end SpatialControl
end LCMA
