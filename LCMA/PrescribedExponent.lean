module

public import LCMA.SuperCriterion
public import LCMA.HolderRecovery
public import LCMA.HolderSeparation

/-! # The prescribed Hölder exponent and the dual distance

The L¹ metric remains the default on tests. The distance in (5.49) is
the pullback of the Hölder dual distance of two smooth probabilities.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
    {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
    {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {f u : X → ℝ}
local notation "μ" => b.probability ν
local notation "H" => Lp ℝ 2 (μ)
local notation "J" => ContinuousMap.toLp 2 (μ) ℝ

namespace SuperTest
variable (hb : b.Smooth) (hg : g.val.Smooth) {γ K : ℝ}
local notation "P" => SuperTest ν g

def dualDistance (γ : ℝ) (v z : P) :=
  Probe.dual γ (v.probe hb hg) (z.probe hb hg)

theorem dualDistance_eq (γ : ℝ) (v z : P) :
    dualDistance hb hg γ v z =
      ⨆ d : {d : C(X,ℝ) // HolderBound γ 1 d},
        |∫ x, d.val x * b.lcmaTest g.val (v.test - z.test) x ∂(μ)| := by
  unfold dualDistance Probe.dual
  refine iSup_congr fun d => ?_
  have int (s : P) : Integrable (fun x => d.val x * (s.probe hb hg).val x) (μ) :=
    (d.val.continuous.mul (s.probe hb hg).val.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Probe.expect_eq, Probe.expect_eq, ← integral_sub (int v) (int z)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_sub, map_sub]
  change d.val x * ((1 + b.lcmaTest g.val v.test x) - (1 + b.lcmaTest g.val z.test x)) = _
  rw [add_sub_add_left_eq_sub]
  rfl

theorem dualDistance_le (hp : 0 < γ) (v z : P) :
    dualDistance hb hg γ v z ≤ Metric.diam (Set.univ : Set X) ^ γ :=
  Probe.dual_le hp _ _

theorem dualDistance_comm (γ : ℝ) (v z : P) :
    dualDistance hb hg γ v z = dualDistance hb hg γ z v :=
  Probe.dual_comm _ _ _

theorem dualDistance_triangle (hp : 0 < γ) (v z r : P) :
    dualDistance hb hg γ v r ≤ dualDistance hb hg γ v z + dualDistance hb hg γ z r :=
  Probe.dual_triangle hp _ _ _

theorem dualDistance_eq_zero [ConnectedSpace X] (hp : 0 < γ) (hl : γ ≤ 1) (v z : P) :
    dualDistance hb hg γ v z = 0 ↔ v = z :=
  (Probe.dual_eq_zero hp hl _ _).trans (probe_injective hb hg).eq_iff

variable (w : a.Partition)
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (p : SlicePoisson g E Y)


omit [CompleteSpace E] [CompleteSpace Y] in
include w p in
theorem prescribed_iff (reg : SmoothElliptic g) (sol : ChartSolution ν g u f)
    (hp : 0 < γ) (hl : γ ≤ 1) (hk : 0 ≤ K) :
    (∃ v : C(X,ℝ), ⇑v =ᵐ[μ] u ∧ HolderBound γ K v) ↔
    ∀ v z : P, |v.potential f - z.potential f| ≤ K * dualDistance hb hg γ v z := by
  have equiv := Probe.holder_iff_dual (a := a) hp hl hk (sol.data ν)
  constructor
  · rintro ⟨r,hr,cap⟩ v z
    rw [potential_eq hb hg sol, potential_eq hb hg sol]
    exact equiv.mp ⟨r,hr.trans (sol.data_ae ν).symm,cap⟩ _ _
  · intro h
    have surj := probe_surjective (ν := ν) w p hb hg reg
    suffices ∃ r : C(X,ℝ), ⇑r =ᵐ[μ] sol.data ν ∧ HolderBound γ K r by
      obtain ⟨r,hr,cap⟩ := this
      exact ⟨r,hr.trans (sol.data_ae ν),cap⟩
    apply equiv.mpr
    intro q r
    obtain ⟨v,rfl⟩ := surj q
    obtain ⟨z,rfl⟩ := surj r
    simpa only [potential_eq hb hg sol, dualDistance] using h v z

/-- The optimal nonnegative bound is infinite if there are no admissible bounds. -/
def bestBound (admissible : ℝ → Prop) : ℝ≥0∞ :=
  ⨅ K : ℝ, ⨅ _ : 0 ≤ K ∧ admissible K, ENNReal.ofReal K

omit [CompleteSpace E] [CompleteSpace Y] in
include w p in
theorem seminorm_identity (reg : SmoothElliptic g) (sol : ChartSolution ν g u f)
    (hp : 0 < γ) (hl : γ ≤ 1) :
    bestBound (fun K => ∃ v : C(X,ℝ), ⇑v =ᵐ[μ] u ∧ HolderBound γ K v) =
    bestBound (fun K => ∀ v z : P,
      |v.potential f - z.potential f| ≤ K * dualDistance hb hg γ v z) := by
  unfold bestBound
  refine iInf_congr fun K => ?_
  by_cases hk : 0 ≤ K
  · simp only [prescribed_iff hb hg w p reg sol hp hl hk]
  · simp [hk]

end SuperTest
end LCMA
