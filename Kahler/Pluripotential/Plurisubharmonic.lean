module

public import Kahler.LineLaplacian
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Kahler.DiscContact
import Kahler.DiscTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Continuous plurisubharmonic functions on an open coordinate domain

Use harmonic comparison on every affine complex disc, including at
points other than the centre. The equivalent upper-test criterion only
differentiates the local support. The ambient function stays continuous.
-/
@[expose] public section
namespace Kahler
open Set Filter Metric InnerProductSpace Laplacian ComplexCoordinates ComplexHessian
open PotentialChart (complexify)
open scoped Topology ComplexOrder

/-- The line definition, for finite continuous potentials. -/
structure ContinuousPSHOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (u : E → ℝ) : Prop where
  cont : ContinuousOn u U
  compare : ∀ (x v : E), v ≠ 0 → ∀ r : ℝ, 0 < r →
    (∀ z ∈ closedBall (0 : ℂ) r, x + z • v ∈ U) →
    ∀ h : ℂ → ℝ, ContinuousOn h (closedBall 0 r) → HarmonicOnNhd h (ball 0 r) →
      (∀ z ∈ sphere 0 r, u (x + z • v) ≤ h z) →
      ∀ t ∈ ball 0 r, u (x + t • v) ≤ h t

private theorem laplacian_translate (f : ℂ → ℝ) (z : ℂ) (c : ℝ) :
    Δ (fun w : ℂ => f (z+w) + c) 0 = Δ f z := by
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_add_const (show 1 ≤ 2 by decide), iteratedFDeriv_comp_add_left, add_zero]

private theorem laplacian_sq (z : ℂ) : Δ (fun w : ℂ => ‖w‖^2) z = 4 := by
  have h := laplacian_translate (fun w => ‖w‖^2) z 0
  simp only [add_zero] at h
  exact h.symm.trans (laplacian_norm_sq_add z)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set (ι → ℂ)} {u : (ι → ℂ) → ℝ}

/-- The usual viscosity test for nonnegativity of the Levi form. -/
def LeviUpperTest (U : Set (ι → ℂ)) (u : (ι → ℂ) → ℝ) : Prop :=
  ∀ x ∈ U, ∀ g : (ι → ℂ) → ℝ, ContDiffAt ℝ 2 g x → g x = u x →
    (∀ᶠ y in 𝓝 x, u y ≤ g y) → (gram X Y (complexify g) x).PosSemidef

theorem ContinuousPSHOn.levi (p : ContinuousPSHOn U u) (op : IsOpen U) :
    LeviUpperTest U u := by
  intro x hx g hg eq bound
  apply (gram_posSemidef_iff_line hg).mpr
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let a (z : ℂ) := x + z • v
  have az : a 0 = x := by simp [a]
  have sm : ContDiffAt ℝ 2 a 0 := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have near : Tendsto a (𝓝 0) (𝓝 x) := az ▸ sm.continuousAt
  apply disc_test_nonneg (u := u ∘ a) (f := g ∘ a)
    ((show ContDiffAt ℝ 2 g (a 0) by rw [az]; exact hg).comp 0 sm)
    (by simp only [Function.comp_apply,az,eq]) (near.eventually bound)
  obtain ⟨δ,hδ,sub⟩ := nhds_basis_closedBall.mem_iff.mp (near (op.mem_nhds hx))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
    with r hr small h ch harm edge
  exact p.compare x v hv r hr (fun _ hz => sub (closedBall_subset_closedBall
    (le_of_lt small) hz)) h ch harm edge 0 (mem_ball_self hr)

theorem LeviUpperTest.psh (p : LeviUpperTest U u) (op : IsOpen U) (cu : ContinuousOn u U) :
    ContinuousPSHOn U u := by
  refine ⟨cu,?_⟩
  intro x v hv r _ inside h ch harm edge t ht
  by_contra! fail
  -- Add a strictly superharmonic cap, retaining the violation at t.
  have d : 0 < r^2 + 1 := by positivity
  obtain ⟨ε,hε,small⟩ := exists_between (div_pos (sub_pos.mpr fail) d)
  let q (z : ℂ) := ‖z‖ ^ 2
  let f (z : ℂ) := h z + ε * (r^2 + 1) - ε * q z
  have sq : ContDiff ℝ 2 q := contDiff_id.norm_sq ℂ
  have cf : ContinuousOn f (closedBall 0 r) :=
    (ch.add continuousOn_const).sub (continuousOn_const.mul sq.continuous.continuousOn)
  have df (z : ℂ) (hz : z ∈ ball 0 r) : ContDiffAt ℝ 2 f z :=
    ((harm z hz).1.add contDiffAt_const).sub (contDiffAt_const.mul sq.contDiffAt)
  have dom (z : ℂ) (hz : z ∈ sphere 0 r) : u (x + z • v) < f z := by
    have eq : ‖z‖ = r := by simpa only [mem_sphere,dist_zero_right] using hz
    simp only [f,q,eq]
    linarith only [edge z hz,hε]
  have low : f t < u (x + t • v) := by
    unfold f q
    linarith only [(lt_div_iff₀ d).mp small,mul_nonneg hε.le (sq_nonneg ‖t‖)]
  obtain ⟨y,hy,g,dg,eq,le,z,hz,C,along⟩ := exists_disc_contact op cu hv inside cf df dom ht low
  have lap := (gram_posSemidef_iff_line dg).mp (p y hy g dg eq le) v
  rw [funext along,laplacian_translate] at lap
  have cc : ContDiffAt ℝ 2 (fun _ : ℂ => ε * (r^2 + 1)) z := contDiffAt_const
  have hh := harm z hz
  have ds : ContDiffAt ℝ 2 (ε • q) z := sq.contDiffAt.const_smul ε
  have diff : f = (h + (fun _ : ℂ => ε * (r^2 + 1))) - ε • q := rfl
  have plus : ContDiffAt ℝ 2 (h + (fun _ : ℂ => ε * (r^2 + 1))) z := hh.1.add cc
  rw [diff, plus.laplacian_sub ds,
    hh.1.laplacian_add cc,laplacian_const,hh.2.eq_of_nhds,laplacian_smul ε sq.contDiffAt,
    show Δ q z = 4 from laplacian_sq z,Pi.zero_apply,smul_eq_mul] at lap
  linarith

theorem continuousPSHOn_iff (op : IsOpen U) :
    ContinuousPSHOn U u ↔ ContinuousOn u U ∧ LeviUpperTest U u :=
  ⟨fun h => ⟨h.cont,h.levi op⟩,fun ⟨c,h⟩ => h.psh op c⟩

end Kahler
