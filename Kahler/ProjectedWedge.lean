module

public import Kahler.FiberMixed
public import Kahler.ChartDensityIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A local capacity estimate in an arbitrary chart

The test need only be smooth on a neighborhood of the projected support.
All volume integrals on the manifold are in determinant units. The test
integral on the base is in top exterior power units.
-/
@[expose] public section
noncomputable section
namespace Kahler
open ComplexCoordinates ComplexHessian MeasureTheory Set Filter LocalMixed
open scoped Topology ComplexOrder ContDiff

/-- Dimension factor for an m-dimensional base and one vertical coordinate. -/
def fiberConstant (m : ℕ) : ℝ :=
  wedgeFactor m * ((m+1).descFactorial m : ℝ) / m

theorem fiberConstant_pos {m : ℕ} (hm : 0 < m) : 0 < fiberConstant m :=
  div_pos (mul_pos (wedgeFactor_pos m)
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (Nat.le_succ _)))) (Nat.cast_pos.mpr hm)

namespace ComplexCover
variable {m : ℕ} {κ M : Type*} [MetricSpace M]
  {a : ComplexCover (Fin (m+1)) κ M} {χ : M → ℝ} {i : κ} {L : ℝ} {g : a.Potential}
local notation "W" => (Fin (m+1) → ℂ)
local notation "B" => (Fin m → ℂ)
local notation "f" => a.planeTest i χ
local notation "π₀" => a.planeProjection i
local notation "ν₀" => (MeasureTheory.volume : Measure W)

theorem planeTest_apply {z : W} (hz : z ∈ (a.e i).source) :
    (f) (planeSplit m z) = χ (a.e i z) := by
  have eq : (a.planeParam i).symm (a.e i z) = planeSplit m z := by
    change planeSplit m ((a.e i).symm (a.e i z)) = _
    rw [(a.e i).left_inv hz]
  rw [← eq,planeTest_coord ((a.e i).map_source hz)]

/-- Transfer all Hessian upper bounds through the chart. -/
theorem planeTest_powers
    (hess : ∀ x, ∀ j : ℕ, g.HessianUpperAt (fun y => -(χ y ^ j)) ((j:ℝ)*χ x^(j-1)*L) x)
    {z : W} (hz : z ∈ (a.e i).source) (j : ℕ) :
    (((((j:ℝ)*((f) ∘ planeSplit m) z^(j-1)*L) : ℝ) : ℂ) • form (g.v i) z -
      form (fun w => -(((f) ∘ planeSplit m) w ^ j)) z).PosSemidef := by
  have ev : (fun w => -(((f) ∘ planeSplit m) w ^ j)) =ᶠ[𝓝 z]
      (fun x => -(χ x ^ j)) ∘ a.e i := by
    filter_upwards [(a.e i).open_source.mem_nhds hz] with w hw
    simp only [Function.comp_apply,planeTest_apply hw]
  have eq := gram_congr X Y (ev.fun_comp Complex.ofReal)
  change form _ z = form _ z at eq
  rw [eq,Function.comp_apply,planeTest_apply hz]
  exact hess _ j i z hz rfl

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype κ] {D : Set M}

/-- The local estimate only integrates over the part of the chart where
the smooth horizontal test is defined. -/
theorem Potential.projected_moment (hm : 0 < m) (sm : a.SmoothScalar χ) (nn : ∀ x, 0 ≤ χ x)
    (op : IsOpen D) (supp : tsupport χ ⊆ D) (src : D ⊆ (a.e i).target) (hl : 0 ≤ L)
    (hess : ∀ x, ∀ j : ℕ, g.HessianUpperAt (fun y => -(χ y ^ j)) ((j:ℝ)*χ x^(j-1)*L) x)
    {U : Set B} {v : B → ℝ} (ou : IsOpen U) (inside : (π₀) '' tsupport χ ⊆ U)
    (reg : ContDiffOn ℝ 3 v U) (pos : ∀ y ∈ U, (form v y).PosSemidef)
    (range : ∀ y ∈ U, v y ∈ Icc (0:ℝ) 1) :
    (∫ z, LocalMixed.moment (g.v i) (horizontal v) ((f) ∘ planeSplit m) m z) ≤
      ((m+1).descFactorial m:ℝ) * L^m * (g.volume ν₀).real D := by
  obtain ⟨smooth,comp,inc⟩ := planeTest_regular sm supp src
  let π := fun z : W => (planeSplit m z).1
  let S := ((a.e i).source ∩ (a.e i) ⁻¹' D) ∩ π ⁻¹' U
  have os : IsOpen S := ((a.e i).isOpen_inter_preimage op).inter
    (ou.preimage (continuous_fst.comp (planeSplit m).continuous))
  have sub : S ⊆ (a.e i).source := fun _ hz => hz.1.1
  have here : tsupport ((f) ∘ planeSplit m) ⊆ S := by
    intro z hz
    have mem := tsupport_comp_subset_preimage (f) (planeSplit m).continuous hz
    have chart := inc mem
    have h : (planeSplit m).symm (planeSplit m z) ∈ (a.e i).source ∩ (a.e i) ⁻¹' D := chart
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    exact ⟨h,inside (planeTest_projection sm (supp.trans src) ⟨planeSplit m z,mem,rfl⟩)⟩
  have hv : ContDiffOn ℝ 3 (horizontal v) S := os.contDiffOn_iff.mpr fun z hz =>
    (contDiffAt_projection (z := z) (reg.contDiffAt (ou.mem_nhds hz.2))).sub contDiffAt_const
  have ht (z) (hz : z ∈ S) : (form (horizontal v) z).PosSemidef := by
    rw [horizontal_form ((reg.contDiffAt (ou.mem_nhds hz.2)).of_le (by norm_num)),
      MatrixCalculus.fiberLift_posSemidef_iff]
    exact pos _ hz.2
  have rv (z) (hz : z ∈ S) : horizontal v z ∈ Icc (-1:ℝ) 0 := by
    have h := range (π z) hz.2
    change v (π z) - 1 ∈ Icc (-1:ℝ) 0
    exact ⟨by linarith only [h.1],sub_nonpos.mpr h.2⟩
  have test : ContDiff ℝ 2 ((f) ∘ planeSplit m) :=
    (smooth.of_le (by simp)).comp ((planeSplit m).contDiff.restrict_scalars ℝ)
  obtain ⟨base,eq⟩ := g.integral_density_on ν₀ os.measurableSet sub
  have bound := (LocalMixed.estimate os (((g.smooth i).mono sub).of_le (by norm_num))
    (fun z hz => g.positive _ z (sub hz)) hv ht rv test.contDiffOn
    (comp.comp_homeomorph (planeSplit m).toHomeomorph) here
    (fun z _ => planeTest_nonneg nn _) hl (fun _ hz => planeTest_powers hess (sub hz))
    base (show m ≤ Fintype.card (Fin (m+1)) by simp)).2
  rw [Fintype.card_fin] at bound
  have zero (x : W) (hx : x ∉ S) :
      LocalMixed.moment (g.v i) (horizontal v) ((f) ∘ planeSplit m) m x = 0 := by
    have off : x ∉ tsupport ((f) ∘ planeSplit m) := fun h => hx (here h)
    rw [LocalMixed.moment,image_eq_zero_of_notMem_tsupport off,zero_pow hm.ne',zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change (∫ z in S, g.density i z ∂ν₀) ≤ _
  let := g.volume_finite ν₀
  rw [eq]
  exact measureReal_mono (image_subset_iff.mpr fun _ hz => hz.1.2)

/-- Weighted smooth tests on arbitrary interior neighborhoods. The density
on the base is the top exterior power, with no missing Haar factor. -/
theorem Potential.projected_wedge (hm : 0 < m) (sm : a.SmoothScalar χ) (nn : ∀ x, 0 ≤ χ x)
    (op : IsOpen D) (supp : tsupport χ ⊆ D) (src : D ⊆ (a.e i).target) (hl : 0 ≤ L)
    (hess : ∀ x, ∀ j : ℕ, g.HessianUpperAt (fun y => -(χ y ^ j)) ((j:ℝ)*χ x^(j-1)*L) x)
    {U : Set B} {v : B → ℝ} (ou : IsOpen U) (inside : (π₀) '' tsupport χ ⊆ U)
    (reg : ContDiffOn ℝ 3 v U) (pos : ∀ y ∈ U, (form v y).PosSemidef)
    (range : ∀ y ∈ U, v y ∈ Icc (0:ℝ) 1) :
    (∫ y, complexFiberEnergy (f) (m+1) y * topWedgeDensity (form v y)) ≤
      fiberConstant m * L^(m+1) * (g.volume ν₀).real D := by
  have bound := projected_moment hm sm nn op supp src hl hess ou inside reg pos range
  have dom := supp.trans src
  have power (x) : g.HessianUpperAt (fun y => -χ y) L x := by simpa using hess x 1
  have est := fiber_mixed hm sm dom nn power
    (fun _ hy => (reg.contDiffAt (ou.mem_nhds (inside hy))).of_le (by norm_num))
    (fun _ hy => pos _ (inside hy))
  have both := est.trans (mul_le_mul_of_nonneg_left bound hl)
  obtain ⟨smooth,comp,_⟩ := planeTest_regular sm supp src
  have support := (complexFiberEnergy_properties smooth comp
    (planeTest_nonneg nn) (m+1) zero_lt_one).2.2.1
  have pm := Nat.cast_pos (α := ℝ) |>.mpr hm
  rw [integral_wedge (fun _ h => pos _ (inside (planeTest_projection sm dom (support h))))]
  apply (mul_le_mul_iff_right₀ pm).mp
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left both (wedgeFactor_pos m).le).trans_eq ?_
  unfold fiberConstant
  field_simp
  ring

end ComplexCover
end Kahler
