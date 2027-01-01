module

public import LCMA.PeakMass
public import LCMA.ResolventPair
public import LCMA.ResolventPowers
import Kahler.DyadicAbsorption
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An iterated resolvent bound in the implicit ball volume

The analogue of the diagonal estimate needed for localized positive tests
can be obtained directly from the shifted equations. At half scale the
coefficient of the lower iterate is exponentially small in its order.
Absorption at an approximate maximum fixes the order before the data.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler ComplexCover MeasureTheory Set

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [MeasurableSpace X] {a : ComplexCover ι κ X} {b : a.Potential}
  {d : Family H X} {p : H → b.SameClass} {B : ℝ} {δ : H → ℝ → X → X → ℝ}

/-- One volume comparison suffices to choose the iteration order. -/
theorem SpatialControl.half_volume [Nonempty X] {μ : Measure X} [IsFiniteMeasure μ]
    (c : SpatialControl d p μ B δ) :
    ∃ T D : ℝ, 0 < T ∧ T ≤ 1 ∧ 0 < D ∧
      ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ r, 0 < r → r ≤ T → ∀ x,
        unitMass μ (δ h) r x ≤ D * unitMass μ (δ h) (r/2) x := by
  obtain ⟨K,T,hk,ht,hi,rough⟩ := c.heat.rough 1 le_rfl
  obtain ⟨D,hd,bound⟩ := c.growth K hk
  refine ⟨T,D,ht,hi,hd,?_⟩
  intro h hf r hr rt x
  have st := (half_le_self hr.le).trans rt
  refine (measureReal_mono ?_).trans (bound h hf _ (half_pos hr) (st.trans hi) x)
  intro y hy
  exact rough h hf _ (half_pos hr) st r hr (rt.trans hi) (by linarith) x y hy

variable [BorelSpace X] [Nonempty X] [CompactSpace X]

omit [Nonempty X] in
private theorem mass_of_scaled_peak {μ : Measure X} [IsFiniteMeasure μ]
    {u : C(X, ℝ)} (pos : 0 ≤ u) (mass : (∫ y, u y ∂μ) = 1)
    {x : X} (hx : 0 < u x) {η V : ℝ} (he : 0 < η)
    (high : η * V ≤ μ.real {y | 1/2 ≤ (u x)⁻¹ * u y}) :
    u x * V ≤ 2 / η := by
  let A := {y | 1/2 ≤ (u x)⁻¹ * u y}
  have meas : MeasurableSet A :=
    (isClosed_le continuous_const (continuous_const.mul u.continuous)).measurableSet
  have hi := u.continuous.integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have cmp := setIntegral_mono_on (integrable_const (μ := μ) (u x * (1/2))).integrableOn
    hi.integrableOn meas (fun y hy => (le_inv_mul_iff₀ hx).mp hy)
  rw [setIntegral_const, smul_eq_mul] at cmp
  have one := cmp.trans ((setIntegral_le_integral hi (ae_of_all _ pos)).trans_eq mass)
  rw [le_div_iff₀ he]
  linarith only [one,mul_le_mul_of_nonneg_right high hx.le]

omit [MeasurableSpace X] [BorelSpace X] [Nonempty X] [CompactSpace X] in
/-- Divide by the value of the upper iterate. The upper and lower
operator bounds come from different terms of the resolvent equation. -/
private theorem scaled_step {u : a.Potential} {t M D : ℝ} {x y : X} {f g : X → ℝ}
    (hg : a.Twice g) (pos : 0 < g x) (nf : 0 ≤ f y) (ng : 0 ≤ g y)
    (op : g y - f y = t * (Real.exp (b.ratio u y) * u.laplacian g y))
    {V W : ℝ} (hw : 0 < W) (shift : V ≤ D * W)
    (dom : (f y + g y) * W ≤ M * (g x * V)) (hm : 0 ≤ M) :
    let v : a.Test := (g x)⁻¹ • (⟨g,hg⟩ : a.Test)
    v.val y ≤ M * D ∧ -(M * D) ≤ t * b.lcmaTest u v y := by
  have le : f y + g y ≤ g x * (M * D) := by
    apply le_of_mul_le_mul_right _ hw
    exact dom.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left shift pos.le) hm).trans_eq (by ring))
  dsimp only
  constructor
  · exact (inv_mul_le_iff₀ pos).mpr ((le_add_of_nonneg_left nf).trans le)
  · rw [map_smul,smul_apply,smul_eq_mul,Potential.lcmaTest_apply,
      mul_left_comm,← op,le_inv_mul_iff₀ pos]
    linarith only [le,ng]

variable [Fintype κ] (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "μ" => b.probability ν

/-- A uniform L¹-to-pointwise bound for a fixed power of the actual
resolvent. The exponent, scale and constant are independent of the
chosen slice, source, pole and Banach realization of the Poisson solve. -/
theorem SpatialControl.resolvent_power (c : SpatialControl d p μ B δ)
    (density : ∀ h, b.ratio (p h).val = d.F h) :
    ∃ (m : ℕ) (T C : ℝ), 0 < m ∧ 0 < T ∧ T ≤ 1 ∧ 0 < C ∧
      ∀ h, (∀ x, |d.F h x| ≤ B) →
      ∀ {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        (P : SlicePoisson (p h) E Y) (r : ℝ) (hr : 0 < r), r ≤ T →
        ∀ f : C(X, ℝ), a.Twice f → 0 ≤ f → (∫ y, f y ∂μ) = 1 →
        ∀ x, ((continuousResolvent w ν P hr) ^ (m+1)) f x ≤ C / unitMass μ (δ h) r x := by
  obtain ⟨S,L,hs,hi,_,half⟩ := c.half_volume
  obtain ⟨m,hm,absorb⟩ := exists_absorbing_power L
  obtain ⟨A,D,_,hd,shift,build⟩ := c.peak_mass density
  let k : ℝ := 4 * (m + 1 : ℝ)
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨T,η,ht,_,he,peak⟩ := build _ (mul_pos hk hd)
  refine ⟨m,min S T,k * (2 / η),hm,lt_min hs ht,(min_le_left _ _).trans hi,by positivity,?_⟩
  intro h hb E Y _ _ _ _ _ _ P r hr rt f hf nf mass x
  let I := Ioc (0 : ℝ) (min S T) × X
  let V (i : I) := unitMass μ (δ h) i.1.val i.2
  let R (i : I) := continuousResolvent w ν P i.1.property.1
  let U (i : I) := ((R i) ^ m) f i.2
  let W (i : I) := ((R i) ^ (m+1)) f i.2
  let down (i : I) : I := (⟨i.1.val/2,half_pos i.1.property.1,
    (half_le_self i.1.property.1.le).trans i.1.property.2⟩,i.2)
  have vs (i : I) := i.1.property.2.trans (min_le_left _ _)
  have hv (i : I) : 0 < V i := c.unitMass_pos hb i.1.property.1 ((vs i).trans hi) i.2
  have hu (i : I) : 0 ≤ U i := continuousResolvent_pow_nonneg w ν P i.1.property.1 nf m i.2
  have hw (i : I) : 0 ≤ W i := continuousResolvent_pow_nonneg w ν P i.1.property.1 nf _ i.2
  have bdd : BddAbove (Set.range fun i => (U i + W i) * V i) := by
    refine ⟨‖f‖ + ‖f‖,?_⟩
    rintro _ ⟨i,rfl⟩
    have le (j : ℕ) : (R i ^ j) f i.2 ≤ ‖f‖ :=
      (le_abs_self _).trans ((((R i ^ j) f).norm_coe_le_norm i.2).trans
        (continuousResolvent_pow_le w ν P i.1.property.1 f j))
    exact (mul_le_of_le_one_right (add_nonneg (hu i) (hw i))
      (show V i ≤ 1 from measureReal_le_one)).trans (add_le_add (le m) (le (m+1)))
  have step (i : I) : U i ≤ (1/2 : ℝ)^m * U (down i) + m * W i := by
    have pair := continuousResolvent_pair w ν P i.1.property.1 (half_pos i.1.property.1)
      (half_le_self i.1.property.1.le)
    exact pair.half_power_le rfl m nf i.2
  let z : I := (⟨r,hr,rt⟩,x)
  change W z ≤ k * (2 / η) / V z
  rw [le_div_iff₀ (hv z)]
  by_cases hp : 0 < W z
  case neg =>
    rw [le_antisymm (le_of_not_gt hp) (hw z),zero_mul]
    positivity
  obtain ⟨i,wp,dom⟩ := exists_dominating_step down absorb hu hw hv bdd
    (fun i => half h hb _ i.1.property.1 (vs i) i.2) step hp
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hu z)) (hv z).le).trans
    ((dom z).trans (mul_le_mul_of_nonneg_left ?_ hk.le))
  let F := (R i ^ (m+1)) f
  have reg : a.Twice F := continuousResolvent_pow_twice w ν P i.1.property.1 hf _
  let v : a.Test := (W i)⁻¹ • (⟨F,reg⟩ : a.Test)
  have vx : 1 ≤ v.val i.2 := (inv_mul_cancel₀ wp.ne').ge
  refine mass_of_scaled_peak (u := F) (x := i.2)
    (continuousResolvent_pow_nonneg w ν P i.1.property.1 nf _)
    ((continuousResolvent_pow_mass w ν P i.1.property.1 f _).trans mass) wp he ?_
  refine peak h hb _ i.1.property.1 (i.1.property.2.trans (min_le_right _ _)) i.2 v vx ?_
  intro y near
  let j : I := (i.1,y)
  exact scaled_step reg wp (hu j) (hw j)
    (continuousResolvent_pow_eq w ν P i.1.property.1 hf m y) (hv j)
    (shift h hb _ i.1.property.1 ((vs i).trans hi) i.2 y near) (dom j) hk.le

end LCMA
