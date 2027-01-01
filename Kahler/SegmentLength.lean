module

public import Kahler.CurveSpeed
public import Kahler.ChainDistance

/-! # Bounding Riemannian distance by chart-chain costs

Each edge is parametrized at constant coordinate velocity on [0,1].
The intrinsic speed need not be constant. Its pointwise upper bound
integrates to the edge cost, and the triangle inequality combines edges.
-/

@[expose] public section
namespace Kahler
open Set Manifold MeasureTheory
open scoped Bundle Manifold ENNReal

/-- A uniform velocity bound on the unit interval also bounds the
distance between the endpoints. This uses no minimizing path. -/
theorem edist_le_of_velocity_bound {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [∀ x : M, ENorm (TangentSpace I x)] [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]
    {γ : ℝ → M} {x y : M} {R : ℝ≥0∞} (reg : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1))
    (hx : γ 0 = x) (hy : γ 1 = y)
    (bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖mfderivWithin 𝓘(ℝ) I γ (Icc 0 1) t 1‖ₑ ≤ R) :
    riemannianEDist I x y ≤ R := by
  refine (riemannianEDist_le_pathELength reg hx hy zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  exact (setLIntegral_mono' (g := fun _ => R) measurableSet_Icc bound).trans_eq
    (by simp [Real.volume_Icc])

namespace ComplexCover.Potential

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (k : a.Potential) {x y : X} {r : ℝ}

local notation "J" => 𝓘(ℝ, ι → ℂ)

/-- Realize an edge by a curve with the prescribed speed bound. -/
theorem step_curve (hr : 0 ≤ r) (edge : k.step x y r) :
    letI := a.realAtlas
    ∃ γ : ℝ → X, ContMDiffOn 𝓘(ℝ) J 1 γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, k.curveSpeed γ (Icc 0 1) t ≤ r := by
  let := a.realAtlas
  obtain ⟨i,z,v,rfl,rfl,seg⟩ := edge
  let p (t : ℝ) := z + t • v
  let γ := a.e i ∘ p
  have line : ContDiff ℝ 1 p := contDiff_const.add (contDiff_id.smul contDiff_const)
  have reg : ContMDiffOn 𝓘(ℝ) J 1 γ (Icc 0 1) :=
    (a.contMDiffOn_param i).comp (contMDiffOn_iff_contDiffOn.mpr line.contDiffOn)
      (fun _ ht => (seg _ ht).1)
  have lift (t) (ht : t ∈ Icc (0:ℝ) 1) : (a.e i).symm (γ t) = p t :=
    (a.e i).left_inv (seg t ht).1
  refine ⟨γ,reg,by simp [γ,p],by simp [γ,p],?_⟩
  intro t ht
  have dp : HasDerivAt p v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add z
  have hd : HasDerivWithinAt ((a.e i).symm ∘ γ) v (Icc 0 1) t :=
    dp.hasDerivWithinAt.congr lift (lift t ht)
  obtain ⟨src,cost⟩ := seg t ht
  have hi : γ t ∈ (a.e i).target := (a.e i).map_source src
  rw [k.curveSpeed_eq ht (uniqueDiffOn_Icc zero_lt_one t ht) hi (reg.continuousOn t ht) hd,
    lift t ht]
  rw [← k.speed_sq src] at cost
  exact (sq_le_sq₀ (k.speed_nonneg _ _ _) hr).mp cost

theorem riemannianEDist_le_step (hr : 0 ≤ r) (edge : k.step x y r) :
    letI := a.realAtlas
    letI := k.tangentMetric
    riemannianEDist J x y ≤ ENNReal.ofReal r := by
  let := a.realAtlas
  let := k.tangentMetric
  obtain ⟨γ,reg,hx,hy,bound⟩ := k.step_curve hr edge
  refine edist_le_of_velocity_bound reg hx hy fun t ht => ?_
  rw [k.eNorm_velocity (reg.mdifferentiableOn one_ne_zero t ht)]
  exact ENNReal.ofReal_le_ofReal (bound t ht)

theorem riemannianEDist_le_chain (p : Chain k.step x y r) :
    letI := a.realAtlas
    letI := k.tangentMetric
    riemannianEDist J x y ≤ ENNReal.ofReal r := by
  let := a.realAtlas
  let := k.tangentMetric
  induction p with
  | refl x => rw [riemannianEDist_self, ENNReal.ofReal_zero]
  | edge hr e => exact k.riemannianEDist_le_step hr e
  | reverse _ ih => rwa [riemannianEDist_comm]
  | append p q hp hq =>
    rw [ENNReal.ofReal_add p.nonneg q.nonneg]
    exact riemannianEDist_triangle.trans (add_le_add hp hq)

end ComplexCover.Potential
end Kahler
