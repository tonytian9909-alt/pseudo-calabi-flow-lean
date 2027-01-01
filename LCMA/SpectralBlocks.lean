module

public import Kahler.Heat.HeatSpectralPairing
public import LCMA.SpectralDiagonal
public import LCMA.BlockNeighborhood
public import LCMA.ProjectedVolumes

/-! # Localized heat tests at the projected capacity scales

Use the unit balls centered at one pole at the upper endpoints of the
blocks. For a test supported in their finite intersection, (4.3) compares
each of these volumes with the volume centered on the support at the
lower endpoint. The time threshold precedes the choice of scale ratio.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler ComplexCover MeasureTheory Set
open scoped Topology RealInnerProductSpace

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [MeasurableSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {d : Family H X} {p : H → b.SameClass}
  {B T α K : ℝ} {δ : H → ℝ → X → X → ℝ}

variable [BorelSpace X] [CompactSpace X] [Fintype κ] [Nonempty X]
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
local notation "μ" => b.probability ν
local notation "J₂" => ContinuousMap.toLp 2 μ ℝ

/-- A uniform estimate for arbitrary finite truncations, poles and
solutions of the weighted heat equation. The heat and projection
estimates use the same moving generator and background probability. -/
def SpectralBlocks (d : Family H X) (p : H → b.SameClass) (ν : Measure (ι → ℂ))
    [ν.IsAddHaarMeasure] (B : ℝ) (δ : H → ℝ → X → X → ℝ) (T α K : ℝ) (I : Type*) : Prop :=
  ∀ h, (∀ x, |d.F h x| ≤ B) →
    b.HeatSpectrum (p h).val ν I →
    ∀ r : ℕ → ℝ, 0 < r 0 → r 0 ≤ T → (∀ i, r (i+1) = α * r i) →
    ∀ (z : X) (J : ℕ) (f : C(X,ℝ)), (∀ x, 0 ≤ f x) → (∫ x, f x ∂b.probability ν) = 1 →
    Function.support ⇑f ⊆ blockNeighborhood (δ h) r J z →
    ∀ u, HeatTest (b.testL2 ν) (b.lcmaL2 (p h).val ν)
      (ContinuousMap.toLp 2 (b.probability ν) ℝ f) (r 0) u →
    HeatBlock.Profile r u ∧
      (∀ i, 0 < blockVolumes (b.probability ν) (δ h) r z i) ∧
      HeatBlock.CrossBound r (blockVolumes (b.probability ν) (δ h) r z) u K J

/-- The loss from changing time and center is exactly the inverse
of D α^N from the unit-radius case of the volume comparison. -/
theorem SpatialControl.spectral_blocks (c : SpatialControl d p μ B δ) (w : a.Partition)
    (density : ∀ h, b.ratio (p h).val = d.F h) :
    ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ ∀ α : ℝ, 0 < α → α < 1 →
      ∃ K : ℝ, 0 < K ∧ ∀ I : Type*, SpectralBlocks d p ν B δ T α K I := by
  classical
  obtain ⟨U,C,hu,hi,hc,diagonal⟩ := c.spectral_diagonal density
  obtain ⟨N,S,_,hs,_,scale⟩ := c.heat.volume c.growth
  obtain ⟨D,hd,shift⟩ := scale 1 le_rfl
  refine ⟨min U S,lt_min hu hs,(min_le_left _ _).trans hi,fun α ha ha₁ => ?_⟩
  have factor := mul_pos hd (Real.rpow_pos_of_pos ha N)
  refine ⟨C / (D * α^N),div_pos hc factor,?_⟩
  intro I h hf P r hr rt step z J f nn mass supp u test
  have pos (i : ℕ) : 0 < r i := by
    induction i with
    | zero => exact hr
    | succ i ih => exact (mul_pos ha ih).trans_eq (step i).symm
  have anti : Antitone r := antitone_nat_of_succ_le fun i =>
    (step i).trans_le (mul_le_of_le_one_left (pos i).le ha₁.le)
  have fit (i : ℕ) := le_min_iff.mp ((anti (Nat.zero_le i)).trans rt)
  have vol (i : ℕ) : 0 < blockVolumes μ (δ h) r z i :=
    c.unitMass_pos hf (pos i) ((fit i).1.trans hi) z
  obtain ⟨_,rep⟩ := (p h).property
  refine ⟨test.profile_of_density mass pos anti,vol,P.crossBound rep w test nn mass pos anti ?_⟩
  intro i ij x hx A
  have bound := shift h hf _ (pos i) (fit i).2 z _ (pos (i+1)) (anti (Nat.le_succ i))
    x (supp hx i ij)
  have ratio : r (i+1) / r i = α := by rw [step,mul_div_cancel_right₀ _ (pos i).ne']
  rw [ratio] at bound
  obtain ⟨summ,upper⟩ := diagonal h hf _ (pos (i+1)) (fit (i+1)).1 I P.e P.rate
    P.orthonormal (P.rate_nonneg rep w) P.eigen x
  refine ((summ.sum_le_tsum A (fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))).trans
    upper).trans ?_
  rw [div_div]
  exact div_le_div_of_nonneg_left hc.le (mul_pos factor (vol i)) bound

/-- Tian–Zheng (5.44) on a finite sequence of scales. The capacity data
may live on a different space. The same pole and volumes enter every
step, including the last block containing the cutoff. -/
theorem SpectralBlocks.late {Y I : Type*} [MeasurableSpace Y] {n J : ℕ} {C L ε : ℝ}
    {MA : (Y → ℝ) → Measure Y} {potential : ℕ → Y → ℝ} {E rel : ℕ → ℝ}
    (blocks : SpectralBlocks d p ν B δ T α K I) (ha : α < 1) (hk : 0 < K)
    {h : H} (hf : ∀ x, |d.F h x| ≤ B) (P : b.HeatSpectrum (p h).val ν I)
    {r : ℕ → ℝ} (hr : 0 < r 0) (rt : r 0 ≤ T) (step : ∀ i, r (i+1) = α * r i)
    {z : X} {f : C(X,ℝ)} (nn : ∀ x, 0 ≤ f x) (mass : (∫ x, f x ∂μ) = 1)
    (supp : Function.support ⇑f ⊆ blockNeighborhood (δ h) r J z)
    {u : ℝ → Lp ℝ 2 μ} (test : HeatTest (b.testL2 ν) (b.lcmaL2 (p h).val ν) (J₂ f) (r 0) u)
    (chain : ProjectedVolumes.Chain MA n r (blockVolumes μ (δ h) r z) C J potential E rel)
    (hn : 2 ≤ n) (hc : 0 < C) (hl : 0 ≤ L)
    (last : InverseCapacity.radius (n-1) (E J) ≤ L * J)
    {F : X → ℝ} (hF : MemLp F 2 μ) (mem : MemLp F n μ) (pos : ∀ x, 0 ≤ F x)
    (lo : r J ≤ ε) (hi : ε ≤ r 0) :
    (∫ s in ε..r 0, ⟪u s,hF.toLp F⟫) ≤
      HeatBlock.lateConstant n α K (ProjectedVolumes.factor n C * L) *
        lpNorm F n μ * (J:ℝ)^(((n:ℝ)-1)/n) := by
  obtain ⟨profile,vol,cross⟩ := blocks h hf P r hr rt step z J f nn mass supp u test
  exact chain.late profile hn ha hk hc hl vol (fun i => (step i).le) cross last hF mem pos lo hi

end LCMA
