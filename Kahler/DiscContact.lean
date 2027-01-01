module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Kahler.PenalizedMaximum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lifting a strict comparison failure on an affine complex disc

The normal penalty uses an auxiliary Euclidean distance, even when the
original space carries a nonsmooth norm. The maximizer can move off the
disc. Along a parallel line through it the penalty is exactly constant.
-/
@[expose] public section
namespace Kahler
open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  {U : Set E} {u : E → ℝ} {x v : E} {r : ℝ} {f : ℂ → ℝ}

omit [FiniteDimensional ℝ E] in
private theorem disc_tube (op : IsOpen U)
    (sub : ∀ z ∈ closedBall (0 : ℂ) r, x + z • v ∈ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ closedBall (0 : ℂ) r, ∀ e ∈ closedBall (0 : E) ρ,
      x + z • v + e ∈ U := by
  let a (p : ℂ × E) := x + p.1 • v + p.2
  have cont : Continuous a := (continuous_const.add
    (continuous_fst.smul continuous_const)).add continuous_snd
  have h : closedBall (0 : ℂ) r ×ˢ ({0} : Set E) ⊆ a ⁻¹' U := by
    rintro ⟨z,e⟩ ⟨hz,(rfl : e = 0)⟩
    simpa [a] using sub z hz
  obtain ⟨D,W,_,hw,m,n,fit⟩ := generalized_tube_lemma
    (isCompact_closedBall _ _) isCompact_singleton (op.preimage cont) h
  obtain ⟨ρ,hρ,inc⟩ := nhds_basis_closedBall.mem_iff.mp (hw.mem_nhds (n (mem_singleton _)))
  exact ⟨ρ,hρ,fun z hz e he => fit (show (z,e) ∈ D ×ˢ W from ⟨m hz,inc he⟩)⟩

theorem exists_disc_contact (op : IsOpen U) (hu : ContinuousOn u U) (hv : v ≠ 0)
    (sub : ∀ z ∈ closedBall (0 : ℂ) r, x + z • v ∈ U)
    (cf : ContinuousOn f (closedBall 0 r)) (df : ∀ z ∈ ball 0 r, ContDiffAt ℝ 2 f z)
    (edge : ∀ z ∈ sphere 0 r, u (x + z • v) < f z)
    {t : ℂ} (ht : t ∈ ball 0 r) (fail : f t < u (x + t • v)) :
    ∃ y ∈ U, ∃ g : E → ℝ, ContDiffAt ℝ 2 g y ∧ g y = u y ∧
      (∀ᶠ a in 𝓝 y, u a ≤ g a) ∧ ∃ z ∈ ball 0 r, ∃ C : ℝ,
        ∀ w : ℂ, g (y + w • v) = f (z + w) + C := by
  obtain ⟨ρ,hρ,inside⟩ := disc_tube op sub
  let K := closedBall (0 : ℂ) r ×ˢ closedBall (0 : E) ρ
  let V := ball (0 : ℂ) r ×ˢ ball (0 : E) ρ
  let a (p : ℂ × E) := x + p.1 • v + p.2
  let F (p : ℂ × E) := u (a p) - f p.1
  let P (e : E) := ‖toEuclidean e‖ ^ 2
  have sp : ContDiff ℝ 2 P := toEuclidean.contDiff.norm_sq ℝ
  have c : Continuous a := (continuous_const.add
    (continuous_fst.smul continuous_const)).add continuous_snd
  have m : MapsTo a K U := fun p hp => inside _ hp.1 _ hp.2
  have co : ContinuousOn F K := (hu.comp c.continuousOn m).sub
    (cf.comp continuous_fst.continuousOn (fun _ hp => hp.1))
  have outside : ∀ p ∈ K, p ∉ V → P p.2 = 0 → F p < 0 := by
    rintro ⟨z,e⟩ ⟨hz,_⟩ out eq
    have he : e = 0 := by simpa [P] using eq
    subst e
    have mem : z ∈ sphere 0 r :=
      le_antisymm hz (not_lt.mp (fun h => out ⟨h,mem_ball_self hρ⟩))
    simpa [F,a] using sub_neg.mpr (edge z mem)
  have start : (t,(0 : E)) ∈ K := ⟨ball_subset_closedBall ht,mem_closedBall_self hρ.le⟩
  have best : 0 < F (t,0) := by simpa [F,a] using sub_pos.mpr fail
  obtain ⟨L,_,⟨z,e⟩,pK,pV,maxi⟩ := exists_penalized_max (K := K) (V := V) (p := P ∘ Prod.snd)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) (isOpen_ball.prod isOpen_ball)
    co (sp.continuous.comp continuous_snd).continuousOn (fun _ _ => sq_nonneg _)
    start best (by simp [P]) outside
  obtain ⟨l,_,val⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.mpr hv)
  let π : E →L[ℂ] ℂ := (l v)⁻¹ • l
  have one : π v = 1 := inv_mul_cancel₀ (by rw [val]; exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))
  let y := a (z,e)
  let Z (b : E) := z + π (b - y)
  let D (b : E) := e + (b - y) - π (b-y) • v
  have hπ : ContDiff ℝ 2 (fun b => π (b-y)) :=
    (π.restrictScalars ℝ).contDiff.comp (contDiff_id.sub contDiff_const)
  have cz : ContDiff ℝ 2 Z := contDiff_const.add hπ
  have cd : ContDiff ℝ 2 D := (contDiff_const.add (contDiff_id.sub contDiff_const)).sub
    (hπ.smul contDiff_const)
  have zy : Z y = z := by simp [Z]
  have dy : D y = e := by simp [D]
  let C := F (z,e) - L * P e
  let g (b : E) := f (Z b) + L * P (D b) + C
  have fg : ContDiffAt ℝ 2 g y := by
    have dz : ContDiffAt ℝ 2 f (Z y) := by rw [zy]; exact df z pV.1
    exact ((dz.comp y cz.contDiffAt).add
      (contDiffAt_const.mul (sp.comp cd).contDiffAt)).add contDiffAt_const
  refine ⟨y,m pK,g,fg,?_,?_,z,pV.1,L * P e + C,?_⟩
  · simp only [g,zy,dy,C,F,y]
    ring
  · have near := (cz.continuous.prodMk cd.continuous).continuousAt
      (x := y) |>.eventually ((isOpen_ball.prod isOpen_ball).eventually_mem
        (show (Z y,D y) ∈ V by rw [zy,dy]; exact pV))
    filter_upwards [near] with b hb
    have eq : a (Z b,D b) = b := by
      change x + (z + π (b-y)) • v + (e + (b-y) - π (b-y) • v) = b
      rw [add_smul]
      unfold y a
      abel
    have bound : u (a (Z b,D b)) - f (Z b) - L * P (D b) ≤ C :=
      maxi (a := (Z b,D b)) ⟨ball_subset_closedBall hb.1,ball_subset_closedBall hb.2⟩
    rw [eq] at bound
    unfold g
    linarith only [bound]
  · intro w
    simp only [g,Z,D,add_sub_cancel_left,map_smul,one,smul_eq_mul,mul_one,
      add_sub_cancel_right,add_assoc]

end Kahler
