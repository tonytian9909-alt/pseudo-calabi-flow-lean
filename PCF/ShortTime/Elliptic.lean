module

public import Kahler.SmoothBranch
public import PCF.ShortTime.Cauchy
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Eliminate the pressure variable before solving the evolution

The codomain Y is a *fixed* model for functions modulo constants.
Thus the Poisson operator is onto Y, not onto the whole Hölder space.
The normalized pressure is constructed and its smoothness is proved
by adjoining a scalar gauge. The logarithm of the exponential integral
and the entropy-adjusted mean both translate by constants.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory
open Function Set Filter Kahler.Parabolic
open scoped Topology ContDiff

variable {E Y F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A family may have extra parameters in addition to the potential,
for example a change of spatial coordinates. -/
structure PoissonFamily (A E Y : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  U : Set A
  op : IsOpen U
  one : E
  lap : A → E →L[ℝ] Y
  rhs : A → Y
  gauge : A × E → ℝ
  constants : ∀ a ∈ U, lap a one = 0
  kernel : ∀ a ∈ U, ∀ p, lap a p = 0 → ∃ c : ℝ, p = c • one
  onto : ∀ a ∈ U, Surjective (lap a)
  shift : ∀ a ∈ U, ∀ p c, gauge (a,p+c • one) = gauge (a,p) + c
  smoothLap : ∀ a ∈ U, ContDiffAt ℝ ∞ lap a
  smoothRhs : ∀ a ∈ U, ContDiffAt ℝ ∞ rhs a
  smoothGauge : ∀ a ∈ U, ∀ p, ContDiffAt ℝ ∞ gauge (a,p)

/-- For the untransformed equation the parameter is the potential. -/
abbrev Poisson (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] := PoissonFamily E E Y

namespace PoissonFamily
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  (P : PoissonFamily A E Y) {a : A}

def residual (z : A × E) := (P.lap z.1 z.2 - P.rhs z.1, P.gauge z)

theorem solvable (ha : a ∈ P.U) : ∃! p, P.residual (a,p) = 0 := by
  obtain ⟨v,hv⟩ := P.onto a ha (P.rhs a)
  let z := v + (-P.gauge (a,v)) • P.one
  have e : P.lap a z = P.rhs a := by
    unfold z
    rw [map_add,map_smul,P.constants a ha,smul_zero,add_zero,hv]
  have g : P.gauge (a,z) = 0 := by rw [show z = _ from rfl, P.shift a ha,add_neg_cancel]
  refine ⟨z,Prod.ext (sub_eq_zero.mpr e) g, fun p hp => ?_⟩
  have ep : P.lap a p = P.rhs a := sub_eq_zero.mp (congrArg Prod.fst hp)
  have gp : P.gauge (a,p) = 0 := congrArg Prod.snd hp
  obtain ⟨c,hc⟩ := P.kernel a ha (p-z) (by rw [map_sub,ep,e,sub_self])
  rw [show p = z + c • P.one by rw [← hc,add_sub_cancel]] at gp ⊢
  rw [P.shift a ha,g,zero_add] at gp
  rw [gp,zero_smul,add_zero]

open Classical in
def pressure (a : A) := if ha : a ∈ P.U then (P.solvable ha).exists.choose else 0

theorem equation (ha : a ∈ P.U) : P.residual (a,P.pressure a) = 0 := by
  rw [pressure,dite_eq_left ha]
  exact (P.solvable ha).exists.choose_spec

theorem smooth (ha : a ∈ P.U) (p : E) : ContDiffAt ℝ ∞ P.residual (a,p) := by
  have lap : ContDiffAt ℝ ∞ (fun z : A × E => P.lap z.1) (a,p) :=
    (P.smoothLap a ha).comp (a,p) contDiffAt_fst
  exact ((lap.clm_apply contDiffAt_snd).sub
    ((P.smoothRhs a ha).comp (a,p) contDiffAt_fst)).prodMk (P.smoothGauge _ ha p)

theorem vertical (ha : a ∈ P.U) (p : E) {D : A × E →L[ℝ] Y × ℝ}
    (hd : HasFDerivAt P.residual D (a,p)) : Bijective (fun v => D (0,v)) := by
  let m := (ContinuousLinearMap.snd ℝ Y ℝ).comp (D.comp (ContinuousLinearMap.inr ℝ A E))
  have diff (v : E) : HasDerivAt (fun s : ℝ => P.residual (a,p+s • v)) (D (0,v)) 0 := by
    have dz : HasDerivAt (fun s : ℝ => (a,p+s • v)) (0,v) 0 := by
      simpa using (hasDerivAt_const (0:ℝ) a).prodMk
        (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
    exact (show HasFDerivAt P.residual D (a,p+(0:ℝ) • v) by simpa using hd).comp_hasDerivAt 0 dz
  have fst (v : E) : (D (0,v)).1 = P.lap a v := by
    have e := (diff v).fst
    change HasDerivAt (fun s : ℝ => P.lap a (p+s • v) - P.rhs a) _ 0 at e
    simp only [map_add,map_smul] at e
    apply e.unique
    simpa using ((((hasDerivAt_id' (0:ℝ)).smul_const (P.lap a v)).const_add
      (P.lap a p)).sub_const (P.rhs a))
  have hm : m P.one = 1 := by
    have e := (diff P.one).snd
    change HasDerivAt (fun s : ℝ => P.gauge (a,p+s • P.one)) (m P.one) 0 at e
    simp_rw [P.shift a ha] at e
    exact e.unique ((hasDerivAt_id' _).const_add _)
  have eq : (fun v => D (0,v)) = (P.lap a).prod m :=
    funext fun v => Prod.ext (fst v) rfl
  rw [eq]
  exact Kahler.SmoothBranch.normalized (P.onto a ha) (P.kernel a ha) (P.constants a ha) hm

variable [CompleteSpace A] [CompleteSpace E] [CompleteSpace Y]

theorem smooth_pressure (ha : a ∈ P.U) : ContDiffAt ℝ ∞ P.pressure a := by
  have h := P.smooth ha (P.pressure a)
  have d := (h.differentiableAt (by simp)).hasFDerivAt
  refine Kahler.SmoothBranch.implicit_smooth h d (P.vertical ha _ d) (P.equation ha) ?_
  filter_upwards [P.op.mem_nhds ha] with y hy
  exact fun p hp => (P.solvable hy).unique hp (P.equation hy)

end PoissonFamily
end PCF.ParabolicTheory
