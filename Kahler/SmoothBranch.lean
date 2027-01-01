module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Smooth branches and the scalar normalization of an elliptic inverse -/
@[expose] public section
namespace Kahler.SmoothBranch
open Filter Function
open scoped Topology ContDiff

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An operator onto the projected range has a one-dimensional kernel.
Fixing a scalar functional transverse to it restores bijectivity. -/
theorem normalized {A : E →L[ℝ] F} {m : E →L[ℝ] ℝ} {e : E}
    (onto : Surjective A) (kernel : ∀ x, A x = 0 → ∃ c : ℝ, x = c • e)
    (he : A e = 0) (hm : m e = 1) : Bijective (A.prod m) := by
  constructor
  · intro x y eq
    have a : A x = A y := congrArg Prod.fst eq
    have b : m x = m y := congrArg Prod.snd eq
    obtain ⟨c,hc⟩ := kernel (x-y) (by rw [map_sub, a, sub_self])
    have d := congrArg m hc
    simp only [map_sub,b,sub_self,map_smul,hm,smul_eq_mul,mul_one] at d
    rw [← d, zero_smul] at hc
    exact sub_eq_zero.mp hc
  · rintro ⟨f,r⟩
    obtain ⟨x,hx⟩ := onto f
    refine ⟨x + (r-m x) • e, Prod.ext ?_ ?_⟩
    · change A _ = f
      rw [map_add,map_smul,he,smul_zero,add_zero,hx]
    · change m _ = r
      rw [map_add,map_smul,hm,smul_eq_mul,mul_one,add_sub_cancel]

theorem triangular (D : X × E →L[ℝ] F)
    (inv : Bijective (fun y : E => D (0,y))) :
    Bijective ((ContinuousLinearMap.fst ℝ X E).prod D) := by
  constructor
  · rintro ⟨x,y⟩ ⟨z,w⟩ e
    obtain rfl : x = z := congrArg Prod.fst e
    have eq : D (x,y) = D (x,w) := congrArg Prod.snd e
    have add (v : E) : D (x,v) = D (x,0) + D (0,v) := by rw [← map_add]; simp
    rw [add y, add w] at eq
    rw [inv.1 (add_left_cancel eq)]
  · rintro ⟨x,f⟩
    obtain ⟨y,hy⟩ := inv.2 (f-D (x,0))
    change D (0,y) = f - D (x,0) at hy
    refine ⟨(x,y),Prod.ext rfl ?_⟩
    change D (x,y) = f
    rw [show (x,y) = ((0,y) : X × E) + (x,0) by simp,map_add,hy,sub_add_cancel]

variable [CompleteSpace E] [CompleteSpace F]

/-- The inverse function theorem with a smooth family of right hand
sides. Only bijectivity of the derivative must be verified. -/
theorem lift {A : E → F} {D : E →L[ℝ] F} {a : E} {data : X → F} {x : X}
    (smooth : ContDiffAt ℝ ∞ A a) (d : HasFDerivAt A D a)
    (inv : Bijective D) (at0 : A a = data x) (hs : ContDiffAt ℝ ∞ data x) :
    ∃ p : X → E, p x = a ∧ ContDiffAt ℝ ∞ p x ∧ ∀ᶠ y in 𝓝 x, A (p y) = data y := by
  let e := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr inv.1)
    (LinearMap.range_eq_top.mpr inv.2)
  have de : HasFDerivAt A (e : E →L[ℝ] F) a := d
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let f := smooth.localInverse de hn
  refine ⟨f ∘ data, ?_, ?_, ?_⟩
  · rw [comp_apply, ← at0]
    exact smooth.localInverse_apply_image de hn
  · exact ContDiffAt.comp x (g := f) (by rw [← at0]; exact smooth.to_localInverse de hn) hs
  · have h : Tendsto data (𝓝 x) (𝓝 (A a)) := at0.symm ▸ hs.continuousAt.tendsto
    exact h.eventually (smooth.hasStrictFDerivAt de hn).eventually_right_inverse

/-- Local smoothness of a uniquely specified solution, with no continuity
assumption on the solution map itself. -/
theorem implicit_smooth [CompleteSpace X] {R : X × E → F} {D : X × E →L[ℝ] F}
    {x : X} {P : X → E} (smooth : ContDiffAt ℝ ∞ R (x,P x))
    (d : HasFDerivAt R D (x,P x)) (inv : Bijective (fun v : E => D (0,v)))
    (zero : R (x,P x) = 0) (unique : ∀ᶠ y in 𝓝 x, ∀ p, R (y,p) = 0 → p = P y) :
    ContDiffAt ℝ ∞ P x := by
  let A (z : X × E) := (z.1,R z)
  let data (y : X) : X × F := (y,0)
  have eq : A (x,P x) = data x := Prod.ext rfl zero
  obtain ⟨p,_,dp,right⟩ := lift (contDiffAt_fst.prodMk smooth)
    (hasFDerivAt_fst.prodMk d) (triangular _ inv) eq (contDiffAt_id.prodMk contDiffAt_const)
  apply dp.snd.congr_of_eventuallyEq
  filter_upwards [right,unique] with y hy hu
  have e : (p y).1 = y := congrArg Prod.fst hy
  have z : R (p y) = 0 := congrArg Prod.snd hy
  have eq : (y,(p y).2) = p y := Prod.ext e.symm rfl
  exact (hu _ (by rw [eq]; exact z)).symm

end Kahler.SmoothBranch
