module

public import Kahler.TimeDerivative

/-! # A potential with prescribed value at a reference time

Retain the local spatial potential b at t. For other times lift the
increment of a scalar trajectory, absorbing an arbitrary constant in the
velocity. The corrections have no spatial gradient.
-/
@[expose] public section
noncomputable section
namespace Kahler.TimeLift

variable {E : Type*}
  {b : E → ℂ} {f : ℝ → E → ℝ} {t c d : ℝ} {x : E} {n : WithTop ℕ∞}

def lift (b : E → ℂ) (f : ℝ → E → ℝ) (t c r : ℝ) (y : E) :=
  b y + ((f r y - f t y - (r-t)*c : ℝ) : ℂ)

theorem value (b : E → ℂ) (f : ℝ → E → ℝ) (t c : ℝ) : lift b f t c t = b := by
  funext y
  simp [lift]

theorem smooth [NormedAddCommGroup E] [NormedSpace ℝ E] (hb : ContDiffAt ℝ n b x) (hf : ContDiffAt ℝ n (Function.uncurry f) (t,x))
    (c : ℝ) : ContDiffAt ℝ n (Function.uncurry (lift b f t c)) (t,x) := by
  have he : ContDiffAt ℝ n (fun z : ℝ × E => (t,z.2)) (t,x) :=
    contDiffAt_const.prodMk contDiffAt_snd
  have h₀ := hf.comp (t,x) he
  have h₁ : ContDiffAt ℝ n (fun z : ℝ × E => (z.1-t)*c) (t,x) :=
    (contDiffAt_fst.sub contDiffAt_const).mul contDiffAt_const
  exact (hb.comp (t,x) contDiffAt_snd).add
    (Complex.ofRealCLM.contDiff.contDiffAt.comp (t,x) ((hf.sub h₀).sub h₁))

theorem velocity (b : E → ℂ) (hf : HasDerivAt (fun r => f r x) (d+c) t) :
    HasDerivAt (fun r => lift b f t c r x) (d:ℂ) t := by
  have h := (hf.sub_const (f t x)).sub (((hasDerivAt_id' t).sub_const t).mul_const c)
  rw [one_mul, add_sub_cancel_right] at h
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h).const_add (b x)

end Kahler.TimeLift
