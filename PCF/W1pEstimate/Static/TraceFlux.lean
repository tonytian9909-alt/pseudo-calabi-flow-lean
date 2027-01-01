module

public import Kahler.FluxContractions
public import PCF.W1pEstimate.Static.TracePotential
import Mathlib.Tactic.Ring

/-! # The three fluxes of the inverse trace test

With u = exp(H) T the test observable stays u throughout. Use the ordinary
cofactor on u and F, and the mixed cofactor on exp(H). Differentiating the
last scalar gives both the Hessian of H and the nonnegative gradient term.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Trace
open Kahler ScalarHessian MatrixCalculus
open scoped ComplexConjugate Topology Matrix.Norms.Operator RealInnerProductSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : NormalPair (Fin n) E) (p l : ℝ)

theorem weighted_real : ∀ᶠ z in 𝓝 s.x, conj (weighted s p l z) = weighted s p l z := by
  filter_upwards [real_exponent s p l, s.real_T] with z h t
  rw [weighted, map_mul, ← Complex.exp_conj, h, t]

theorem weighted_value : weighted s p l s.x = ((weightAt s p l * traceAt s : ℝ) : ℂ) := by
  rw [weighted, traceAt, weightAt, ← exponent_value, Complex.ofReal_mul,
    Complex.ofReal_exp, Complex.conj_eq_iff_re.mp (real_exponent s p l).self_of_nhds,
    Complex.conj_eq_iff_re.mp s.real_T.self_of_nhds]

theorem smooth_weighted : ContDiffAt ℝ 2 (weighted s p l) s.x :=
  (smooth_exponent s p l).cexp.mul s.smooth_T

theorem flux_u :
    RealFlux.Contractions s.X s.Y (cofactor s.g) (weighted s p l) (weighted s p l)
      s.x s.density (frame s p l).Δu (frame s p l).X :=
  s.contractions _ ((smooth_weighted s p l).differentiableAt (by norm_num)) (weighted_real s p l)

theorem flux_F :
    RealFlux.Contractions s.X s.Y (cofactor s.g) s.F (weighted s p l)
      s.x s.density (frame s p l).ΔF (frame s p l).J :=
  s.contractions _ (s.smooth_F.differentiableAt (by norm_num)) s.real_F

theorem wedge_exponent :
    Wedge.contract s.w (s.hess (exponent s p l)) = (frame s p l).wedgeH p l := by
  have h (i : Fin n) : s.hess (exponent s p l) i =
      -l * (s.a i - 1) + -p * s.hess s.F i := by
    rw [← s.hess_phi]
    exact diag_linear s.X s.Y (-l) (-p) (s.smooth_phi.of_le (by norm_num)) s.smooth_F i
  change _ = -l * Wedge.contract s.w (fun i => s.a i - 1) - p * Wedge.contract s.w (s.hess s.F)
  simp only [Wedge.contract, h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The two factors in the mixed flux carry precisely one exponential each. -/
theorem flux_exp :
    RealFlux.Contractions s.X s.Y (mixedCofactor s.g s.g₀)
      (fun y => Complex.exp (exponent s p l y)) (weighted s p l) s.x s.density
      (weightAt s p l * ((frame s p l).wedgeH p l + (frame s p l).A))
      (weightAt s p l * (frame s p l).Z) := by
  have smooth := smooth_exponent s p l
  have real := real_exponent s p l
  have de := smooth.differentiableAt (by norm_num)
  have h := s.mixed_contractions (weighted s p l) de.cexp (by
    filter_upwards [real] with z hz
    rw [← Complex.exp_conj, hz])
  have hd : Wedge.contract s.w (s.hess (fun y => Complex.exp (exponent s p l y))) =
      weightAt s p l * ((frame s p l).wedgeH p l + (frame s p l).A) := by
    rw [weightAt, ← exponent_value, ← wedge_exponent]
    exact lap_exp s.X s.Y (Wedge.weight s.w) smooth real
  have hg : Wedge.pair s.w (grad s.X s.Y (weighted s p l) s.x)
      (grad s.X s.Y (fun y => Complex.exp (exponent s p l y)) s.x) =
        weightAt s p l * (frame s p l).Z := by
    rw [weightAt, ← exponent_value]
    change _ = _ * Wedge.pair s.w (grad s.X s.Y (exponent s p l) s.x)
      (grad s.X s.Y (weighted s p l) s.x)
    simp only [Wedge.pair, Wedge.metric, grad_exp s.X s.Y de real, real_inner_smul_right,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, mul_left_comm]
  rw [hd, hg] at h
  exact h

end PCF.ContinuationEstimates.Static.Trace
