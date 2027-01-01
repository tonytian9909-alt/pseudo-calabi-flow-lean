module

public import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel

/-!
# The pressure formulation at one time

Cheng–Tian (1.3)–(1.4), Tian–Zheng (arXiv:2610.34340v1) (2.5) and
Tian–Zheng (arXiv:2612.44063v1) (6.1)–(6.4). No torus action is required.
The domain can consist of smooth functions. We only need additivity of Δ
and of the mean, and we allow them to take values in different spaces.
-/

@[expose] public section

namespace PCF

variable {E G : Type*} [AddCommGroup E] [AddCommGroup G]

/-- F is the log volume ratio and P the pressure. Use c = 0 for (1.4)
or the spatially constant mean of F for the energy normalization (2.5). -/
def velocity (F P c : E) : E := F + P - c

theorem mean_velocity_eq_zero (mean : E →+ G) {F P c : E}
    (hP : mean P = 0) (hc : mean c = mean F) :
    mean (velocity F P c) = 0 := by
  rw [velocity, map_sub, map_add, hP, hc, add_zero, sub_self]

/-- The pressure equation and the Ricci trace identity give (6.4) for
any normalization term in the kernel of the spatial Laplacian. -/
theorem laplace_velocity (Δ : E →+ G) {F P c : E} {R Rbar trRic : G}
    (hRicci : R = trRic - Δ F) (hP : Δ P = Rbar - trRic) (hc : Δ c = 0) :
    Δ (velocity F P c) = Rbar - R := by
  rw [velocity, map_sub, map_add, hc, hP, hRicci]
  abel

end PCF
