module

public import Kahler.QuadraticMass
public import Kahler.CompactEnergy

/-! # Tian–Zheng Claim 5.17 on an arbitrary Euclidean ball

The barrier is negative, vanishes at the boundary and has finite total
mass. For each L a single bound applies to both potentials and all
truncations. The two limits have independent approximation parameters.
-/
@[expose] public section
namespace Kahler.InverseCapacity

variable {m : ℕ}

theorem quadratic_energy_comparison (bt : LocalBedfordTaylor m) (weighted : WeightedBedfordTaylor m)
    (q : Fin m → ℂ) {R : ℝ} (hr : 0 < R) {MA} (ma : LocalOperator (quadraticDomain q R) MA)
    (cmp : SublevelComparison (psh (quadraticDomain q R)) MA) :
    EnergyComparisonOn (quadraticDomain q R) MA (quadraticBarrier q R) := by
  have op := (hyperconvex_quadraticDomain q hr).isOpen
  have localCmp := compact_energy_comparison bt weighted op ma
  obtain ⟨p,cont,neg⟩ := quadraticBarrier_spec q R
  intro u v pu pv L hl low ord hi
  obtain ⟨M,bound⟩ := quadratic_mass_bound q hr ma cmp hl
  exact localCmp.of_barrier bt op ma (p.smul hl.le) (cont.const_smul L)
    (fun x => mul_neg_of_pos_of_neg hl (neg x)) (quadraticBarrier_boundary q hl)
    (M := M) (fun w pw hw => bound w pw (by rwa [mul_smul])) pu pv low ord hi

end Kahler.InverseCapacity
