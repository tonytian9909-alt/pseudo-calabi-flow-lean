module

public import Kahler.LocalMACapacity
public import Kahler.ProjectedWedge
public import Kahler.ProjectionPSH
import Mathlib.Tactic.NormNum

/-! # Relative capacity of a projected high-energy set

The measure is fixed before choosing a level. All bounded PSH tests
are allowed, and the ambient domain need only contain the projection
of the support. Use the moving metric's determinant volume.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open InverseCapacity MeasureTheory Set LocalMixed
open scoped ContDiff ComplexOrder

variable {m : ℕ} {κ M : Type*} [MetricSpace M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [Fintype κ]
  {a : ComplexCover (Fin (m+1)) κ M} {χ : M → ℝ} {i : κ} {L τ : ℝ} {g : a.Potential}
  {D : Set M} {Ω : Set (Fin m → ℂ)} {MA : (Ω → ℝ) → Measure Ω}
local notation "f" => a.planeTest i χ
local notation "π₀" => a.planeProjection i

theorem Potential.projected_capacity (hm : 0 < m) (sm : a.SmoothScalar χ) (nn : ∀ x, 0 ≤ χ x)
    (op : IsOpen D) (supp : tsupport χ ⊆ D) (src : D ⊆ (a.e i).target) (hl : 0 ≤ L)
    (hess : ∀ x, ∀ j : ℕ, g.HessianUpperAt (fun y => -(χ y ^ j)) ((j:ℝ)*χ x^(j-1)*L) x)
    (ht : 0 < τ) (oo : IsOpen Ω) (inside : (π₀) '' tsupport χ ⊆ Ω)
    (ma : ∀ v, CapacityTest (psh Ω) v → IsLocalMA v (MA v)) :
    relativeCapacity (psh Ω) MA
      (Subtype.val ⁻¹' {y | τ/2 ≤ complexFiberEnergy (f) (m+1) y}) ≤
      ENNReal.ofReal (2 * (fiberConstant m * L^(m+1) * (g.volume MeasureTheory.volume).real D) / τ) := by
  obtain ⟨reg,comp,_⟩ := planeTest_regular sm supp src
  obtain ⟨smooth,pos,sub,_⟩ := complexFiberEnergy_properties reg comp
    (planeTest_nonneg nn) (m+1) (half_pos ht)
  have dom := supp.trans src
  have ck : IsCompact ((π₀) '' tsupport χ) := (isClosed_tsupport χ).isCompact.image_of_continuousOn
    ((a.planeProjection_continuousOn i).mono dom)
  refine relativeCapacity_of_smooth oo ma ht ck inside smooth
    (sub.trans (planeTest_projection sm dom)) pos ?_
  intro U ou hu _ v reg p bd
  have c : ContDiffOn ℝ 3 v U := (reg.of_le (by simp)).contDiffOn
  exact projected_wedge hm sm nn op supp src hl hess ou hu c
    ((continuousPSHOn_iff_gram ou (c.of_le (by norm_num))).mp p) bd

end Kahler.ComplexCover
