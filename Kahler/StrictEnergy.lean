module

public import Kahler.StrictEnergyLine
public import Kahler.FiberMixed
import Kahler.CoverSegment
import Kahler.EnergySegmentBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The smooth energy inequality on a bounded open set

The two potentials need only be strictly plurisubharmonic on the set.
A compactly supported variation allows the determinant Green identities
to be applied all along their affine segment.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open ComplexCoordinates ComplexHessian LocalMixed MeasureTheory Set
open scoped ComplexOrder ContDiff

variable {m : ℕ} {D : Set (Fin m → ℂ)} {u v f : (Fin m → ℂ) → ℝ}
local notation "E" => (Fin m → ℂ)

/-- Smooth pairings in exterior-power units, on a fixed open domain. -/
def smoothPairing (D : Set E) (u f : E → ℝ) : ℝ :=
  ∫ x in D, f x * topWedgeDensity (form u x)

theorem smoothPairing_eq (op : IsOpen D) (pu : ∀ x ∈ D, (form u x).PosSemidef)
    (f : E → ℝ) : smoothPairing D u f = wedgeFactor m * detPairing D u f := by
  rw [smoothPairing,detPairing,← integral_const_mul]
  apply setIntegral_congr_fun op.measurableSet
  intro x hx
  dsimp only
  rw [topWedgeDensity_eq (pu x hx),Fintype.card_fin,wedgeFactor,mul_left_comm]

private theorem path_pos (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (pu : ∀ x ∈ D, (form u x).PosDef) (pv : ∀ x ∈ D, (form v x).PosDef)
    (s : ℝ) (hs : s ∈ Icc 0 1) (x : E) (hx : x ∈ D) :
    (form (affinePath u (v-u) s) x).PosDef := by
  have eq : affinePath u (v-u) s = fun y => (1-s) * u y + s * v y := by
    ext y
    simp only [affinePath,Pi.sub_apply]
    ring
  rw [eq,form,gram_real_linear X Y (1-s) s
      (contDiff_ofReal (hu.of_le (by simp)).contDiffAt)
      (contDiff_ofReal (hv.of_le (by simp)).contDiffAt)]
  rcases hs.2.eq_or_lt with e | lt
  · rw [e,sub_self,zero_smul,zero_add,one_smul]
    exact pv x hx
  exact ((pu x hx).smul (sub_pos.mpr lt)).add_posSemidef ((pv x hx).posSemidef.smul hs.1)

private theorem strict_det_bounds (op : IsOpen D) (bd : Bornology.IsBounded D)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (pu : ∀ x ∈ D, (form u x).PosDef) (pv : ∀ x ∈ D, (form v x).PosDef)
    (ord : ∀ x ∈ D, u x ≤ v x) (sub : tsupport (v-u) ⊆ D) :
    0 ≤ detPairing D v v - detPairing D u u ∧
      detPairing D v v - detPairing D u u ≤ ((m:ℝ)+1) * (detPairing D u v - detPairing D u u) := by
  let w := v-u
  let P := affinePath u w
  let a := (m:ℝ)+1
  let G (s : ℝ) := -detPairing D (P s) (P s)
  let d (s : ℝ) := -(a * detPairing D (P s) w)
  let dd (s : ℝ) := -(a * (∫ x in D, w x * densityVariation (P s) w x))
  have hw : ContDiff ℝ ∞ w := hv.sub hu
  have pos := path_pos hu hv pu pv
  have fst (s) (hs : s ∈ Icc 0 1) : HasDerivAt G (d s) s := by
    simpa only [Fintype.card_fin] using!
      (selfPairing_hasDerivAt op bd hu hw sub (pos s hs)).neg
  have snd (s) (hs : s ∈ Ioo 0 1) : HasDerivAt d (dd s) s ∧ 0 ≤ dd s := by
    obtain ⟨d',nn⟩ := speedPairing_hasDerivAt op bd hu hw sub (pos s (Ioo_subset_Icc_self hs))
    exact ⟨(d'.const_mul a).neg,neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (by unfold a; positivity) nn)⟩
  have dec (s) (hs : s ∈ Ioo 0 1) : d s ≤ 0 := by
    apply neg_nonpos.mpr
    refine mul_nonneg (by unfold a; positivity) (setIntegral_nonneg op.measurableSet ?_)
    intro x hx
    exact mul_nonneg (sub_nonneg.mpr (ord x hx))
      (Complex.pos_iff.mp (pos s (Ioo_subset_Icc_self hs) x hx).det_pos).1.le
  have bound := EnergySegment.bounds (G := G) (dG := d) (ddG := dd)
    (D := a * detPairing D (P 0) w)
    (fun s hs => (fst s hs).continuousAt.continuousWithinAt)
    (fst 0 (left_mem_Icc.mpr zero_le_one)).hasDerivWithinAt
    (fun s hs => fst s (Ioo_subset_Icc_self hs)) (fun s hs => (snd s hs).1)
    dec (fun s hs => (snd s hs).2)
  have p0 : P 0 = u := by ext x; simp [P,affinePath]
  have p1 : P 1 = v := by ext x; simp [P,w,affinePath]
  have diff : detPairing D u w = detPairing D u v - detPairing D u u := by
    simp only [detPairing,w,Pi.sub_apply,sub_mul]
    exact integral_sub (integrableOn_detPairing bd hu hv.continuous)
      (integrableOn_detPairing bd hu hu.continuous)
  simpa only [G,p0,p1,diff,neg_sub_neg,a] using bound

/-- Tian–Zheng, Claim 5.17 for smooth strictly PSH potentials coinciding
outside a compact subset. Neither potential must be negative. -/
theorem strict_energy_bounds (op : IsOpen D) (bd : Bornology.IsBounded D)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (pu : ∀ x ∈ D, (form u x).PosDef) (pv : ∀ x ∈ D, (form v x).PosDef)
    (ord : ∀ x ∈ D, u x ≤ v x) (sub : tsupport (v-u) ⊆ D) :
    0 ≤ smoothPairing D v v - smoothPairing D u u ∧
      smoothPairing D v v - smoothPairing D u u ≤
        ((m:ℝ)+1) * (smoothPairing D u v - smoothPairing D u u) := by
  obtain ⟨lo,hi⟩ := strict_det_bounds op bd hu hv pu pv ord sub
  simp only [smoothPairing_eq op (fun x hx => (pu x hx).posSemidef),
    smoothPairing_eq op (fun x hx => (pv x hx).posSemidef),← mul_sub]
  rw [mul_left_comm ((m:ℝ)+1)]
  exact ⟨mul_nonneg (wedgeFactor_pos m).le lo,
    mul_le_mul_of_nonneg_left hi (wedgeFactor_pos m).le⟩

open Filter
open scoped Topology Classical

/-- The smooth representatives may differ outside the domain.
Only the closure of the interior disagreement set matters. -/
theorem strict_energy_bounds_of_local (op : IsOpen D) (bd : Bornology.IsBounded D)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (pu : ∀ x ∈ D, (form u x).PosDef) (pv : ∀ x ∈ D, (form v x).PosDef)
    (ord : ∀ x ∈ D, u x ≤ v x) (sub : closure {x ∈ D | u x ≠ v x} ⊆ D) :
    0 ≤ smoothPairing D v v - smoothPairing D u u ∧
      smoothPairing D v v - smoothPairing D u u ≤
        ((m:ℝ)+1) * (smoothPairing D u v - smoothPairing D u u) := by
  let V := D.piecewise v u
  have inside (x) (hx : x ∈ D) : V =ᶠ[𝓝 x] v := by
    filter_upwards [op.mem_nhds hx] with y hy
    simp only [V,piecewise,ite_eq_left hy]
  have support : tsupport (V-u) ⊆ D := by
    refine (closure_mono ?_).trans sub
    intro x hx
    by_cases mem : x ∈ D
    · exact ⟨mem,fun h => hx (by simp [V,mem,h])⟩
    exact False.elim (hx (by simp [V,mem]))
  have smooth : ContDiff ℝ ∞ V := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ D
    · exact hv.contDiffAt.congr_of_eventuallyEq (inside x hx)
    apply hu.contDiffAt.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@support x) hx)] with y hy
    exact sub_eq_zero.mp hy
  have eq (x) (hx : x ∈ D) : form V x = form v x := by
    apply gram_congr
    exact (inside x hx).mono fun _ hy => congrArg Complex.ofReal hy
  have pos (x) (hx : x ∈ D) : (form V x).PosDef := by rw [eq x hx]; exact pv x hx
  have first : smoothPairing D V V = smoothPairing D v v := by
    apply setIntegral_congr_fun op.measurableSet
    intro x hx
    dsimp only
    rw [eq x hx,(inside x hx).eq_of_nhds]
  have second : smoothPairing D u V = smoothPairing D u v :=
    setIntegral_congr_fun op.measurableSet fun x hx =>
      congrArg (· * topWedgeDensity (form u x)) (inside x hx).eq_of_nhds
  rw [← first,← second]
  exact strict_energy_bounds op bd hu smooth pu pos
    (fun x hx => (ord x hx).trans_eq (inside x hx).eq_of_nhds.symm) support

end Kahler.InverseCapacity
