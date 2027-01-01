module

public import Kahler.LocalFormEnergy
public import Kahler.PathDistance.LocalUnitD1
public import Kahler.PathDistance.MabuchiInfimum

/-! # Mabuchi distance on a locally Kähler background

A change to the atlas of local primitives preserves every smooth competitor,
including the condition of staying in a prescribed set of potentials.
On the original background, zero-energy endpoints have equal ambient and
intrinsic L² distances. We keep the factor √V explicit when passing from
the probability convention to the full top exterior power.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Form
open MeasureTheory Set
open scoped Pointwise

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace M]

section
variable [TopologicalSpace M] {a : ComplexCover ι κ M} (G : a.Form)

/-- Full top-power analogue of the constrained probability distance. -/
def distanceTopL2Within (S : Set (M → ℝ)) (f g : M → ℝ) :=
  sInf {r | ∃ φ, G.SmoothPath φ ∧ (∀ t, φ t ∈ S) ∧ φ 0 = f ∧ φ 1 = g ∧ G.lengthTopL2 φ = r}

omit [Fintype κ] in
theorem distanceTopL2Within_univ (f g : M → ℝ) :
    G.distanceTopL2Within univ f g = G.distanceTopL2 f g := by
  simp [distanceTopL2Within,distanceTopL2]

namespace LocallyKahler
variable [CompactSpace M] [BorelSpace M] {G : a.Form} (h : G.LocallyKahler)
  {φ : ℝ → M → ℝ}
local notation "B" => Form.metric h.potential

theorem lengthL2_eq (p : G.SmoothPath φ) : (B).lengthL2 φ = G.lengthL2 φ :=
  intervalIntegral.integral_congr fun t _ => congrArg Real.sqrt (h.meanAt_eq (p.smoothPotential t) _)

theorem lengthTopL2_eq (p : G.SmoothPath φ) : (B).lengthTopL2 φ = G.lengthTopL2 φ := by
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [h.perturbedVolume_eq (p.smoothPotential t)]

theorem lengthsL2Within_eq (S : Set (M → ℝ)) (f g : M → ℝ) :
    (B).lengthsL2Within S f g = G.lengthsL2Within S f g := by
  ext r
  unfold lengthsL2Within
  simp only [mem_ofPred_eq,h.smoothPath_iff]
  exact exists_congr fun φ => and_congr_right fun p => by rw [h.lengthL2_eq p]

theorem distanceL2Within_eq (S : Set (M → ℝ)) (f g : M → ℝ) :
    (B).distanceL2Within S f g = G.distanceL2Within S f g :=
  congrArg sInf (h.lengthsL2Within_eq S f g)

theorem distanceL2_eq (f g : M → ℝ) : (B).distanceL2 f g = G.distanceL2 f g :=
  h.distanceL2Within_eq univ f g

theorem distanceTopL2Within_eq (S : Set (M → ℝ)) (f g : M → ℝ) :
    (B).distanceTopL2Within S f g = G.distanceTopL2Within S f g := by
  apply congrArg sInf
  ext r
  simp only [mem_ofPred_eq,h.smoothPath_iff]
  exact exists_congr fun φ => and_congr_right fun p => by rw [h.lengthTopL2_eq p]

theorem distanceTopL2_eq (f g : M → ℝ) : (B).distanceTopL2 f g = G.distanceTopL2 f g := by
  simpa only [distanceTopL2Within_univ] using h.distanceTopL2Within_eq univ f g

end LocallyKahler
end

namespace LocallyKahler
variable [MetricSpace M] [CompactSpace M] [BorelSpace M] [Nonempty M]
  {a : ComplexCover ι κ M} {G : a.Form} (h : G.LocallyKahler) {f g : M → ℝ}
local notation "μ" => (MeasureTheory.volume : Measure (ι → ℂ))

include h

theorem lengthTopL2_eq_sqrt_mul {φ : ℝ → M → ℝ} (p : G.SmoothPath φ) :
    G.lengthTopL2 φ = Real.sqrt G.topMass * G.lengthL2 φ := by
  rw [← h.lengthTopL2_eq p,← h.lengthL2_eq p,h.topMass_eq]
  exact (h.smoothPath_iff.mpr p).lengthTopL2_eq μ

theorem distanceTopL2Within_eq_sqrt_mul (S : Set (M → ℝ)) (f g : M → ℝ) :
    G.distanceTopL2Within S f g = Real.sqrt G.topMass * G.distanceL2Within S f g := by
  change _ = Real.sqrt G.topMass • sInf (G.lengthsL2Within S f g)
  rw [← Real.sInf_smul_of_nonneg (Real.sqrt_nonneg _)]
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨φ,p,mem,start,finish,rfl⟩
    exact mem_smul_set.mpr ⟨_,⟨φ,p,mem,start,finish,rfl⟩,(h.lengthTopL2_eq_sqrt_mul p).symm⟩
  · rintro ⟨_,⟨φ,p,mem,start,finish,rfl⟩,rfl⟩
    exact ⟨φ,p,mem,start,finish,h.lengthTopL2_eq_sqrt_mul p⟩

theorem distanceTopL2_eq_sqrt_mul (f g : M → ℝ) :
    G.distanceTopL2 f g = Real.sqrt G.topMass * G.distanceL2 f g := by
  rw [← distanceTopL2Within_univ,h.distanceTopL2Within_eq_sqrt_mul]
  rfl

section
variable (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem lengthsL2Within_eq_chains (hf : f ∈ G.energySlice) :
    G.lengthsL2Within G.energySlice f g = {r | Chain (h.potential.mabuchiEdge ν) f g r} := by
  rw [← h.lengthsL2Within_eq,← h.energySlice_eq]
  exact h.potential.lengthsL2Within_eq ν h.smooth (h.energySlice_eq.symm ▸ hf)

theorem distanceL2Within_eq_mabuchiDistance (hf : f ∈ G.energySlice) :
    G.distanceL2Within G.energySlice f g = h.potential.mabuchiDistance ν f g :=
  congrArg sInf (h.lengthsL2Within_eq_chains ν hf)

theorem distanceL2_eq_mabuchiDistance (hf : f ∈ G.energySlice) (hg : g ∈ G.energySlice) :
    G.distanceL2 f g = h.potential.mabuchiDistance ν f g := by
  rw [← h.distanceL2_eq]
  rw [← h.energySlice_eq] at hf hg
  exact h.potential.distanceL2_eq_mabuchiDistance ν h.smooth hf hg

theorem distanceTopL2_eq_mabuchiDistance (hf : f ∈ G.energySlice) (hg : g ∈ G.energySlice) :
    G.distanceTopL2 f g = Real.sqrt G.topMass * h.potential.mabuchiDistance ν f g := by
  rw [h.distanceTopL2_eq_sqrt_mul,h.distanceL2_eq_mabuchiDistance ν hf hg]

end

/-- Imposing zero energy throughout the path does not increase the infimum. -/
theorem distanceL2Within_energySlice (hf : f ∈ G.energySlice) (hg : g ∈ G.energySlice) :
    G.distanceL2Within G.energySlice f g = G.distanceL2 f g :=
  (h.distanceL2Within_eq_mabuchiDistance μ hf).trans (h.distanceL2_eq_mabuchiDistance μ hf hg).symm

theorem distanceTopL2Within_energySlice (hf : f ∈ G.energySlice) (hg : g ∈ G.energySlice) :
    G.distanceTopL2Within G.energySlice f g = G.distanceTopL2 f g := by
  rw [h.distanceTopL2Within_eq_sqrt_mul,h.distanceL2Within_energySlice hf hg,
    h.distanceTopL2_eq_sqrt_mul]

/-- Both lengths use probability volume. The endpoints need no normalization. -/
theorem distanceL1_le_distanceL2 (hf : G.smoothPotential 1 f) (hg : G.smoothPotential 1 g) :
    G.distanceL1 f g ≤ G.distanceL2 f g := by
  rw [← h.distanceL1_eq,← h.distanceL2_eq]
  exact h.potential.distanceL1_le_distanceL2 (h.smoothPotential_iff.mpr hf)
    (h.smoothPotential_iff.mpr hg)

/-- Darvas's probability distance versus Chen–Zheng's full-volume distance. -/
theorem sqrt_mul_distanceL1_le_distanceTopL2 (hf : G.smoothPotential 1 f)
    (hg : G.smoothPotential 1 g) :
    Real.sqrt G.topMass * G.distanceL1 f g ≤ G.distanceTopL2 f g := by
  rw [h.distanceTopL2_eq_sqrt_mul]
  exact mul_le_mul_of_nonneg_left (h.distanceL1_le_distanceL2 hf hg) (Real.sqrt_nonneg _)

theorem distanceTopL2_eq_distanceL2_of_unit (mass : G.topMass = 1) (f g : M → ℝ) :
    G.distanceTopL2 f g = G.distanceL2 f g := by
  rw [h.distanceTopL2_eq_sqrt_mul,mass,Real.sqrt_one,one_mul]

theorem distanceL1_le_distanceTopL2_of_unit (mass : G.topMass = 1)
    (hf : G.smoothPotential 1 f) (hg : G.smoothPotential 1 g) :
    G.distanceL1 f g ≤ G.distanceTopL2 f g := by
  rw [h.distanceTopL2_eq_distanceL2_of_unit mass]
  exact h.distanceL1_le_distanceL2 hf hg

end LocallyKahler
end Kahler.ComplexCover.Form
