module

public import Kahler.RechartAut
public import Kahler.RechartPull
public import Kahler.RechartLength
import Kahler.CoverPartition

/-! # Transport of the two static cscK inputs in one fixed class

Only scalar perturbations of a common background have to descend.
This avoids claiming that every class represented by a finer atlas
has a local potential on every original chart.
-/
@[expose] public section
namespace Kahler
open MeasureTheory

variable {ι κ M J : Type*} [Fintype ι] [DecidableEq ι]

theorem ComplexCover.Rechart.metricPull_of_represents [TopologicalSpace M]
    {a : ComplexCover ι κ M} (r : a.Rechart J) {b u v : a.Potential}
    {u' v' : r.atlas.Potential} {φ ψ : M → ℝ}
    {σ : M → M} (hol : a.MapsHolomorphically σ)
    (p : b.Represents u φ) (q : b.Represents v ψ)
    (p' : (r.pull b).Represents u' φ) (q' : (r.pull b).Represents v' ψ)
    (pull : u.MetricPull v σ) : u'.MetricPull v' σ :=
  ((r.metricPull_iff hol).mpr pull).congr_zero
    (p'.zero_of_same (r.represents p)) (q'.zero_of_same (r.represents q))

variable [MetricSpace M] {a : ComplexCover ι κ M} {b : a.Potential}

namespace ComplexCover.Rechart
variable (r : a.Rechart J) {u v : a.Potential} {u' v' : r.atlas.Potential}
  {φ ψ : M → ℝ} [Fintype κ] [Fintype J] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [Nonempty M] (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- Compare the relative energy with two independently chosen endpoints. -/
theorem mabuchi_between (hb : b.Smooth)
    (p : b.Represents u φ) (q : b.Represents v ψ)
    (p' : (r.pull b).Represents u' φ) (q' : (r.pull b).Represents v' ψ) :
    u'.mabuchi ν v' (ψ - φ) = u.mabuchi ν v (ψ - φ) := by
  have reg := b.regularLogVolume_of_six (fun i => (hb i).of_le (by simp))
  have reg' := (r.pull b).regularLogVolume_of_six
    (fun i => (r.pull_smooth hb i).of_le (by simp))
  rw [← p'.mabuchi_cocycle r.atlas.cutoffs ν q' reg', ← p.mabuchi_cocycle a.cutoffs ν q reg,
    r.mabuchi_of_represents ν p p', r.mabuchi_of_represents ν q q']

end ComplexCover.Rechart

namespace External
variable [CompactSpace M]

def CscKUniquenessIn (b : a.Potential) : Prop :=
  ConnectedSpace M → b.Smooth → ∀ (u v : a.Potential) (φ ψ : M → ℝ),
    b.Represents u φ → b.Represents v ψ → a.SmoothScalar φ → a.SmoothScalar ψ →
    u.ConstantScalar → v.ConstantScalar →
    ∃ g : a.Aut₀, u.MetricPull v (fun x => g • x)

theorem CscKUniqueness.inClass (h : CscKUniqueness a) (b : a.Potential) :
    CscKUniquenessIn b :=
  fun conn hb u v φ ψ p q s t => h conn u v (ψ - φ) (hb.of_represents p s)
    (hb.of_represents q t) (p.diff q) (fun i => (t i).sub (s i))

theorem CscKUniquenessIn.rechart (h : CscKUniquenessIn b) (r : a.Rechart J) (hb : b.Smooth) :
    CscKUniquenessIn (r.pull b) := by
  intro conn _ u' v' φ ψ p' q' s t cu cv
  obtain ⟨u,p⟩ := (r.admissible_iff b).mp ⟨u',p'⟩
  obtain ⟨v,q⟩ := (r.admissible_iff b).mp ⟨v',q'⟩
  obtain ⟨g,pull⟩ := h conn hb u v φ ψ p q (r.smooth_iff.mp s) (r.smooth_iff.mp t)
    ((r.constantScalar_iff p p').mp cu) ((r.constantScalar_iff q q').mp cv)
  have hol := (a.aut₀_complex g).mapsHolomorphically (e := MulAction.toPerm g)
    (a.aut₀_complex g⁻¹)
  refine ⟨r.aut₀Equiv g,?_⟩
  simp only [r.aut₀Equiv_smul]
  exact r.metricPull_of_represents hol p q p' q' pull

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M]
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

def ChenTianMinimumIn (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] : Prop :=
  ConnectedSpace M → b.Smooth → ∀ (u v : a.Potential) (φ ψ : M → ℝ),
    b.Represents u φ → b.Represents v ψ → a.SmoothScalar φ → a.SmoothScalar ψ →
    u.ConstantScalar → 0 ≤ u.mabuchi ν v (ψ - φ)

omit [CompactSpace M] in
theorem ChenTianMinimum.inClass (h : ChenTianMinimum a ν) (b : a.Potential) :
    ChenTianMinimumIn b ν :=
  fun conn hb u v φ ψ p q s t cu => h conn u v (ψ - φ) (hb.of_represents p s)
    cu (p.diff q) (fun i => (t i).sub (s i))

theorem ChenTianMinimumIn.rechart [Fintype J] (h : ChenTianMinimumIn b ν)
    (r : a.Rechart J) (hb : b.Smooth) : ChenTianMinimumIn (r.pull b) ν := by
  intro conn _ u' v' φ ψ p' q' s t cu
  let := conn
  obtain ⟨u,p⟩ := (r.admissible_iff b).mp ⟨u',p'⟩
  obtain ⟨v,q⟩ := (r.admissible_iff b).mp ⟨v',q'⟩
  rw [r.mabuchi_between ν hb p q p' q']
  exact h conn hb u v φ ψ p q (r.smooth_iff.mp s) (r.smooth_iff.mp t)
    ((r.constantScalar_iff p p').mp cu)

end External

namespace ComplexCover.Rechart
open External
variable [CompactSpace M] (r : a.Rechart J)

/-- Descending uniqueness uses the inverse group isomorphism, so the
automorphism still acts on the same points in the same direction. -/
theorem cscKUniquenessIn_iff (hb : b.Smooth) :
    CscKUniquenessIn (r.pull b) ↔ CscKUniquenessIn b := by
  refine ⟨?_, fun h => h.rechart r hb⟩
  intro h conn _ u v φ ψ p q s t cu cv
  obtain ⟨g,pull⟩ := h conn (r.pull_smooth hb) _ _ _ _ (r.represents p) (r.represents q)
    (r.smooth s) (r.smooth t) ((r.constantScalar_iff p (r.represents p)).mpr cu)
    ((r.constantScalar_iff q (r.represents q)).mpr cv)
  have hol := (r.atlas.aut₀_complex g).mapsHolomorphically (e := MulAction.toPerm g)
    (r.atlas.aut₀_complex g⁻¹)
  refine ⟨r.aut₀Equiv.symm g,?_⟩
  simp only [r.aut₀Equiv_symm_smul]
  exact (r.metricPull_iff (r.mapsHolomorphically_iff.mp hol)).mp pull

variable [Fintype κ] [Fintype J] [MeasurableSpace M] [BorelSpace M]

theorem chenTianMinimumIn_iff (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (hb : b.Smooth) :
    ChenTianMinimumIn (r.pull b) ν ↔ ChenTianMinimumIn b ν := by
  refine ⟨?_, fun h => h.rechart r hb⟩
  intro h conn _ u v φ ψ p q s t cu
  rw [← r.mabuchi u v ν]
  exact h conn (r.pull_smooth hb) _ _ _ _ (r.represents p) (r.represents q)
    (r.smooth s) (r.smooth t) ((r.constantScalar_iff p (r.represents p)).mpr cu)

end ComplexCover.Rechart
end Kahler
