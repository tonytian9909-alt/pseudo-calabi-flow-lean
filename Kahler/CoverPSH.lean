module

public import Kahler.Pluripotential.Plurisubharmonic
public import Kahler.UpperEnvelope
public import Kahler.CoverAlpha
import Kahler.GramLinear

/-! # Continuous plurisubharmonic potentials on a complex cover

A scalar function is tested by adding the local primitive in each chart.
The upper-test characterization proves independence of this choice.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set Filter ComplexCoordinates ComplexHessian
open PotentialChart (complexify)
open scoped Topology ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential}
  {θ : κ → (ι → ℂ) → Matrix ι ι ℂ} {u f : M → ℝ}

def ContinuousPSH (b : a.Potential) (u : M → ℝ) : Prop :=
  ∀ i, ContinuousPSHOn (a.e i).source (b.v i + u ∘ a.e i)

theorem ContinuousPSH.continuous (p : b.ContinuousPSH u) : Continuous u := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply ((a.e _).continuousAt_iff_continuousAt_comp_right (a.mem x)).mpr
  have d := ((p (a.index x)).cont.sub (b.smooth _).continuousOn).continuousAt
    ((a.e _).open_source.mem_nhds (a.point_mem x))
  rw [add_sub_cancel_left] at d
  exact d

theorem continuousPSH_iff_of_metric
    (eq : ∀ i y, y ∈ (a.e i).source → b.metric i y = θ i y) :
    b.ContinuousPSH u ↔ Continuous u ∧ a.UpperTest θ u := by
  constructor
  · refine fun p => ⟨p.continuous,?_⟩
    intro i y hy g dg val dom
    have d := ((b.smooth i).contDiffAt ((a.e i).open_source.mem_nhds hy)).of_le
      (show (2 : WithTop ℕ∞) ≤ 4 by decide)
    have test := (p i).levi (a.e i).open_source y hy (b.v i + g) (d.add dg)
      (by simp only [Pi.add_apply,val,Function.comp_apply])
      (dom.mono fun _ h => add_le_add le_rfl h)
    have e : complexify (b.v i + g) = complexify (b.v i) + complexify g :=
      funext fun _ => Complex.ofReal_add _ _
    rw [e,gram_add X Y (contDiff_ofReal d) (contDiff_ofReal dg)] at test
    rw [← eq i y hy]
    exact test
  · rintro ⟨cu,p⟩ i
    apply LeviUpperTest.psh _ (a.e i).open_source
      ((b.smooth i).continuousOn.add (cu.comp_continuousOn (a.e i).continuousOn))
    intro y hy g dg val dom
    have d := ((b.smooth i).contDiffAt ((a.e i).open_source.mem_nhds hy)).of_le
      (show (2 : WithTop ℕ∞) ≤ 4 by decide)
    have test := p i y hy (g - b.v i) (dg.sub d)
      (by simp only [Pi.sub_apply,val,Pi.add_apply,Function.comp_apply,add_sub_cancel_left])
      (dom.mono fun _ h => le_sub_iff_add_le.mpr (by rw [add_comm]; exact h))
    have e : complexify (g - b.v i) = complexify g - complexify (b.v i) :=
      funext fun _ => Complex.ofReal_sub _ _
    rw [e,gram_sub X Y (contDiff_ofReal dg) (contDiff_ofReal d),← eq i y hy] at test
    change (gram X Y (complexify (b.v i)) y + (_ - _)).PosSemidef at test
    rwa [add_comm,sub_add_cancel] at test

theorem continuousPSH_iff : b.ContinuousPSH u ↔ Continuous u ∧ a.UpperTest b.metric u :=
  continuousPSH_iff_of_metric (fun _ _ _ => rfl)

theorem ContinuousPSH.upperTest (p : b.ContinuousPSH u) : a.UpperTest b.metric u :=
  (continuousPSH_iff.mp p).2

theorem Represents.continuousPSH {v : a.Potential} (h : b.Represents v u) :
    b.ContinuousPSH u :=
  continuousPSH_iff.mpr ⟨a.continuous_test h.twice,h.upperTest⟩

theorem envelope_iff_of_metric
    (eq : ∀ i y, y ∈ (a.e i).source → b.metric i y = θ i y) :
    a.IsUpperEnvelope θ f u ↔ IsGreatest {g | b.ContinuousPSH g ∧ g ≤ f} u := by
  simp only [IsUpperEnvelope, continuousPSH_iff_of_metric eq, and_assoc]

end Kahler.ComplexCover.Potential
