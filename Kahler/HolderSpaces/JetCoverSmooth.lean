module

public import Kahler.SmoothJet
public import Kahler.HolderSpaces.JetCover
public import Kahler.ChartBiLip
import Mathlib.Tactic.NormNum

/-! # Representation of chartwise C³ scalar functions

The fixed background controls the distance used in the global little
Hölder field. The local fields use the coordinate norm on each compact
piece of the same partition.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Partition
open Little

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [MetricSpace X] [CompactSpace X]
  {a : ComplexCover ι κ X} (w : a.Partition)
  {β : ℝ} {f : X → ℝ}

/-- Assemble the ambient scalar field and the chart jets with matching values. -/
def ofChartBiLip (lip : ∀ i, ChartBiLip (a.e i)) (hb : 0 < β) (lt : β < 1)
    (hf : ∀ i, ContDiffOn ℝ 3 (f ∘ a.e i) (a.e i).source) : w.Strong β :=
  let twice : a.Twice f := fun i => (hf i).of_le (by norm_num)
  let p := ofLipschitz hb lt (lipschitz_of_chartBiLip lip f twice).choose_spec
  let u := fun i => Jet.ofContDiff hb lt (w.piece_compact i) (a.e i).open_source
    (w.piece_subset i) (hf i)
  ⟨(p,u),fun _ _ => rfl⟩

@[simp] theorem ev_ofChartBiLip (lip : ∀ i, ChartBiLip (a.e i)) (hb : 0 < β) (lt : β < 1)
    (hf : ∀ i, ContDiffOn ℝ 3 (f ∘ a.e i) (a.e i).source) (x : X) :
    ev x (w.inclusion β (w.ofChartBiLip lip hb lt hf)) = f x := rfl

variable [DecidableEq ι] {b : a.Potential} (base : b.BackgroundDistance)
  (hb : 0 < β) (lt : β < 1) (hf : ∀ i, ContDiffOn ℝ 3 (f ∘ a.e i) (a.e i).source)

/-- A chartwise C³ function belongs to the strong space for every exponent
strictly between zero and one, with the original background distance. -/
def ofContDiff : w.Strong β :=
  w.ofChartBiLip base.chartBiLip hb lt hf

@[simp] theorem ev_ofContDiff (x : X) :
    ev x (w.inclusion β (w.ofContDiff base hb lt hf)) = f x := rfl

theorem pieceJet_ofContDiff (i : κ) :
    w.pieceJet β i (w.ofContDiff base hb lt hf) =
      Jet.ofContDiff hb lt (w.piece_compact i) (a.e i).open_source (w.piece_subset i) (hf i) := rfl

end Kahler.ComplexCover.Partition
