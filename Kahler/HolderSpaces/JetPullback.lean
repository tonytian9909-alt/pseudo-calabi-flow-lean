module

public import Kahler.TranslationSmooth
public import Kahler.HolderSpaces.JetFamilyComp
public import Kahler.HolderSpaces.LittlePullback
import Mathlib.Tactic.Choose

/-! # Joint continuity of the pullback of chart jets

Choose an interior target piece separately at each point. In particular,
the image of a source piece need not be contained in a single chart.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Partition
open Set Little Filter
open scoped Topology NNReal ContDiff

variable {I κ X P : Type*} [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {a : ComplexCover I κ X}
  (w : a.Partition) {β : ℝ} (hb : 0 < β) (lt : β < 1)
  {σ : P → X → X} (ct : Continuous (fun p : P × X => σ p.1 p.2)) (sm : a.SmoothAction σ)
  {u : P → w.Strong β} (hu : Continuous u)
local notation "W" => (I → ℂ)

include ct sm hu hb lt

theorem pull_jet (i : κ) (b : P) (z : W) (hz : z ∈ (a.e i).source) :
    JetFamilyAt β (fun p y => ev (σ p (a.e i y)) (w.inclusion β (u p))) b z := by
  obtain ⟨j,y,hy,e⟩ := w.piece_interior_cover (σ b (a.e i z))
  let g := fun p x => (a.e j).symm (σ p (a.e i x))
  have src := w.piece_subset j (interior_subset hy)
  have tgt : σ b (a.e i z) ∈ (a.e j).target := e ▸ (a.e j).map_source src
  have h : g b z ∈ interior (w.piece j) := by
    rwa [show g b z = y from (congrArg (a.e j).symm e.symm).trans ((a.e j).left_inv src)]
  let f := fun p x => ev (a.e j x) (w.inclusion β (u p))
  have reg : JetFamilyAt β f b (g b z) :=
    JetFamilyAt.of_jet ((w.pieceJet β j).continuous.comp hu) (fun p => w.ev_pieceJet (u p) j) h
  have hg : ContDiffAt ℝ 3 (Function.uncurry g) (b,z) :=
    (sm b i j z hz tgt).of_le (by simp)
  apply (reg.comp_smooth hb lt hg).congr
  have c : ContinuousAt (fun p : P × W => σ p.1 (a.e i p.2)) (b,z) :=
    ct.continuousAt.comp (f := fun p : P × W => (p.1,a.e i p.2))
      (continuousAt_fst.prodMk_nhds ((a.e i).continuousAt hz |>.comp continuousAt_snd))
  filter_upwards [c.eventually ((a.e j).open_target.eventually_mem tgt)] with p hp
  simp only [Function.comp_apply, g, f, (a.e j).right_inv hp]

theorem pull_family (lip : ∀ p, ∃ K : ℝ≥0, ∀ᶠ q in 𝓝 p, LipschitzWith K (σ q)) :
    ∃ v : P → w.Strong β, Continuous v ∧
      ∀ p x, ev x (w.inclusion β (v p)) = ev (σ p x) (w.inclusion β (u p)) := by
  let s (p : P) := pull hb (lip p).choose_spec.self_of_nhds (w.inclusion β (u p))
  have hs : Continuous s := continuous_pull hb ((w.inclusion β).continuous.comp hu) ct lip
    (fun _ _ => rfl)
  have jets (i : κ) : ∃ v : P → Jet β (w.piece i) ℝ, Continuous v ∧
      ∀ p, ∀ y : w.piece i, Jet.ev y (v p) = ev (σ p (a.e i y)) (w.inclusion β (u p)) :=
    JetFamilyAt.assemble (f := fun p y => ev (σ p (a.e i y)) (w.inclusion β (u p)))
      fun p y hy => w.pull_jet hb lt ct sm hu i p y (w.piece_subset i hy)
  choose v hv eval using jets
  have glue (p : P) : (s p, fun i => v i p) ∈ w.strongGraph β :=
    fun i y => (eval i p y).symm
  exact ⟨fun p => ⟨_,glue p⟩, (hs.prodMk (continuous_pi hv)).subtype_mk glue, fun _ _ => rfl⟩

end Kahler.ComplexCover.Partition
