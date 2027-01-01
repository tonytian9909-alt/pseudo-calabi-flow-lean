module

public import Kahler.HolderSpaces.JetNorm
public import Kahler.HolderSpaces.LittleBounds
public import Kahler.ChartBiLip

/-! # Control of the ambient Hölder norm by the chart jets

Near the diagonal, use a single piece whose interior contains both
points, and the Lipschitz bound for its inverse chart. Away from the
diagonal the value bounds suffice. Compactness gives a comparison
factor independent of the field and the size of the piecewise bound.
-/
@[expose] public section
namespace Kahler.ComplexCover.Partition
open Little Filter Set
open scoped Topology

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [MetricSpace X] [CompactSpace X]
  {a : ComplexCover ι κ X} (w : a.Partition) {α : ℝ}

theorem norm_ev_of_pieceJet {A : ℝ} (v : w.Strong α)
    (bound : ∀ i, ‖w.pieceJet α i v‖ ≤ A) (x : X) :
    ‖ev x (w.inclusion α v)‖ ≤ A := by
  obtain ⟨i,y,hy,rfl⟩ := w.piece_cover x
  rw [w.ev_pieceJet v i ⟨y,hy⟩]
  exact (Jet.norm_ev_le _ _).trans (bound i)

variable (lip : ∀ i, ChartBiLip (a.e i)) (ha : 0 < α)
include lip ha

private theorem piece_pair (p : X × X) :
    ∃ C : ℝ, ∀ᶠ q in 𝓝 p, ∀ A : ℝ, 0 ≤ A → ∀ v : w.Strong α,
      (∀ i, ‖w.pieceJet α i v‖ ≤ A) →
      ‖ev q.1 (w.inclusion α v) - ev q.2 (w.inclusion α v)‖ ≤ C * dist q.1 q.2 ^ α * A := by
  obtain ⟨x,y⟩ := p
  by_cases e : x = y
  · subst y
    obtain ⟨i,z,hz,rfl⟩ := w.piece_interior_cover x
    let e := a.e i
    have src := w.piece_subset i (interior_subset hz)
    have tgt := e.map_source src
    obtain ⟨K,s,hs,hk⟩ := (lip i).2 _ tgt
    have near : ∀ᶠ y in 𝓝 (e z), y ∈ s ∧ y ∈ e.target ∧ e.symm y ∈ interior (w.piece i) := by
      have mem : e.symm (e z) ∈ interior (w.piece i) := by rwa [e.left_inv src]
      exact (eventually_mem_set.mpr hs).and ((e.open_target.eventually_mem tgt).and
        ((e.continuousAt_symm tgt).eventually (isOpen_interior.eventually_mem mem)))
    refine ⟨(K : ℝ) ^ α, ?_⟩
    filter_upwards [continuousAt_fst.eventually near, continuousAt_snd.eventually near]
      with q h₁ h₂ A hA v hv
    let u : w.piece i := ⟨e.symm q.1,interior_subset h₁.2.2⟩
    let t : w.piece i := ⟨e.symm q.2,interior_subset h₂.2.2⟩
    have eq {x : X} (hx : x ∈ e.target) (hx' : e.symm x ∈ w.piece i) :
        ev x (w.inclusion α v) = Jet.ev ⟨e.symm x,hx'⟩ (w.pieceJet α i v) := by
      simpa only [e, (a.e i).right_inv hx] using w.ev_pieceJet v i ⟨e.symm x,hx'⟩
    rw [eq h₁.2.1 u.property, eq h₂.2.1 t.property, ← Real.mul_rpow K.coe_nonneg dist_nonneg]
    have cmp : dist u t ≤ K * dist q.1 q.2 := hk.dist_le_mul _ h₁.1 _ h₂.1
    exact (Jet.norm_sub_le _ u t).trans (mul_le_mul (Real.rpow_le_rpow dist_nonneg cmp ha.le)
      (hv i) (norm_nonneg _) (Real.rpow_nonneg (dist_nonneg.trans cmp) _))
  have pos := Real.rpow_pos_of_pos (dist_pos.mpr e) α
  obtain ⟨C,hC⟩ := exists_gt (2 / dist x y ^ α)
  have d : Continuous (fun q : X × X => C * dist q.1 q.2 ^ α) :=
    continuous_const.mul ((continuous_fst.dist continuous_snd).rpow_const (fun _ => .inr ha.le))
  refine ⟨C, ?_⟩
  filter_upwards [d.continuousAt.eventually (lt_mem_nhds ((div_lt_iff₀ pos).mp hC))]
    with q hq A hA v hv
  exact (_root_.norm_sub_le _ _).trans
    ((add_le_add (w.norm_ev_of_pieceJet v hv _) (w.norm_ev_of_pieceJet v hv _)).trans
      ((two_mul A).symm.le.trans (mul_le_mul_of_nonneg_right hq.le hA)))

theorem norm_le_of_pieceJet :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A : ℝ, 0 ≤ A → ∀ v : w.Strong α,
      (∀ i, ‖w.pieceJet α i v‖ ≤ A) → ‖v‖ ≤ C * A := by
  have all : ∀ᶠ z in (atTop : Filter ℝ) ×ˢ 𝓝ˢ (univ : Set (X × X)),
      ∀ A : ℝ, 0 ≤ A → ∀ v : w.Strong α, (∀ i, ‖w.pieceJet α i v‖ ≤ A) →
      ‖ev z.2.1 (w.inclusion α v) - ev z.2.2 (w.inclusion α v)‖ ≤
        z.1 * dist z.2.1 z.2.2 ^ α * A := by
    apply isCompact_univ.mem_prod_nhdsSet_of_forall
    intro p _
    obtain ⟨C,h⟩ := w.piece_pair lip ha p
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop C), tendsto_snd.eventually h]
      with z hz hq A hA v hv
    exact (hq A hA v hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hz (Real.rpow_nonneg dist_nonneg _)) hA)
  obtain ⟨C,hC,h⟩ := ((eventually_ge_atTop 1).and all.curry).exists
  refine ⟨C,hC,fun A hA v hv => ?_⟩
  have le : A ≤ C * A := le_mul_of_one_le_left hA hC
  have nn := hA.trans le
  change max ‖w.inclusion α v‖ ‖v.val.2‖ ≤ _
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg nn).mpr fun i => (hv i).trans le)
  rw [norm_le_iff_bounds _ nn]
  refine ⟨fun x => (w.norm_ev_of_pieceJet v hv x).trans le, fun x y => ?_⟩
  rw [mul_right_comm]
  exact h.self_of_nhdsSet (x,y) (mem_univ _) A hA v hv

theorem bound_of_pieceJet (A : ℝ) (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : w.Strong α, (∀ i, ‖w.pieceJet α i v‖ ≤ A) → ‖v‖ ≤ B := by
  obtain ⟨C,hC,h⟩ := w.norm_le_of_pieceJet lip ha
  exact ⟨C*A,mul_nonneg (zero_le_one.trans hC) hA,h A hA⟩

end Kahler.ComplexCover.Partition
