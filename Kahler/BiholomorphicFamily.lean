module

public import Kahler.Energy.CscKUniqueness
import Mathlib.Tactic.Abel

/-! # From families of biholomorphisms to cscK uniqueness

A jointly continuous action sends the identity component of its parameter
space into the compact-open component. The parameter space need not be a
group, and no continuity of the inverses is required. For the converse on
a compact manifold, use the evaluation action of the compact-open component
itself. The two-form equality below uses real differentials.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open ComplexCoordinates Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

universe u
variable {ι κ : Type*} {M : Type u} [Fintype ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}

theorem mem_biholomorphic_component_of_family {T : Type*} [TopologicalSpace T]
    {σ : T → C(M,M)} {e t : T} (joint : Continuous (fun p : T × M => σ p.1 p.2))
    (hol : ∀ s, σ s ∈ a.biholomorphicMaps) (start : σ e = ContinuousMap.id M)
    (ht : t ∈ connectedComponent e) :
    σ t ∈ connectedComponentIn a.biholomorphicMaps (ContinuousMap.id M) := by
  have cont := ContinuousMap.continuous_of_continuous_uncurry σ joint
  rw [← start]
  exact (isPreconnected_connectedComponent.image σ cont.continuousOn).subset_connectedComponentIn
    (Set.mem_image_of_mem σ mem_connectedComponent)
    (show σ '' connectedComponent e ⊆ a.biholomorphicMaps from
      Set.image_subset_iff.mpr fun s _ => hol s) (Set.mem_image_of_mem σ ht)

variable [DecidableEq ι]

/-- The chart formula for the pullback of the real fundamental two-form.
No equality of the chart representatives outside their open domains enters. -/
def Form.PullsFundamental (U V : a.Form) (σ : C(M,M)) : Prop :=
  ∀ i j y, y ∈ (a.e i).source → σ (a.e i y) ∈ (a.e j).target →
    let F := a.inCharts σ i j
    ∀ v w : ι → ℂ, fundamental (U.coeff i y) ![v,w] =
      fundamental (V.coeff j (F y)) ![fderiv ℝ F y v, fderiv ℝ F y w]

/-- Evaluate at both v and iv to recover the complex Hermitian pairing. -/
theorem Form.pullsFundamental_iff (U V : a.Form) {σ : C(M,M)}
    (hol : a.ComplexDifferentiable σ) :
    U.PullsFundamental V σ ↔ a.PullsCoefficients U.coeff V.coeff σ := by
  unfold PullsFundamental PullsCoefficients
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun y =>
    forall_congr' fun hi => forall_congr' fun hj => ?_
  have hu := U.herm i y hi
  have hv := V.herm j (a.inCharts σ i j y) ((a.e j).map_target hj)
  have d := hol.differentiable hi hj
  dsimp only
  simp only [fundamental_apply_dot hu, fundamental_apply_dot hv, d.fderiv_restrictScalars ℝ,
    ContinuousLinearMap.coe_restrictScalars', mul_right_inj' (show (-2 : ℝ) ≠ 0 by norm_num)]
  constructor
  · intro h v w
    apply Complex.ext
    · simpa only [map_smul,smul_dotProduct,smul_eq_mul,Complex.I_mul_im] using
        h (Complex.I • v) w
    · exact h v w
  · exact fun h v w => congrArg Complex.im (h v w)

/-- Subtract real primitives relative to a common reference. The cancellation
is local, so it works without assuming that the reference is positive. -/
def Form.DeRhamPrimitive.sub_common {U V G : a.Form}
    (p : (U.diff G).DeRhamPrimitive) (q : (V.diff G).DeRhamPrimitive) :
    (U.diff V).DeRhamPrimitive where
  α i := p.α i - q.α i
  smooth i := (p.smooth i).sub (q.smooth i)
  change i j y hi hj v := by
    simp only [Pi.sub_apply,_root_.sub_apply,p.change i j y hi hj,
      q.change i j y hi hj]
  exterior i y hi v w := by
    have dp := ((p.smooth i).contDiffAt ((a.e i).open_source.mem_nhds hi)).differentiableAt (by simp)
    have dq := ((q.smooth i).contDiffAt ((a.e i).open_source.mem_nhds hi)).differentiableAt (by simp)
    have eq : (U.diff V).coeff i y = (U.diff G).coeff i y - (V.diff G).coeff i y := by
      simp only [Form.diff,Pi.sub_apply,sub_sub_sub_cancel_right]
    rw [eq, ← fundamentalCLM_apply, map_sub, _root_.sub_apply,
      fundamentalCLM_apply, fundamentalCLM_apply, ← p.exterior i y hi, ← q.exterior i y hi,
      fderiv_sub dp dq]
    simp only [_root_.sub_apply]
    abel

def Form.DeRhamPrimitive.refl (V : a.Form) : (V.diff V).DeRhamPrimitive where
  α _ := 0
  smooth _ := contDiffOn_const
  change _ _ _ _ _ _ := rfl
  exterior i y _ v w := by
    simp [Form.diff,← fundamentalCLM_apply]

/-- Berman–Berndtsson, Theorem 1.3, in a jointly continuous family.
Only the two given metrics occur. The parameter may depend on both of them.
There is no assertion that a path connects the two parameters. -/
def BermanFamily (a : ComplexCover ι κ M) : Prop :=
  letI := a.realAtlas
  CompactSpace M → ConnectedSpace M → T2Space M → IsManifold 𝓘(ℂ,ι → ℂ) ∞ M →
  0 < Fintype.card ι →
  ∀ U V : a.Form, U.IsKahler → V.IsKahler → Nonempty (U.diff V).DeRhamPrimitive →
    U.ConstantScalar → V.ConstantScalar →
    ∃ (T : Type u) (_ : TopologicalSpace T) (e t : T) (σ : T → C(M,M)),
      Continuous (fun p : T × M => σ p.1 p.2) ∧ (∀ s, σ s ∈ a.biholomorphicMaps) ∧
      σ e = ContinuousMap.id M ∧ t ∈ connectedComponent e ∧ U.PullsFundamental V (σ t)

theorem Form.BermanUniqueness.of_family (G : a.Form) (ref : a.BermanFamily) :
    G.BermanUniqueness := by
  let := a.realAtlas
  rintro compact conn sep man hn _ U V hu hv ⟨p⟩ ⟨q⟩ cu cv
  obtain ⟨T,top,e,t,σ,joint,hol,start,ht,pull⟩ :=
    ref compact conn sep man hn U V hu hv ⟨p.sub_common q⟩ cu cv
  have mem := mem_biholomorphic_component_of_family joint hol start ht
  refine ⟨σ t,mem,?_⟩
  have hm := hol t
  rw [← a.automorphisms_range_biholomorphic] at hm
  obtain ⟨g,hg⟩ := hm
  have d : a.ComplexDifferentiable (σ t) := hg ▸ g.property.1
  exact (U.pullsFundamental_iff V d).mp pull

theorem bermanFamily_iff : a.BermanFamily ↔ ∀ G : a.Form, G.BermanUniqueness := by
  refine ⟨fun h G => .of_family G h, ?_⟩
  let := a.realAtlas
  rintro h compact conn sep man hn U V hu hv ⟨p⟩ cu cv
  obtain ⟨τ,mem,pull⟩ :=
    h V compact conn sep man hn hv U V hu hv ⟨p⟩ ⟨Form.DeRhamPrimitive.refl V⟩ cu cv
  rw [← a.aut₀_biholomorphic] at mem
  obtain ⟨g,rfl⟩ := mem
  refine ⟨a.Aut₀,inferInstance,1,g,fun s => s.val.val.toContinuousMap,
    a.aut₀_continuous,?_,rfl,?_,(U.pullsFundamental_iff V (a.aut₀_complex g)).mpr pull⟩
  · intro s
    rw [← a.automorphisms_range_biholomorphic]
    exact ⟨s.val,rfl⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _

end Kahler.ComplexCover
