module

public import Kahler.FormPotential
public import Kahler.CoverMapComposition
import Kahler.ThirdPullback
import Kahler.GramLinear

/-! # Pullback of a Hermitian form by a holomorphic local isomorphism

The target chart selected at the image can change discontinuously.
Its independence is proved before using a fixed chart for continuity or
for constructing local potentials. No global inverse or primitive is needed.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Matrix ComplexCoordinates ComplexHessian MatrixCalculus Filter Set
open PotentialChart (complexify smooth_complexify)
open scoped ContDiff Topology Matrix.Norms.Operator ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {σ : M → M}
local notation "W" => (ι → ℂ)

namespace Form

variable (T : a.Form) (d : a.MapsHolomorphically σ) {i j : κ} {y : ι → ℂ}

def pullCoeff (σ : M → M) (i : κ) (y : W) : Matrix ι ι ℂ :=
  let j := a.index (σ (a.e i y))
  let F := a.inCharts σ i j
  jac F y * T.coeff j (F y) * (jac F y)ᴴ

include d in
private theorem pullCoeff_eq (hi : y ∈ (a.e i).source) (hj : σ (a.e i y) ∈ (a.e j).target) :
    T.pullCoeff σ i y = jac (a.inCharts σ i j) y * T.coeff j (a.inCharts σ i j y) *
      (jac (a.inCharts σ i j) y)ᴴ := by
  let k := a.index (σ (a.e i y))
  have hk : σ (a.e i y) ∈ (a.e k).target := a.mem _
  have z : a.inCharts σ i j y ∈ (a.e j).source := (a.e j).map_target hj
  have t : a.e j (a.inCharts σ i j y) ∈ (a.e k).target := by
    rw [inCharts, Function.comp_apply, Function.comp_apply, (a.e j).right_inv hj]
    exact hk
  have e : a.tr j k (a.inCharts σ i j y) = a.inCharts σ i k y :=
    congrArg (a.e k).symm ((a.e j).right_inv hj)
  have c : jac (a.inCharts σ i k) y =
      jac (a.inCharts σ i j) y * jac (a.tr j k) (a.inCharts σ i j y) :=
    a.mapsHolomorphically_id.jac_comp_charts d hi hj hk
  change jac (a.inCharts σ i k) y * T.coeff k (a.inCharts σ i k y) *
    (jac (a.inCharts σ i k) y)ᴴ = _
  rw [T.change z t, e, c, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

def pullback : a.Form where
  coeff := T.pullCoeff σ
  cont i y hi := by
    obtain ⟨j,hj⟩ := a.covers (σ (a.e i y))
    have z : a.inCharts σ i j y ∈ (a.e j).source := (a.e j).map_target hj
    have df := d.smooth hi hj
    have dj := jac_smooth (df.of_le (by simp))
    have dt := ((T.cont j).continuousAt ((a.e j).open_source.mem_nhds z)).comp df.continuousAt
    refine ContinuousAt.continuousWithinAt
      (((dj.continuousAt.mul dt).mul (contDiffAt_adjoint dj).continuousAt).congr ?_)
    have c := d.continuous.continuousAt.comp ((a.e i).continuousAt hi)
    filter_upwards [(a.e i).open_source.mem_nhds hi,
      c.eventually ((a.e j).open_target.mem_nhds hj)] with w hw ht
    exact (T.pullCoeff_eq d hw ht).symm
  herm i y hi := by
    obtain ⟨j,hj⟩ := a.covers (σ (a.e i y))
    have z : a.inCharts σ i j y ∈ (a.e j).source := (a.e j).map_target hj
    rw [T.pullCoeff_eq d hi hj, IsHermitian, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, (T.herm j _ z).eq, Matrix.mul_assoc]
  change {i j y} hi hj := by
    obtain ⟨k,hk⟩ := a.covers (σ (a.e i y))
    have t : σ (a.e j (a.tr i j y)) ∈ (a.e k).target := by
      rw [tr, Function.comp_apply, (a.e j).right_inv hj]
      exact hk
    have c : jac (a.inCharts σ i k) y =
        jac (a.tr i j) y * jac (a.inCharts σ j k) (a.tr i j y) :=
      d.jac_comp_charts a.mapsHolomorphically_id hi hj hk
    have e : a.inCharts σ j k (a.tr i j y) = a.inCharts σ i k y :=
      congrArg ((a.e k).symm ∘ σ) ((a.e j).right_inv hj)
    rw [T.pullCoeff_eq d hi hk, T.pullCoeff_eq d (a.tr_mem hj) t, e, c, conjTranspose_mul]
    simp only [Matrix.mul_assoc]

theorem pullback_coeff (hi : y ∈ (a.e i).source) (hj : σ (a.e i y) ∈ (a.e j).target) :
    (T.pullback d).coeff i y = jac (a.inCharts σ i j) y * T.coeff j (a.inCharts σ i j y) *
      (jac (a.inCharts σ i j) y)ᴴ :=
  T.pullCoeff_eq d hi hj

end Form

namespace LocalGram
variable {H K : a.Form}

theorem pullback (h : a.LocalGram H.coeff) (d : a.MapsHolomorphically σ) :
    a.LocalGram (H.pullback d).coeff := by
  intro i y hi
  obtain ⟨j,hj⟩ := a.covers (σ (a.e i y))
  let F := a.inCharts σ i j
  have z : F y ∈ (a.e j).source := (a.e j).map_target hj
  obtain ⟨U,f,op,mem,_,reg,eq⟩ := h j _ z
  have c := d.continuous.continuousAt.comp ((a.e i).continuousAt hi)
  have good : {w | w ∈ (a.e i).source ∧ σ (a.e i w) ∈ (a.e j).target ∧ F w ∈ U} ∈ 𝓝 y :=
    inter_mem ((a.e i).open_source.mem_nhds hi)
      (inter_mem (c.preimage_mem_nhds ((a.e j).open_target.mem_nhds hj))
        ((d.smooth hi hj).continuousAt.preimage_mem_nhds (op.mem_nhds mem)))
  obtain ⟨V,hV,opV,memV⟩ := mem_nhds_iff.mp good
  refine ⟨V,f ∘ F,opV,memV,fun _ hw => (hV hw).1,?_,?_⟩
  · intro w hw
    obtain ⟨s,t,u⟩ := hV hw
    exact ((reg.contDiffAt (op.mem_nhds u)).comp w ((d.smooth s t).restrict_scalars ℝ)).contDiffWithinAt
  · intro w hw
    obtain ⟨s,t,u⟩ := hV hw
    have p := (smooth_complexify reg).contDiffAt (op.mem_nhds u)
    change gram X Y (complexify f ∘ F) w = _
    rw [gram_pullback (f := F) ((d.smooth s t).of_le (by simp)) (p.of_le (by simp)),
      eq u, H.pullback_coeff d s t]

theorem diff (h : a.LocalGram H.coeff) (k : a.LocalGram K.coeff) :
    a.LocalGram (H.diff K).coeff := by
  intro i y hi
  obtain ⟨U,f,op,m,s,df,hf⟩ := h i y hi
  obtain ⟨V,g,oq,n,_,dg,hg⟩ := k i y hi
  refine ⟨U ∩ V, f - g, op.inter oq, ⟨m,n⟩, fun _ hw => s hw.1,
    (df.mono inter_subset_left).sub (dg.mono inter_subset_right), ?_⟩
  intro w hw
  have sub : complexify (f - g) = complexify f - complexify g := by
    ext z : 1
    exact Complex.ofReal_sub _ _
  have p := (smooth_complexify df).contDiffAt (op.mem_nhds hw.1)
  have q := (smooth_complexify dg).contDiffAt (oq.mem_nhds hw.2)
  rw [sub, gram_sub X Y (p.of_le (by simp)) (q.of_le (by simp)), hf hw.1, hg hw.2]
  rfl

end LocalGram

theorem Form.LocallyKahler.pullback {T : a.Form} (h : T.LocallyKahler)
    (d : a.MapsHolomorphically σ) : (T.pullback d).LocallyKahler where
  primitive := h.primitive.pullback d
  positive i y hi := by
    obtain ⟨j,hj⟩ := a.covers (σ (a.e i y))
    rw [T.pullback_coeff d hi hj]
    exact PosDef.mul_mul_conjTranspose_same (h.positive j _ ((a.e j).map_target hj))
      (vecMul_injective_of_isUnit ((jac _ _).isUnit_iff_isUnit_det.mpr (d.unit hi hj)))

end Kahler.ComplexCover
