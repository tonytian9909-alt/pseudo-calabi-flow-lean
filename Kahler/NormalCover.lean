module

public import Kahler.ComplexCover
public import Kahler.NormalCoordinates
public import Kahler.CoordinateInverse

/-! # Pointwise normal coordinates on an open complex cover

Each chart through x factors through the point chart at x near its
preimage. No regular dependence on x of the chart or eigenbasis is used.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Filter ComplexCoordinates ComplexHessian
open PotentialChart (complexify)
open scoped Topology ComplexConjugate ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u : a.Potential) {φ : M → ℝ}
  {i : κ} {y : ι → ℂ}

def Represents (φ : M → ℝ) : Prop :=
  ∀ i y, y ∈ (a.e i).source → u.v i y - b.v i y = φ (a.e i y)

theorem represents_self : b.Represents b 0 := fun _ _ _ => sub_self _

variable {b u} in
theorem Represents.symm (h : b.Represents u φ) : u.Represents b (-φ) := by
  intro i y hy
  rw [Pi.neg_apply, ← h i y hy, neg_sub]

theorem represents_add (φ : M → ℝ) (hφ hp) :
    b.Represents (b.add φ hφ hp) φ := by
  intro i y _
  exact add_sub_cancel_left _ _

def coordinates (x : M) :
    NormalCoordinates (b.localPotential (a.index x)) (u.localPotential (a.index x)) (a.point x) :=
  NormalCoordinates.of_posDef (b.smooth_at (a.point_mem x)) (u.smooth_at (a.point_mem x))
    (b.positive _ _ (a.point_mem x)) (u.positive _ _ (a.point_mem x))

def frame (x : M) : NormalPair ι (ι → ℂ) :=
  (b.coordinates u x).pair (b.smooth_at (a.point_mem x)) (u.smooth_at (a.point_mem x))
    (fun _ => Complex.conj_ofReal _) (fun _ => Complex.conj_ofReal _)

def param (x : M) := a.e (a.index x) ∘ (b.coordinates u x).map

theorem param_center (x : M) : b.param u x 0 = x := by
  rw [param, Function.comp_apply, (b.coordinates u x).center, a.point_eq]

theorem param_mem (x : M) : ∀ᶠ z in 𝓝 0,
    (b.coordinates u x).map z ∈ (a.e (a.index x)).source := by
  apply (b.coordinates u x).coord.smooth_at.continuousAt.eventually
  rw [(b.coordinates u x).center]
  exact (a.e _).open_source.mem_nhds (a.point_mem x)

theorem param_cont (x : M) : ContinuousAt (b.param u x) 0 :=
  ((a.e _).continuousAt (b.param_mem u x).self_of_nhds).comp
    (b.coordinates u x).coord.smooth_at.continuousAt

theorem param_diff {f : M → ℝ} (h : ∀ j, ContDiffOn ℝ 1 (f ∘ a.e j) (a.e j).source)
    (x : M) : DifferentiableAt ℝ (f ∘ b.param u x) 0 :=
  (((h (a.index x)).contDiffAt ((a.e _).open_source.mem_nhds
    (b.param_mem u x).self_of_nhds)).differentiableAt one_ne_zero).comp 0
    (((b.coordinates u x).coord.smooth_at.restrict_scalars ℝ).differentiableAt (by norm_num))

variable {b u} in
theorem Represents.phi (h : b.Represents u φ) (x : M) :
    (b.frame u x).phi =ᶠ[𝓝 0] complexify (φ ∘ b.param u x) := by
  filter_upwards [b.param_mem u x] with z hz
  exact (Complex.ofReal_sub _ _).symm.trans (congrArg Complex.ofReal (h _ _ hz))

def toNormal (i : κ) (y : ι → ℂ) :=
  let x := a.e i y
  (b.coordinates u x).coord.chart.symm ∘ a.tr i (a.index x)

theorem toNormal_center (i : κ) (y : ι → ℂ) : b.toNormal u i y y = 0 := by
  let x := a.e i y
  let c := b.coordinates u x
  change c.coord.chart.symm (a.point x) = 0
  exact (congrArg c.coord.chart.symm c.center.symm).trans c.coord.left_at

theorem toNormal_smooth (hi : y ∈ (a.e i).source) : ContDiffAt ℂ 4 (b.toNormal u i y) y := by
  let x := a.e i y
  let c := b.coordinates u x
  have h : ContDiffAt ℂ 4 c.coord.chart.symm (a.point x) := by
    simpa only [c.center] using c.coord.inverse_at
  have ht : ContDiffAt ℂ 4 (a.tr i (a.index x)) y := a.transition i _ y hi (a.mem x)
  exact ContDiffAt.comp (f := a.tr i (a.index x)) y h ht

theorem toNormal_unit (hi : y ∈ (a.e i).source) :
    IsUnit (jac (b.toNormal u i y) y).det := by
  let x := a.e i y
  let c := b.coordinates u x
  have h : ContDiffAt ℂ 4 c.coord.chart.symm (a.point x) := by
    simpa only [c.center] using c.coord.inverse_at
  have hu : IsUnit (jac c.coord.chart.symm (a.point x)).det := by
    simpa only [c.center] using jac_inverse_unit c.coord
  change IsUnit (jac (c.coord.chart.symm ∘ a.tr i (a.index x)) y).det
  rw [jac_comp (f := a.tr i (a.index x)) (h.differentiableAt (by norm_num))
    ((a.transition i _ y hi (a.mem x)).differentiableAt (by norm_num)), Matrix.det_mul]
  exact (a.tr_unit hi (a.mem x)).mul hu

theorem toNormal_back (hi : y ∈ (a.e i).source) :
    let x := a.e i y
    (b.coordinates u x).map ∘ b.toNormal u i y =ᶠ[𝓝 y] a.tr i (a.index x) := by
  let x := a.e i y
  let c := b.coordinates u x
  have h : c.map ∘ c.coord.chart.symm =ᶠ[𝓝 (a.point x)] id := by
    simpa only [c.center] using c.coord.right_germ
  exact h.comp_tendsto (a.transition i _ y hi (a.mem x)).continuousAt.tendsto

theorem toNormal_local (hi : y ∈ (a.e i).source) :
    ⇑(a.e i) =ᶠ[𝓝 y] b.param u (a.e i y) ∘ b.toNormal u i y := by
  filter_upwards [b.toNormal_back u hi, a.tr_local hi (a.mem (a.e i y))] with z hz he
  exact he.symm.trans (congrArg (a.e _) hz.symm)

theorem toNormal_gauge (hi : y ∈ (a.e i).source) :
    gram X Y (b.localPotential i - (b.frame u (a.e i y)).b ∘ b.toNormal u i y) y = 0 := by
  let x := a.e i y
  have h : b.localPotential i - (b.frame u x).b ∘ b.toNormal u i y =ᶠ[𝓝 y]
      b.localPotential i - b.localPotential (a.index x) ∘ a.tr i (a.index x) := by
    filter_upwards [b.toNormal_back u hi] with z hz
    exact congrArg (fun t => b.localPotential i z - b.localPotential (a.index x) t) hz
  rw [← b.gauge i _ y hi (a.mem x)]
  exact gram_congr _ _ h

variable {b u} in
theorem Represents.toNormal_same (h : b.Represents u φ) (hi : y ∈ (a.e i).source) :
    u.localPotential i - b.localPotential i =ᶠ[𝓝 y]
      (b.frame u (a.e i y)).phi ∘ b.toNormal u i y := by
  have he := h.phi (a.e i y)
  rw [← b.toNormal_center u i y] at he
  filter_upwards [(a.e i).open_source.mem_nhds hi, b.toNormal_local u hi,
    (b.toNormal_smooth u hi).continuousAt.eventually he] with z hz hq hf
  exact (Complex.ofReal_sub _ _).symm.trans
    ((congrArg Complex.ofReal ((h i z hz).trans (congrArg φ hq))).trans hf.symm)

end Kahler.ComplexCover.Potential
