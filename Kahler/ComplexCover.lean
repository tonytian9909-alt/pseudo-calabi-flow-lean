module

public import Kahler.CoordinateJacobian
public import Kahler.PotentialCharts

/-! # Positive potentials on an open complex cover

Local representatives are only tested on their own open sets.
The compatibility condition permits pluriharmonic changes of gauge.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Filter Matrix ComplexHessian ComplexCoordinates
open PotentialChart (complexify smooth_complexify)
open scoped Topology ComplexOrder

structure ComplexCover (ι κ M : Type*) [Fintype ι] [TopologicalSpace M] where
  e : κ → OpenPartialHomeomorph (ι → ℂ) M
  covers : ∀ x, ∃ i, x ∈ (e i).target
  transition : ∀ i j y, y ∈ (e i).source → e i y ∈ (e j).target →
    ContDiffAt ℂ 4 ((e j).symm ∘ e i) y

namespace ComplexCover
variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] (a : ComplexCover ι κ M)

def index (x : M) : κ := (a.covers x).choose

theorem mem (x : M) : x ∈ (a.e (a.index x)).target := (a.covers x).choose_spec

def point (x : M) := (a.e (a.index x)).symm x

theorem point_mem (x : M) : a.point x ∈ (a.e (a.index x)).source :=
  (a.e _).map_target (a.mem x)

theorem point_eq (x : M) : a.e (a.index x) (a.point x) = x :=
  (a.e _).right_inv (a.mem x)

def tr (i j : κ) := (a.e j).symm ∘ a.e i

variable {i j : κ} {y : ι → ℂ}

theorem tr_mem (hj : a.e i y ∈ (a.e j).target) : a.tr i j y ∈ (a.e j).source :=
  (a.e j).map_target hj

theorem tr_local (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target) :
    (a.e j) ∘ a.tr i j =ᶠ[𝓝 y] a.e i := by
  filter_upwards [((a.e i).continuousAt hi).eventually ((a.e j).open_target.mem_nhds hj)]
    with z hz
  exact (a.e j).right_inv hz

theorem tr_left (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target) :
    a.tr j i ∘ a.tr i j =ᶠ[𝓝 y] id := by
  filter_upwards [a.tr_local hi hj, (a.e i).open_source.mem_nhds hi] with z hz h
  exact (congrArg (a.e i).symm hz).trans ((a.e i).left_inv h)

variable [DecidableEq ι]

theorem tr_unit (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target) :
    IsUnit (jac (a.tr i j) y).det := by
  apply jac_left_unit _ ((a.transition i j y hi hj).differentiableAt (by norm_num))
    (a.tr_left hi hj)
  have he : a.e j (a.tr i j y) ∈ (a.e i).target := by
    change (a.e j ∘ a.tr i j) y ∈ _
    rw [(a.tr_local hi hj).eq_of_nhds]
    exact (a.e i).map_source hi
  exact (a.transition j i _ (a.tr_mem hj) he).differentiableAt (by norm_num)

structure Potential where
  v : κ → (ι → ℂ) → ℝ
  smooth : ∀ i, ContDiffOn ℝ 4 (v i) (a.e i).source
  positive : ∀ i y, y ∈ (a.e i).source → (gram X Y (complexify (v i)) y).PosDef
  gauge : ∀ i j y, y ∈ (a.e i).source → a.e i y ∈ (a.e j).target →
    gram X Y (complexify (v i) - complexify (v j) ∘ a.tr i j) y = 0

namespace Potential
variable {a} (b : a.Potential)

def localPotential (i : κ) := complexify (b.v i)

def metric (i : κ) := gram X Y (b.localPotential i)

theorem smooth_at (hi : y ∈ (a.e i).source) : ContDiffAt ℝ 4 (b.localPotential i) y :=
  (smooth_complexify (b.smooth i)).contDiffAt ((a.e i).open_source.mem_nhds hi)

theorem congruence (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target) :
    b.metric i y = jac (a.tr i j) y * b.metric j (a.tr i j y) * (jac (a.tr i j) y)ᴴ :=
  (hol ((a.transition i j y hi hj).of_le (by norm_num))).hessian_of_pluriharmonic
    ((b.smooth_at (a.tr_mem hj)).of_le (by norm_num)) ((b.smooth_at hi).of_le (by norm_num))
    (b.gauge i j y hi hj)

/-- A global scalar perturbation leaves the gauge condition unchanged. -/
def add (φ : M → ℝ) (hφ : ∀ i, ContDiffOn ℝ 4 (φ ∘ a.e i) (a.e i).source)
    (hp : ∀ i y, y ∈ (a.e i).source →
      (gram X Y (complexify (b.v i + φ ∘ a.e i)) y).PosDef) : a.Potential where
  v i := b.v i + φ ∘ a.e i
  smooth i := (b.smooth i).add (hφ i)
  positive := hp
  gauge i j y hi hj := by
    have h : complexify (b.v i + φ ∘ a.e i) -
        complexify (b.v j + φ ∘ a.e j) ∘ a.tr i j =ᶠ[𝓝 y]
        b.localPotential i - b.localPotential j ∘ a.tr i j := by
      filter_upwards [a.tr_local hi hj] with z hz
      simp only [Function.comp_apply] at hz
      simp only [localPotential, complexify, Pi.sub_apply, Pi.add_apply, Function.comp_apply,
        hz, Complex.ofReal_add, add_sub_add_right_eq_sub]
    rw [← b.gauge i j y hi hj]
    exact gram_congr _ _ h

end Potential
end ComplexCover
end Kahler
