module

public import Kahler.FormPotential
public import Kahler.RealPrimitive
public import Kahler.CauchyGreenSolver
public import Kahler.RadialPrimitive

/-! # A local real potential for a smooth closed (1,1)-form

Hermitian symmetry recovers the conjugate half of the closure equations.
The local result uses neither positivity nor compactness. No integrability
of the local primitive across chart boundaries is needed.
-/
@[expose] public section
namespace Kahler
open ComplexCoordinates ComplexHessian MatrixCalculus Set Metric Filter
open PotentialChart (complexify smooth_complexify)
open scoped ContDiff Topology Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => (ι → ℂ)

namespace ComplexCoordinates

/-- The (2,1) component of closedness in a holomorphic coordinate system. -/
def RowClosed (T : W → Matrix ι ι ℂ) (z : W) : Prop :=
  ∀ i j k, dz (X i) (Y i) (fun y => T y j k) z =
    dz (X j) (Y j) (fun y => T y i k) z

theorem rowClosed_gram {f : W → ℂ} {z : W} (df : ContDiffAt ℝ 3 f z) :
    RowClosed (gram X Y f) z := fun i j k => ComplexHessian.symm X Y df i j k

/-- Integrate along rays on a ball, then solve the resulting closed
antiholomorphic system on a smaller open set. -/
theorem exists_local_ddbar {T : W → Matrix ι ι ℂ} {U : Set W} {a : W}
    (op : IsOpen U) (ha : a ∈ U) (reg : ContDiffOn ℝ ∞ T U)
    (herm : ∀ z ∈ U, (T z).IsHermitian) (closed : ∀ z ∈ U, RowClosed T z) :
    ∃ (V : Set W) (f : W → ℝ), IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ f V ∧
      EqOn (gram X Y (complexify f)) T V := by
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op a ha
  have d (i j : ι) : ContDiffOn ℝ ∞ (fun z => T z i j) (ball a r) :=
    fun _ hz => (contDiffAt_entries.mp (reg.contDiffAt (op.mem_nhds (sub hz))) i j).contDiffWithinAt
  obtain ⟨α,s,c,e⟩ := exists_radial_primitive isOpen_ball (convex_ball a r) d
    (fun z hz => herm z (sub hz)) (fun z hz => closed z (sub hz)) (mem_ball_self hr)
  obtain ⟨V,f,ov,av,inc,df,h⟩ :=
    (partialDbarSolver ι).real_primitive isOpen_ball (mem_ball_self hr) α s c e
  exact ⟨V,f,ov,av,inc.trans sub,df,h⟩

end ComplexCoordinates

namespace ComplexCover
variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M}
  {T : κ → (ι → ℂ) → Matrix ι ι ℂ}

theorem LocalGram.rowClosed (p : a.LocalGram T) (l : κ) (z : W) (hz : z ∈ (a.e l).source) :
    RowClosed (T l) z := by
  obtain ⟨U,f,op,mem,_,reg,e⟩ := p l z hz
  have h := rowClosed_gram (f := complexify f)
    (((smooth_complexify reg).contDiffAt (op.mem_nhds mem)).of_le (by simp))
  have eq (i j : ι) : (fun y => gram X Y (complexify f) y i j) =ᶠ[𝓝 z]
      fun y => T l y i j :=
    (op.eventually_mem mem).mono fun _ hy => congrArg (fun A : Matrix ι ι ℂ => A i j) (e hy)
  intro i j k
  rw [← dz_congr _ _ (eq j k),← dz_congr _ _ (eq i k)]
  exact h i j k

/-- The criterion applies to arbitrary chart families, without any
positivity assumptions on the matrices. -/
theorem localGram_iff_of_hermitian
    (herm : ∀ l y, y ∈ (a.e l).source → (T l y).IsHermitian) :
    a.LocalGram T ↔ (∀ l, ContDiffOn ℝ ∞ (T l) (a.e l).source) ∧
      ∀ l y, y ∈ (a.e l).source → RowClosed (T l) y :=
  ⟨fun p => ⟨p.smooth,p.rowClosed⟩,fun ⟨s,c⟩ l _ hy =>
    exists_local_ddbar (a.e l).open_source hy (s l) (herm l) (c l)⟩

end ComplexCover
end Kahler
