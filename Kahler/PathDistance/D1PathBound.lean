module

public import Kahler.PathDistance.D1Scale
public import Kahler.FormPotentials
public import Kahler.HolomorphicAtlas
import Kahler.RealDifferential

/-! # Darvas's lower bound tested on individual smooth paths

For smooth endpoints the estimate for every path implies the distance
bound with the same constant. The admissible length set is nonempty by
affine interpolation and flattening. No minimizing curve is assumed.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Set
open scoped ContDiff Manifold

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace X]

/-- Direct consequence of Darvas, arXiv:1409.2072v2, §1.1 (1)–(2),
§1.2 (7), Theorems 4.17 and 5.5. With unit volume and χ = |·|,
I₁/C ≤ d₁ ≤ the length of any smooth competitor on [0,1]. The
constant is chosen before the path and both endpoints. -/
def Form.DarvasPathBound [TopologicalSpace X] {a : ComplexCover ι κ X} (G : a.Form) : Prop :=
  letI := a.realAtlas
  CompactSpace X → ConnectedSpace X → T2Space X → BorelSpace X → Finite κ →
  IsManifold 𝓘(ℂ,ι → ℂ) ∞ X → 0 < Fintype.card ι → G.IsKahler →
  a.wedgeMeasure G.coeff univ univ = 1 →
  ∃ C : ℝ, 1 < C ∧ ∀ φ : ℝ → X → ℝ, G.SmoothPath φ →
    (G.tangentL1 (φ 0) (φ 1 - φ 0) + G.tangentL1 (φ 1) (φ 1 - φ 0)) / C ≤ G.lengthL1 φ

variable [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential}
local notation "ν" => (MeasureTheory.volume : Measure (ι → ℂ))

namespace Potential

/-- An affine arc need not stay admissible outside the unit interval.
Use the globally smooth realization of its length. -/
theorem lengthsL1_nonempty {f g : X → ℝ}
    (hf : (Form.metric b).smoothPotential 1 f) (hg : (Form.metric b).smoothPotential 1 g) :
    ((Form.metric b).lengthsL1 f g).Nonempty := by
  rw [b.lengthsL1_eq ν]
  obtain ⟨p,start,finish,_⟩ := b.darvas_affine ν
    (Form.smoothPotential_one_iff.mp hf) (Form.smoothPotential_one_iff.mp hg)
  exact ⟨p.length,p,start,finish,rfl⟩

/-- An estimate on every competitor has exactly the same strength as
the corresponding lower bound on their infimum. -/
theorem le_distanceL1_iff {f g : X → ℝ}
    (hf : (Form.metric b).smoothPotential 1 f) (hg : (Form.metric b).smoothPotential 1 g)
    {L : ℝ} :
    L ≤ (Form.metric b).distanceL1 f g ↔
      ∀ φ, (Form.metric b).SmoothPath φ → φ 0 = f → φ 1 = g → L ≤ (Form.metric b).lengthL1 φ := by
  constructor
  · intro h φ path start finish
    rw [b.distanceL1_eq_smoothDistance ν] at h
    apply h.trans
    apply b.smoothDistance_le ν
    change _ ∈ {r | b.darvasEdge ν f g r}
    rw [← b.lengthsL1_eq ν]
    exact ⟨φ,path,start,finish,rfl⟩
  · intro bound
    refine le_csInf (lengthsL1_nonempty hf hg) ?_
    rintro _ ⟨φ,path,start,finish,rfl⟩
    exact bound φ path start finish

end Potential

omit [CompactSpace X] [ConnectedSpace X] [BorelSpace X] in
theorem Form.DarvasPathBound.comparison (ref : (Form.metric b).DarvasPathBound)
    (mass : a.wedgeMeasure (Form.metric b).coeff univ univ = 1) :
    (Form.metric b).DarvasComparison := by
  intro compact conn t2 borel fin hn kahler
  let := a.realAtlas
  obtain ⟨C,gt,bound⟩ := ref compact conn t2 borel fin a.complexAtlas_smooth hn kahler mass
  refine ⟨C,gt,?_⟩
  intro f g sf sg pf pg
  have hf : (Form.metric b).smoothPotential 1 f := ⟨sf, by rwa [inv_one,one_smul]⟩
  have hg : (Form.metric b).smoothPotential 1 g := ⟨sg, by rwa [inv_one,one_smul]⟩
  rw [mul_comm C, ← div_le_iff₀ (zero_lt_one.trans gt)]
  apply (Potential.le_distanceL1_iff hf hg).mpr
  rintro φ path rfl rfl
  exact bound φ path

omit [CompactSpace X] [ConnectedSpace X] [BorelSpace X] in
theorem Form.darvasPathBound_iff_unit :
    (Form.metric b).DarvasPathBound ↔ (Form.metric b).UnitDarvasComparison := by
  refine ⟨fun paths mass => paths.comparison mass, ?_⟩
  intro ref
  let := a.realAtlas
  intro comp conn t2 borel fin _ hn kahler mass
  obtain ⟨C,gt,bound⟩ := ref mass comp conn t2 borel fin hn kahler
  refine ⟨C,gt,?_⟩
  intro φ path
  have admissible (t : ℝ) : (Form.metric b).smoothPotential 1 (φ t) :=
    ⟨contMDiff_of_charts (path.slice t), by rw [inv_one, one_smul]; exact path.positive t⟩
  have e := bound _ _ (admissible 0).1 (admissible 1).1 (path.positive 0) (path.positive 1)
  rw [mul_comm C, ← div_le_iff₀ (zero_lt_one.trans gt)] at e
  exact (Potential.le_distanceL1_iff (admissible 0) (admissible 1)).mp e φ path rfl rfl

end Kahler.ComplexCover
