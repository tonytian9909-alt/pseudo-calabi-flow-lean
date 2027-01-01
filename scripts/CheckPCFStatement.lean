import PCF.Main

/- Regression check for the research and release trees. It expands the metric trace,
pressure, velocity, properness and limit statements so changes to the bundled predicates
cannot silently weaken the checked conclusions. It still uses the project's
underlying metric, energy and tensor definitions. -/
set_option autoImplicit false
set_option warningAsError true

namespace PCFStatementCheck
open Kahler MeasureTheory PCF.Flow Set Filter
open Kahler.ComplexHessian Kahler.MatrixCalculus
open scoped Manifold ContDiff Matrix.Norms.Operator ComplexOrder

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
  {g g₀ : HermitianField (Fin n) X}

local notation "W" => (Fin n → ℂ)
local notation "A" => ComplexCover.of_manifold (Fin n) X
local notation "D" => ComplexCover.fullAtlas (Fin n) X

/-- Properness only after existence. All spatial norms refer to the original
background. Neither the flow nor the limiting metric depends on k. -/
theorem expanded (K : g.IsKahler) (L : g₀.IsKahler)
    (same : Nonempty (g₀.toForm.diff g.toForm).DeRhamPrimitive) (hn : 0 < n) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    let G := g.toForm
    let traceLaw := fun (k : ℝ → HermitianField (Fin n) X) (I : Set ℝ) =>
      ∀ t ∈ I, ∀ i y, y ∈ ((A).e i).source →
        let M := (k t).toForm.coeff i y
        let V := derivWithin (fun r => (k r).toForm.coeff i y) I t
        let R := -gram ComplexCoordinates.X ComplexCoordinates.Y
          (logDet ((k t).toForm.coeff i)) y
        (M⁻¹ * V).trace.re = b.meanScalar volume - (M⁻¹ * R).trace.re
    GlobalReferences b h.smooth →
    ∃ (m : ℝ → HermitianField (Fin n) X) (U : ℝ → X → ℝ),
      m 0 = g₀ ∧
      (∀ t ≥ 0, (m t).IsKahler ∧ Nonempty ((m t).toForm.diff G).DeRhamPrimitive) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × W => (m z.1).matrix i z.2)
        (Ici 0 ×ˢ (chartAt W i).target)) ∧
      ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ, W)) 𝓘(ℝ) ∞
        (fun z => U z.1 z.2) (Ici 0 ×ˢ univ) ∧
      (∀ t ≥ 0, ∀ i y, y ∈ (chartAt W i).target →
        (m t).matrix i y = g.matrix i y + (D).hessian (U t) i y) ∧
      traceLaw m (Ici 0) ∧
      (∀ t ≥ 0, ∃! P : X → ℝ, ∃ u, b.Represents u (U t) ∧ h.atlas.Twice P ∧
        (∀ x, u.laplacian P x = b.meanScalar volume - (b.frame u x).traceRicci) ∧
        (∫ x, P x ∂u.probability volume) = 0 ∧
        ∀ x, HasDerivWithinAt (fun s => U s x)
          (b.ratio u x + P x - ∫ y, b.ratio u y ∂u.probability volume) (Ici 0) t) ∧
      (∀ t ≥ 0, ∃ u, b.Represents u (U t) ∧ b.aubinMabuchi volume u (U t) = 0 ∧
        ∃ v : X → ℝ, (∀ x, HasDerivWithinAt (fun s => U s x) (v x) (Ici 0) t) ∧
          (∫ x, v x ∂u.probability volume) = 0 ∧
          (∀ x, u.laplacian v x = b.meanScalar volume - u.scalarCurvature x)) ∧
      (∀ I : Set ℝ, Convex ℝ I → 0 ∈ I → I ⊆ Ici 0 →
        ∀ k : ℝ → HermitianField (Fin n) X, k 0 = g₀ →
          (∀ t ∈ I, (k t).toForm.LocallyKahler) →
          (∀ t ∈ I, Nonempty ((k t).toForm.diff G).DeRhamPrimitive) →
          (∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × W => (k z.1).toForm.coeff i z.2)
            (I ×ˢ ((A).e i).source)) →
          traceLaw k I → EqOn m k I) ∧
      (G.unitWedge.DarvasPathBound → G.BermanMinimum → G.BermanUniqueness →
        (∃ c : ℝ, ∀ f ∈ G.energySlice, c ≤ G.kEnergy f) →
        (∀ f : ℕ → X → ℝ, (∀ j, f j ∈ G.energySlice) →
          Tendsto (fun j => sInf (G.distanceL1 0 '' {v | v ∈ G.energySlice ∧
            ∃ σ ∈ connectedComponentIn (A).biholomorphicMaps (ContinuousMap.id X),
              G.pullsPerturbation v (f j) σ})) atTop atTop →
          Tendsto (fun j => G.kEnergy (f j)) atTop atTop) →
        ∃ (q : HermitianField (Fin n) X) (ψ : X → ℝ), q.IsKahler ∧
          Nonempty (q.toForm.diff G).DeRhamPrimitive ∧
          (∃ c : ℝ, ∀ i y, y ∈ ((D).e i).source →
            let M := q.fullForm.coeff i
            ((M y)⁻¹ * (-gram ComplexCoordinates.X ComplexCoordinates.Y
              (logDet M) y)).trace.re = c) ∧
          ContMDiff 𝓘(ℝ, W) 𝓘(ℝ) ∞ ψ ∧
          (∃ u, b.Represents u ψ ∧ b.aubinMabuchi volume u ψ = 0) ∧
          (∀ i y, y ∈ (chartAt W i).target →
            q.matrix i y = g.matrix i y + (D).hessian ψ i y) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0,
            b.scalarNorm (U t - ψ) (k+2) + tangentFormNorm K (m t) q k ≤
              C * Real.exp (-δ*t)) := by
  intro h b
  let := b.chartMetric
  intro G traceLaw ref
  obtain ⟨m,U,path,limit⟩ := manifold_global_and_limit K L same hn ref
  refine ⟨m,U,path.initial,fun t ht => ⟨path.kahler t ht,path.evolution.same t ht⟩,
    path.smooth,path.potential,path.matrix,path.evolution.equation,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨P,⟨u,rep,eq,der⟩,uniq⟩ := path.pressure t ht
    refine ⟨P,⟨u,rep,eq.twice,eq.poisson,eq.mean,der⟩,?_⟩
    rintro Q ⟨w,r,reg,poisson,mean,speed⟩
    exact uniq Q ⟨w,r,⟨reg,poisson,mean⟩,speed⟩
  · intro t ht
    obtain ⟨u,eq,zero,norm⟩ := path.curvatureAt ht
    exact ⟨u,eq.represented,norm,_,eq.velocity,zero,eq.poisson⟩
  · intro I cv init pos k start kahl cls sm trace
    exact path.unique I cv init pos k start ⟨⟨kahl,cls,sm⟩,trace⟩
  · intro dist minimum unique lower escape
    obtain ⟨q,ψ,lim⟩ := limit ⟨dist,minimum,unique⟩ ⟨lower,escape⟩
    exact ⟨q,ψ,lim.kahler,lim.same,lim.constantScalar,lim.smooth,lim.normalized,
      lim.matrix,lim.rate⟩

#print axioms expanded
end PCFStatementCheck
