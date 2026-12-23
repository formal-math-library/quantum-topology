/-
The counts of the triangles of the finger moves.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.FingerTriples
import Canon.Lemmas.StatementNotions.SignedTriangleMap.TriangleSigns
import Canon.Models.FurtherNotions.GenusOneTriangles.UpperCoefficient

/-!
# Counts of the triangles of the finger moves

In genus one the number of the holomorphic triangles of a finger move with the top generator in its
corner, counted with signs, is odd for every transverse family, as every triangle has a sign.

## Main results

* `StatementNotions.odd_levelCount_upper`, `StatementNotions.odd_levelCount_lower`: the counts.
-/

open scoped Manifold ContDiff Real ENNReal
open Set Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.CliffordFinger FloerAnalysis.FingerSteps TorusSphereMaps
open FloerTheory.FingerTriangle
open FloerTheory.CliffordMoves FurtherNotions.GenusOneTriangles
open FarFloer.ContactIndependence (TriangleOrientation nearlySymmetricFor triangleFamilies)
open Published2.HolomorphicPolygon (IsTransverse)
open Published2.Links.HolomorphicPolygon (isTransverse_iff_hasRegularTriangles)
open Published2.WhitneyPolygon (triangleVertices)
open StabilisationExample (baseSphere)

noncomputable section

namespace StatementNotions

section Upper

variable {σ : TripleData (X := baseSphere) upperBase} (hσ : σ.third = finger)
  {Jab Jbc Jac : upperBase.StructurePath}
  (hab : Jab ∈ nearlySymmetricFor σ.nearDiagonal σ.metric)
  (hbc : Jbc ∈ nearlySymmetricFor σ.nearDiagonal σ.metric)
  (hac : Jac ∈ nearlySymmetricFor σ.nearDiagonal σ.metric)
  {𝒥ab 𝒥bc 𝒥ac : Set upperBase.StructurePath}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ upperBase.lower))
    (torus (range ∘ upperBase.upper))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ upperBase.upper)) (torus (range ∘ σ.third))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ upperBase.lower)) (torus (range ∘ σ.third))}
  {G : Set ↥(torus (range ∘ upperBase.lower) ∩ torus (range ∘ upperBase.upper))}
  (τ : TriangleOrientation oab obc oac Jab Jbc Jac (triangleFamilies (range ∘ upperBase.lower)
    (range ∘ upperBase.upper) (range ∘ σ.third) σ.marked σ.nearDiagonal σ.metric Jab Jbc Jac) G)
  {K : EndomorphismFamily 𝓘(ℝ, Fin (upperBase.genus + 1 - 1) → ℂ) upperBase.SymProduct}
  (hK : K ∈ triangleFamilies (range ∘ upperBase.lower) (range ∘ upperBase.upper)
    (range ∘ σ.third) σ.marked σ.nearDiagonal σ.metric Jab Jbc Jac)
  (hreg : IsTransverse K triangleVertices ![torus (range ∘ upperBase.lower),
    torus (range ∘ upperBase.upper), torus (range ∘ σ.third)])
include hσ hab hbc hac hK hreg

/-- **The triangles of the finger of the longitude** are odd in number, counted with signs, for
every transverse family. -/
theorem odd_levelCount_upper
    {x : ↥(torus (range ∘ upperBase.lower) ∩ torus (range ∘ upperBase.upper))} (hx : x.1 = xCorner)
    {y : ↥(torus (range ∘ upperBase.upper) ∩ torus (range ∘ σ.third))} (hy : y.1 = thetaCorner)
    {v : ↥(torus (range ∘ upperBase.lower) ∩ torus (range ∘ σ.third))} (hv : v.1 = vCorner) :
    Odd (τ.levelCount upperBase.basepoint K x y v 0) := by
  have hd : 0 < upperBase.genus + 1 - 1 := one_pos
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨T, hfam⟩ := id hK
  let Δ := FloerTheory.TriangleEdges.tripleData σ hd
  refine FurtherNotions.SignedEdges.odd_levelCount τ ?_ fun ψ hψ u hu => ?_
  · have hreg' := (isTransverse_iff_hasRegularTriangles Δ (i := 0) (j := 1) (l := 2) (by decide)
      (by decide) (by decide) hab hbc hac hfam (p := 4) (by norm_num) (by norm_num)).1 hreg
    have hL : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
        ((![Jab, Jbc, Jac] : Fin 3 → upperBase.StructurePath) m) :=
      Fin.forall_fin_succ.2 ⟨hab, Fin.forall_fin_succ.2 ⟨hbc, Fin.forall_fin_one.2 hac⟩⟩
    rw [hx, hy, hv]
    obtain ⟨γ, h1, h2, h3, h4, B, h5, V, g, h6, h7, h8⟩ := σ
    obtain rfl : γ = finger := hσ
    exact (triangleLevelCount_upper _ _ _ _ _ _ _ _ Δ (p := 4) (by norm_num) (by norm_num) hL hfam
      hreg' 0).trans (if_pos rfl)
  · obtain ⟨ε, hε, -, h⟩ := exists_hasTriangleSign_of_isTransverse σ hd (i := 0) (j := 1)
      (l := 2) (by decide) (by decide) (by decide) hab hbc hac τ hK hreg hψ hu
    exact hε.imp h.trans h.trans

end Upper

section Lower

variable {σ : TripleData (X := baseSphere) lowerBase} (hσ : σ.third = finger')
  {Jab Jbc Jac : lowerBase.StructurePath}
  (hab : Jab ∈ nearlySymmetricFor σ.nearDiagonal σ.metric)
  (hbc : Jbc ∈ nearlySymmetricFor σ.nearDiagonal σ.metric)
  (hac : Jac ∈ nearlySymmetricFor σ.nearDiagonal σ.metric)
  {𝒥ab 𝒥bc 𝒥ac : Set lowerBase.StructurePath}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ σ.third)) (torus (range ∘ lowerBase.lower))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ lowerBase.lower))
    (torus (range ∘ lowerBase.upper))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ σ.third)) (torus (range ∘ lowerBase.upper))}
  {G : Set ↥(torus (range ∘ σ.third) ∩ torus (range ∘ lowerBase.lower))}
  (τ : TriangleOrientation oab obc oac Jab Jbc Jac (triangleFamilies (range ∘ σ.third)
    (range ∘ lowerBase.lower) (range ∘ lowerBase.upper) σ.marked σ.nearDiagonal σ.metric
    Jab Jbc Jac) G)
  {K : EndomorphismFamily 𝓘(ℝ, Fin (lowerBase.genus + 1 - 1) → ℂ) lowerBase.SymProduct}
  (hK : K ∈ triangleFamilies (range ∘ σ.third) (range ∘ lowerBase.lower)
    (range ∘ lowerBase.upper) σ.marked σ.nearDiagonal σ.metric Jab Jbc Jac)
  (hreg : IsTransverse K triangleVertices ![torus (range ∘ σ.third),
    torus (range ∘ lowerBase.lower), torus (range ∘ lowerBase.upper)])
include hσ hab hbc hac hK hreg

/-- **The triangles of the finger of the meridian** likewise. -/
theorem odd_levelCount_lower
    {x : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ lowerBase.lower))} (hx : x.1 = lowerThetaCorner)
    {y : ↥(torus (range ∘ lowerBase.lower) ∩ torus (range ∘ lowerBase.upper))} (hy : y.1 = xCorner)
    {v : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ lowerBase.upper))} (hv : v.1 = lowerVCorner) :
    Odd (τ.levelCount lowerBase.basepoint K x y v 0) := by
  have hd : 0 < lowerBase.genus + 1 - 1 := one_pos
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨T, hfam⟩ := id hK
  let Δ := FloerTheory.TriangleEdges.tripleData σ hd
  refine FurtherNotions.SignedEdges.odd_levelCount τ ?_ fun ψ hψ u hu => ?_
  · have hreg' := (isTransverse_iff_hasRegularTriangles Δ (i := 2) (j := 0) (l := 1) (by decide)
      (by decide) (by decide) hab hbc hac hfam (p := 4) (by norm_num) (by norm_num)).1 hreg
    have hL : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
        ((![Jab, Jbc, Jac] : Fin 3 → lowerBase.StructurePath) m) :=
      Fin.forall_fin_succ.2 ⟨hab, Fin.forall_fin_succ.2 ⟨hbc, Fin.forall_fin_one.2 hac⟩⟩
    rw [hx, hy, hv]
    obtain ⟨γ, h1, h2, h3, h4, B, h5, V, g, h6, h7, h8⟩ := σ
    obtain rfl : γ = finger' := hσ
    exact (triangleLevelCount_lower _ _ _ _ _ _ _ _ Δ (p := 4) (by norm_num) (by norm_num) hL hfam
      hreg' 0).trans (if_pos rfl)
  · obtain ⟨ε, hε, -, h⟩ := exists_hasTriangleSign_of_isTransverse σ hd (i := 2) (j := 0)
      (l := 1) (by decide) (by decide) (by decide) hab hbc hac τ hK hreg hψ hu
    exact hε.imp h.trans h.trans

end Lower

end StatementNotions

end
