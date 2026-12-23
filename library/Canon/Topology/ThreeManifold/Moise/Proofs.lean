import Canon.Topology.ThreeManifold.Moise.Statements
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.Smoothing
import Canon.Topology.ThreeManifold.Moise.Proofs.PLHomeomorphism
import Canon.Topology.ThreeManifold.Moise.Proofs.Realisation
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.SmoothTriangulation
import Canon.Topology.ThreeManifold.Moise.Proofs.Whitehead.Compatible
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Moise's theorems on 3-manifolds: the proofs

A triangulated 3-manifold has vertex coordinates on a subdivision, as the link of each vertex of
such a manifold is a sphere of triangles, and so a smooth structure in which the triangulation is
of class `C¹`. Smooth structures on 3-manifolds are unique up to diffeomorphism, so two
triangulations of homeomorphic 3-manifolds become triangulations of class `C¹` of one smooth
manifold, which Whitehead's displacements make piecewise linearly compatible.

A triangulation of a 3-manifold with boundary is smoothed on its double, and the smooth structure
of a 3-manifold with boundary comes from that of its open collar extension.

## Main results

* `Manifold3.hauptvermutung_proved`
* `Manifold3.smoothability_proved`
-/

open Set Function
open Geometry (SimplicialComplex)
open Canon
open scoped Manifold ContDiff

universe u v w x

namespace Manifold3

/-- Moise's Hauptvermutung in dimension three.

Route: not Moise's piecewise linear approximation theorem. Each triangulation is smoothed by charts
built from piecewise affine coordinates on the vertex stars
(`Manifold3.exists_smoothStructure_isC1Triangulation`); the two smooth structures are identified by
the Munkres–Whitehead uniqueness theorem, proved by torus-trick handle straightening
(`Manifold3.munkresWhitehead_nonempty_diffeomorph_proved`); Whitehead's theorem on triangulations
of class `C¹` (`Canon.IsC1Triangulation.exists_compatible`) then gives isomorphic subdivisions
(`Geometry.SimplicialComplex.exists_isomorphic_subdivisions_of_facewise`). -/
theorem hauptvermutung_proved {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {N : Type v}
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (e : M ≃ₜ N)
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type x} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (T : SpaceTriangulation M E) (S : SpaceTriangulation N F) :
    (∃ (K' : Geometry.SimplicialComplex ℝ E) (L' : Geometry.SimplicialComplex ℝ F),
      K'.IsStarFinite ∧ L'.IsStarFinite ∧ K'.IsSubdivisionOf T.complex ∧
        L'.IsSubdivisionOf S.complex ∧
        PreAbstractSimplicialComplex.IsIsomorphic K'.toPreAbstractSimplicialComplex
          L'.toPreAbstractSimplicialComplex) ∧
      ∃ f : T.complex.space ≃ S.complex.space, Geometry.SimplicialComplex.IsPLHomeomorphism f := by
  rcases isEmpty_or_nonempty M with hM | hM
  · -- both complexes are empty
    have hK : T.complex.space = ∅ := eq_empty_of_forall_notMem fun x hx =>
      hM.elim (T.homeo ⟨x, hx⟩)
    have : WeaklyLocallyCompactSpace M := ⟨fun x => hM.elim x⟩
    have hL : S.complex.space = ∅ := eq_empty_of_forall_notMem fun x hx =>
      hM.elim (e.symm (S.homeo ⟨x, hx⟩))
    have hKe : T.complex.faces = ∅ := eq_empty_of_forall_notMem fun s hs => by
      obtain ⟨v, hv⟩ := T.complex.nonempty_of_mem_faces hs
      exact hK.subset (T.complex.convexHull_subset_space hs (subset_convexHull ℝ _ hv))
    refine SimplicialComplex.exists_isomorphic_subdivisions_of_facewise (τ := fun _ => (0 : F))
      T.isStarFinite (hKe ▸ countable_empty) (hK ▸ hL ▸ bijOn_empty _) ?_ ?_ ?_
    · simp [hKe]
    · simp [hKe]
    · simp [hKe]
  have : Nonempty N := hM.map e
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨f, hf, hfc, hff, -⟩ := T.exists_map
  obtain ⟨g, hg, hgc, hgf, -⟩ := S.exists_map
  obtain ⟨cs, hcs, hf'⟩ := exists_smoothStructure_isC1Triangulation hf hfc hff
  obtain ⟨cs', hcs', hg'⟩ := exists_smoothStructure_isC1Triangulation hg hgc hgf
  let := cs
  let := cs'
  obtain ⟨Ψ⟩ := munkresWhitehead_nonempty_diffeomorph_proved (M := N) (N := M) e.symm
  obtain ⟨Φ, Γ, hΦ, hΓ, hcomp⟩ := hf'.exists_compatible isC1Atlas_maximalAtlas
    (fun p => ⟨_, IsManifold.chart_mem_maximalAtlas p, mem_chart_source _ p⟩)
    (isC1Triangulation_comp_diffeomorph hg' Ψ)
  set f₁ : E → M := Φ ∘ f
  set g₁ : F → M := Γ ∘ Ψ ∘ g
  set τ : E → F := fun z => invFunOn g₁ S.complex.space (f₁ z)
  have hg₁ : ∀ p, invFunOn g₁ S.complex.space p ∈ S.complex.space ∧
      g₁ (invFunOn g₁ S.complex.space p) = p := fun p =>
    invFunOn_pos (hΓ.bijOn.surjOn (mem_univ p))
  refine SimplicialComplex.exists_isomorphic_subdivisions_of_facewise (τ := τ) T.isStarFinite
    (countable_faces hff) ⟨fun z _ => (hg₁ _).1, fun y hy z hz h => hΦ.bijOn.injOn hy hz ?_,
      fun y hy => ?_⟩ (fun s hs => ?_) (fun s hs => ?_) fun t ht => ?_
  · rw [← (hg₁ (f₁ y)).2, ← (hg₁ (f₁ z)).2]
    exact congrArg g₁ h
  · obtain ⟨z, hz, hzy⟩ := hΦ.bijOn.surjOn (mem_univ (g₁ y))
    exact ⟨z, hz, hΓ.bijOn.injOn (hg₁ _).1 hy ((hg₁ _).2.trans hzy)⟩
  · simpa using hcomp s hs
  · refine (hΓ.finite_meet _ ((s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
      (hΦ.continuousOn s hs))).subset ?_
    rintro t ⟨ht, _, ⟨z, hz, rfl⟩, hzt⟩
    exact ⟨ht, f₁ z, ⟨τ z, hzt, (hg₁ _).2⟩, mem_image_of_mem f₁ hz⟩
  · refine (hΦ.finite_meet _ ((t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
      (hΓ.continuousOn t ht))).subset ?_
    rintro s ⟨hs, _, ⟨z, hz, rfl⟩, hzt⟩
    exact ⟨hs, f₁ z, mem_image_of_mem f₁ hz, τ z, hzt, (hg₁ _).2⟩

/-- Smoothability in dimension three.

Route: the source has part (1), for compact manifolds, from the smoothing theory of Munkres and of
Hirsch and Mazur, the connectivity of `PL / O` (Munkres, Cerf, Kervaire and Milnor) and obstruction
theory; part (2) would then rest on Moise's triangulation theorem.
Departure: none of these is used. A triangulation is smoothed on its double
(`Manifold3.exists_compatibleSmoothing`): piecewise affine coordinates on the vertex stars,
flattening the boundary, give charts smoothed along the edges and across the triangles, in which a
subdivision is smoothly immersed; this needs only that the triangulated space is a manifold. An
arbitrary manifold is smoothed without triangulating it
(`Manifold3.exists_smoothStructure_halfSpace`): the smooth structure of its boundary surface times a
line is extended over the open collar extension chart by chart, and the manifold is a smooth domain
in it. -/
theorem smoothability_proved :
    (∀ {M : Type u} [TopologicalSpace M], TopManifold.IsTopologicalManifold 3 M →
      ∀ {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : SpaceTriangulation M E),
        T.complex.IsLocallyPLBall 3 →
          ∃ cs : ChartedSpace (EuclideanHalfSpace 3) M,
            letI := cs
            IsManifold (𝓡∂ 3) ∞ M ∧ T.IsCompatibleSmoothing (𝓡∂ 3)) ∧
    ∀ {M : Type u} [TopologicalSpace M], TopManifold.IsTopologicalManifold 3 M →
      ∃ cs : ChartedSpace (EuclideanHalfSpace 3) M,
        letI := cs
        IsManifold (𝓡∂ 3) ∞ M :=
  ⟨fun hM _ _ _ T _ => exists_compatibleSmoothing hM T,
    fun hM => exists_smoothStructure_halfSpace hM⟩

end Manifold3
