/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Bigon.Basic
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Basis
import Canon.Bridge.Proofs.MullerBasisProof.Reduction.Assembly
import Canon.Skein.MullerBasis.Statements

/-!
# Müller's basis of the reduced stated skein algebra: proof

A connected punctured bordered surface with boundary is the monogon, the bigon or the glued space
of the triangles of a smooth ideal triangulation; on each of these the basis is found directly,
and on a surface without boundary it is the basis of simple closed diagrams.
-/

open scoped Manifold ContDiff

universe u

namespace Skein

/-- **Müller's basis theorem** (Proposition 2.13 of Karuo and Korinman): the proof.

Route: the published proof finds a bijection with the basis of Theorem 2.10 (Costantino and Lê's
simple increasing diagrams without bad arcs) by the skein relation (2) and Lemma 2.14 (a diagram
with a bad arc vanishes). Departure: Theorem 2.10 and the bijection with that basis are not used.
The connected surfaces with boundary are, up to a diffeomorphism, the monogon, the bigon and the
glued spaces of triangles
(`Surface.IsPuncturedBordered.exists_idealTriangulation_isSmooth_or_halfPlane`,
`Skein.ReducedStatedSkein.mullerBasis_basis_of_cases`); the first two are computed
(`Skein.ReducedStatedSkein.mullerBasis_basis_halfPlane`,
`Skein.ReducedStatedSkein.mullerBasis_basis_puncturedHalfPlane`). On a glued space the plus
diagrams are independent by the leading monomials of the quantum trace
(`Skein.linearIndependent_ofStatedSkein_mk_of_isPlusNormal`), and a diagram of the basis is a
unit times a product of corner arcs with the states `-` and a plus diagram
(`Skein.IsCornerClasses.exists_decomposition`). These products form a basis
(`Skein.IsCornerFamily.span_cornerProduct_eq_top`,
`Skein.IsCornerClasses.mullerBasis_basis`), the corner classes and their inverses, Lemma 2.11,
being `Skein.exists_isCornerClasses` and `Skein.exists_cornerArc_mul_mem_orbit_one`. Lemma 2.14
enters only through the bad arcs being zero in the quotient. Departure: a surface without
boundary is treated by the skein module of the thickened surface
(`Skein.exists_algHom_bijective_skeinModule_coarseStatedSkein`,
`Skein.exists_basis_curveClass_smoothMulticurveClass`). -/
theorem mullerBasis_linearIndependent_and_span_proved {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : Surface.IsPuncturedBordered o ∨
      (CompactSpace S ∧ T2Space S ∧ (𝓡∂ 2).boundary S = ∅))
    (R : Type*) [CommRing R] (r : Rˣ) :
    LinearIndependent R
        (fun x : ReducedStatedSkein.mullerBasis o R r => (x : ReducedStatedSkein o R r)) ∧
      Submodule.span R (ReducedStatedSkein.mullerBasis o R r) = ⊤ :=
  ReducedStatedSkein.mullerBasis_basis_of_cases r
    (fun _ _ _ _ _ hsurj => ReducedStatedSkein.mullerBasis_basis_idealRealization hsurj R r)
    (ReducedStatedSkein.mullerBasis_basis_puncturedHalfPlane r) o (hS.imp_right fun h => h.2)

end Skein
