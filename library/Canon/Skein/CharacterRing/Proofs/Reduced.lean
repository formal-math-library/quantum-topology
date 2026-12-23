/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.SurfaceCharacters.Surfaces
import Canon.Lemmas.Skein.CharacterRing.SurfaceReduced
import Canon.Skein.CharacterRing.Statements

/-!
# The character ring of a surface group is reduced: proof

The skein algebra over `ℂ` of the group of a compact connected surface has no zero divisors if the
surface is orientable, or if its Euler characteristic is even and negative
(`FurtherNotions.SurfaceCharacters.isDomain_groupSkeinAlgebra_fundamentalGroup`).  The consequences for
the character ring and for the skein algebra of the surface are in
`Skein.isReduced_charRing_and_skeinModule_of_isReduced`.

* `Skein.isReduced_charRing_fundamentalGroup_surface_proved`: the character ring is reduced, and the
  character variety irreducible.
-/

open scoped Manifold ContDiff

namespace Skein

/- In the file of statements the manifold structure of the factor `ℝ` of a thickened surface is
found through the additive structure of `ℝ` and its charted space structure over itself.  The
priority of these instances is raised here, so that the statement below elaborates to the same
term. -/
attribute [local instance 2000] chartedSpaceSelf ContMDiffAdd.toIsManifold

/-- **The character ring of a surface group is reduced** (Przytycki–Sikora, Theorem 7.3 (4) and
Corollary 7.4); proved.  Let `S` be a compact connected surface, possibly with boundary, which
is orientable, or non-orientable with even negative Euler characteristic, and let
`π = π₁(S, x)`.  The universal `SL₂`-character ring of `π` over `ℂ` has no nilpotent element
other than `0`; neither has the skein algebra of the group `π` over `ℂ`, which is therefore
isomorphic to the ring of regular functions on the set of characters of `π`, the class of `g`
going to the function `χ ↦ χ(g)`.  This ring is an integral domain, so that the character variety
of `π` is irreducible.  For every orientation of `S`, the Kauffman bracket skein algebra of `S`
over `ℂ` at `A = -1` has no nilpotent element other than `0` either.

Route: Przytycki and Sikora read off case (4) of their Theorem 7.3 and Corollary 7.4 from their
Theorem 4.7, and the isomorphisms from their Theorem 7.1 and the discussion before Theorem 7.3.
(1) Theorem 4.7, by which the skein algebra of such a surface over a ring without zero divisors
has no zero divisors: `FurtherNotions.SurfaceCharacters.isDomain_groupSkeinAlgebra_fundamentalGroup`,
for the skein algebra over `ℂ` of the group `π`.  Departure: the source leaves the proof to a later
paper, where it rests on Dehn's description of the curves on a surface.  Here it rests on the
representations of `π` in `SL₂(ℂ)`.
(a) The group of a closed surface has one relator, a product of commutators and squares of
distinct generators (`Surface.exists_retract_surfaceRelator` for an orientable surface, otherwise
`Surface.exists_closedType` and `Surface.IsCircleGluing.exists_mulEquiv_presentedGroup`).  If there
are at least four generators, one of the factors may be taken to be a commutator `[a, b]`
(`FurtherNotions.SurfaceCharacters.exists_comm_of_isQuadraticSystem`), and the equations of the
representations generate a prime ideal
(`FurtherNotions.SurfaceCharacters.isPrime_span_quadraticEquations`).  Indeed this ideal is radical by
the Jacobian criterion
(`CharacterVariety.isReduced_quotient_presentedRelations_quadraticWord`); the representations at
which the matrices of `a` and `b` do not commute are an irreducible set
(`FurtherNotions.SurfaceCharacters.eq_zero_or_eq_zero_of_mul`), and they are dense
(`FurtherNotions.SurfaceCharacters.mem_span_of_forall_not_commute`).  The skein algebra of the group
lies in the quotient by this ideal
(`FurtherNotions.SurfaceCharacters.isDomain_groupSkeinAlgebra_of_isPrime`).
(b) Fewer generators are left only for the sphere and the torus, by the condition on the Euler
characteristic; their groups are commutative
(`FurtherNotions.SurfaceCharacters.isDomain_of_uniqueProds`).
(c) The group of a surface with boundary is a retract of a free group of finite rank
(`FurtherNotions.SurfaceCharacters.isDomain_groupSkeinAlgebra_of_notMem_interior`), which is a retract
of the group of a closed orientable surface
(`FurtherNotions.SurfaceCharacters.isDomain_groupSkeinAlgebra_freeGroup`).
(2) Theorem 7.1, the isomorphism of the skein algebra of a group with its universal character
ring: `CharacterVariety.GroupSkeinAlgebra.equivCharRing`, which carries the reducedness to the
character ring.
(3) The discussion before Theorem 7.3, by which the ring of regular functions on the set of
characters is the quotient of the skein algebra of the group by its nilradical, `[g]` going to
`τ_g`: `CharacterVariety.GroupSkeinAlgebra.exists_algEquiv_characterCoordinateRing_of_isReduced`,
for the finitely generated group `π₁(S, x)`.  With (1) it gives Corollary 7.4,
`FurtherNotions.SurfaceCharacters.isDomain_characterCoordinateRing_fundamentalGroup`.
(4) The skein algebra of `S` at `A = -1` is, for every orientation of `S`, isomorphic to a ring
of functions on the representations of `π₁(S, x)` in `SL₂(ℂ)`, which has no nilpotent elements:
`Skein.exists_algEquiv_invariantRing_of_isReduced`, resting on the isomorphism of the skein
module at `A = -1` with the skein algebra of the group (Theorem 2.8 of the same paper,
`Skein.exists_linearEquiv_groupSkeinAlgebra`).
The parts about reducedness are put together in
`Skein.isReduced_charRing_and_skeinModule_of_isReduced`. -/
theorem isReduced_charRing_fundamentalGroup_surface_proved
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2)
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S]
    [T2Space S] [CompactSpace S] [ConnectedSpace S] (x : S)
    (hS : Manifold.IsOrientableB J S ∨ (¬ Manifold.IsOrientableB J S ∧
      Even (AlgebraicTopology.eulerCharacteristic S) ∧
      AlgebraicTopology.eulerCharacteristic S < 0)) :
    IsReduced (CharacterVariety.CharRing ℂ (FundamentalGroup S x)) ∧
    IsReduced (CharacterVariety.GroupSkeinAlgebra ℂ (FundamentalGroup S x)) ∧
    (∃ φ : CharacterVariety.GroupSkeinAlgebra ℂ (FundamentalGroup S x) ≃ₐ[ℂ]
        CharacterVariety.characterCoordinateRing (FundamentalGroup S x),
      ∀ g : FundamentalGroup S x,
        (φ (CharacterVariety.GroupSkeinAlgebra.of ℂ g) :
            CharacterVariety.characterSet (FundamentalGroup S x) → ℂ) =
          CharacterVariety.traceFunction g) ∧
    IsDomain (CharacterVariety.characterCoordinateRing (FundamentalGroup S x)) ∧
    ∀ o : Manifold.Orientation J S, IsReduced (SkeinModule (thickenedOrientation o) ℂ (-1)) := by
  have hS' := hS.imp_right And.right
  have hdom := FurtherNotions.SurfaceCharacters.isDomain_groupSkeinAlgebra_fundamentalGroup hE x hS'
  obtain ⟨hchar, hgroup, hiso, hskein⟩ :=
    isReduced_charRing_and_skeinModule_of_isReduced (J := J) hE x inferInstance
  exact ⟨hchar, hgroup, hiso,
    FurtherNotions.SurfaceCharacters.isDomain_characterCoordinateRing_fundamentalGroup hE x hS', hskein⟩

end Skein
