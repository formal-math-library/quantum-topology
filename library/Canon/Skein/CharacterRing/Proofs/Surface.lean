/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.CharacterRing.Isomorphism
import Canon.Lemmas.Skein.CharacterRing.SurfaceAssembly
import Canon.Lemmas.Surface.FundamentalGroupReduced
import Canon.Skein.CharacterRing.Statements

/-!
# The skein algebra at `A = -1` of a surface and its ring of invariants: proof

For a compact connected oriented surface `F`, the skein algebra over `ℂ` at `A = -1` is isomorphic
to the skein algebra of the group `π₁(F, x)`, which has no nilpotent elements
(`Surface.isReduced_groupSkeinAlgebra_fundamentalGroup`) and is therefore the ring of invariant
regular functions on the representations of `π₁(F, x)` in `SL₂(ℂ)`.

* `Skein.exists_skeinAlgebra_neg_one_equiv_invariantRing_proved`: the isomorphism for surfaces.
-/

open scoped Manifold ContDiff

namespace Skein

/- In the file of statements the manifold structure of the factor `ℝ` of a thickened surface is
found through the additive structure of `ℝ` and its charted space structure over itself.  The
priority of these instances is raised here, so that the statement below elaborates to the same
term. -/
attribute [local instance 2000] chartedSpaceSelf ContMDiffAdd.toIsManifold

/-- **Bullock–Przytycki–Sikora isomorphism for surfaces** (Sikora, Corollary 52); proved.  Let
`F` be a compact connected oriented surface, possibly with boundary.  The skein algebra of the
group `π₁(F, x)` is isomorphic to the ring of conjugation-invariant regular functions on the set
of representations of `π₁(F, x)` in `SL₂(ℂ)`, the class of `g` going to the trace function of
`g`; and there is an isomorphism of algebras from the Kauffman bracket skein algebra of `F` over
`ℂ` at `A = -1` onto that ring which sends every framed link of the thickened surface with `k`
components, whose core curves project to loops of `F` representing `γ 0, …, γ (k-1)`, to
`(-1) ^ k` times the product of the trace functions of the `γ i`.

Route: Sikora's proof cites four results.
(1) [PS2, Theorem 7.1], the map `φ` from the skein algebra of a group to the invariant regular
functions on its representations, an isomorphism when the universal character ring is reduced:
`CharacterVariety.GroupSkeinAlgebra.equivCharRing`, the isomorphism with the universal
character ring, followed by the map (14) of his Section 12, which is onto with kernel the
nilradical (`CharacterVariety.charRingToInvariantRing_surjective`,
`CharacterVariety.ker_charRingToInvariantRing`), for the finitely generated group `π₁(F, x)`
(`SemilocallySimplyConnected.fundamentalGroup_fg`).  The two are put together in
`CharacterVariety.GroupSkeinAlgebra.exists_algEquiv_invariantRing_of_isReduced`.
(2) [PS2, Theorem 2.8], the isomorphism of the skein module at `A = -1` with the skein algebra
of the fundamental group, for the 3-manifold `F × ℝ`:
`Skein.exists_linearEquiv_groupSkeinAlgebra`.  It respects the stacking product
(`Skein.KCF.map_mul_of_isUnionAlgebra`), and `π₁(F × ℝ)` is `π₁(F)` by the projection
(`FundamentalGroup.fstMulEquiv`, `FundamentalGroup.RepresentsLoop.fstMulEquiv_symm`).
(3) His Corollary 40 with [RBC]: the universal character ring of a surface group is reduced,
`Surface.isReduced_groupSkeinAlgebra_fundamentalGroup`.  Departure: Sikora deduces this from
the absence of zero divisors in the ring of invariants.  Here the fundamental group of a closed
oriented surface has the standard presentation
(`Surface.nonempty_fundamentalGroup_standard_mulEquiv`), and in genus at least two the
coordinate ring of the representations of that group is reduced
(`CharacterVariety.isReduced_quotient_presentedRelations_surfaceRelator`): its equations
satisfy the Jacobian criterion for complete intersections
(`MvPolynomial.isReduced_quotient_span_of_jacobian`, with
`CharacterVariety.surjective_jacobian_surfaceEquations` and
`CharacterVariety.exists_isWeaklyRegular_forall_eval_eq_zero`).  So the skein algebra of the
group is reduced (`CharacterVariety.isReduced_groupSkeinAlgebra_surfaceRelator`).
Irreducibility is not used.
(4) [PS1, Theorem 3.3], the torus:
`CharacterVariety.isReduced_groupSkeinAlgebra_surfaceRelator_of_le_one`, for the standard
presentations of genus at most one, whose groups are commutative.
Departure: the corollary is printed for closed surfaces, and the statement allows a boundary.
Every finite system of relations among classes of the skein algebra of `π₁(F, x)` is the image
of one in a group which is a retract of the fundamental group of a closed oriented surface
(`Surface.exists_factor_closed_retract`, `BordismB.exists_fundamentalGroup_mulEquiv_standard`),
so that the skein algebra of `π₁(F, x)` is reduced with those of the closed surfaces
(`CharacterVariety.GroupSkeinAlgebra.isReduced_of_forall_freeGroup_factor`,
`CharacterVariety.GroupSkeinAlgebra.isReduced_of_retract`).
The parts are put together in `Skein.exists_algEquiv_invariantRing_of_isReduced`. -/
theorem exists_skeinAlgebra_neg_one_equiv_invariantRing_proved
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2)
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F]
    [T2Space F] [CompactSpace F] [ConnectedSpace F]
    (o : Manifold.Orientation J F) (x : F) :
    (∃ φ : CharacterVariety.GroupSkeinAlgebra ℂ (FundamentalGroup F x) ≃ₐ[ℂ]
        CharacterVariety.invariantRing (FundamentalGroup F x),
      ∀ g : FundamentalGroup F x,
        (φ (CharacterVariety.GroupSkeinAlgebra.of ℂ g) :
            (FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) =
          CharacterVariety.traceFun Matrix.SpecialLinearGroup.coeMonoidHom g) ∧
    ∃ ψ : SkeinModule (thickenedOrientation o) ℂ (-1) ≃ₐ[ℂ]
        CharacterVariety.invariantRing (FundamentalGroup F x),
      ∀ (k : ℕ) (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (c : Fin k → C(Circle, F × ℝ)),
        L.HasCores c → ∀ γ : Fin k → FundamentalGroup F x,
          (∀ i, FundamentalGroup.RepresentsLoop (γ i) (ContinuousMap.fst.comp (c i))) →
          (ψ (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L) :
              (FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) =
            (-1) ^ k * ∏ i, CharacterVariety.traceFun Matrix.SpecialLinearGroup.coeMonoidHom
              (γ i) :=
  exists_algEquiv_invariantRing_of_isReduced hE o x
    (Surface.isReduced_groupSkeinAlgebra_fundamentalGroup hE o x)

end Skein
