/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.SkeinCharRingInjective
import Canon.Lemmas.Skein.CharacterRing.SignAssembly
import Canon.Lemmas.Skein.LinkingSign.Sign
import Canon.Skein.CharacterRing.Statements

/-!
# The skein module at `A = ±1` and the character ring: proof

Let `M` be a connected oriented 3-manifold.  Its skein module over `ℂ` at `A = -1` is isomorphic to
the universal `SL₂`-character ring of `π₁(M, x)` by a map which carries disjoint unions to products.
At `A = 1` this follows through a sign `s` of the framed links of `M` which changes when a crossing
is smoothed (`Skein.exists_sign_framedLink`): the map `[L] ↦ s L • [L]` is an isomorphism of the
skein module at `A = 1` with the one at `A = -1`
(`Skein.exists_skeinModule_equiv_charRing_of_sign`).

* `Skein.exists_skeinModule_equiv_charRing_of_eq_one_or_eq_neg_one_proved`: the isomorphism with the
  universal character ring at `A = 1` and at `A = -1`.

The proofs of the other statements of `Canon.Skein.CharacterRing.Statements` are in the folder
`Canon.Skein.CharacterRing.Proofs`.
-/

open scoped Manifold ContDiff

namespace Skein

/- In the file of statements, `Mathlib.Order.CompletePartialOrder` is not imported, and the
order of `Set M` in `Disjoint (L : Set M) L'` is not found through its instances.  Their
priority is lowered here, so that the statement below elaborates to the same term. -/
attribute [local instance 10] CompletePartialOrder.toPartialOrder
  CompletePartialOrder.toOrderBot

/-- **Bullock–Przytycki–Sikora isomorphism at `A = ±1`** (Przytycki–Sikora); proved.  Let `M` be
a connected oriented 3-manifold and let `A` be `1` or `-1`.  There is a linear isomorphism `ψ`
of the Kauffman bracket skein module of `M` over `ℂ` at `A` onto the universal `SL₂`-character
ring of `π₁(M, x)` over `ℂ`, the ring of invariants of the universal representation ring, which
sends the empty link to `1` and the union of two disjoint framed links to the product of their
images: disjoint union becomes the product of a commutative algebra on the skein module, and
`ψ` is an isomorphism of algebras.

Route: the source refers to Bullock and to Przytycki and Sikora (2000).
(1) At `A = -1` this is the theorem of Przytycki and Sikora, the composite of their Theorems 2.8
and 7.1, by three lemmas which also give
`Skein.exists_skeinModule_neg_one_equiv_charRing_proved`:
`Skein.exists_linearEquiv_groupSkeinAlgebra`,
`CharacterVariety.GroupSkeinAlgebra.toCharRing_injective` and
`Skein.exists_linearEquiv_charRing_of_exists_linearEquiv`.
(2) At `A = 1` the skein module is identified with the one at `A = -1` by Barrett's change of
sign (Barrett, *Skein spaces and spin structures*, 1999): for a sign `s` of framed links which
is invariant under isotopy, changes when a crossing is replaced by either of its smoothings and
does not change when a trivial framed knot is added, `[L] ↦ s L • [L]` is an isomorphism of the
skein modules with the parameters `A` and `-A` (`Skein.SkeinModule.signEquiv`); if `s` is
multiplicative for disjoint unions, the composite with the isomorphism of (1) again carries
disjoint unions to products (`Skein.exists_skeinModule_equiv_charRing_of_sign`).
Departure: Barrett's sign comes from a spin structure of `M`.  No spin structure is used here;
the sign (`Skein.exists_sign_framedLink`) is built from linking numbers modulo two.
(a) A framed link which is null-homologous modulo two has a push-off sign
(`Skein.FramedLink.pushOffSign`), the parity of the linking number of the link with its push-off
along the bands.  It is read on a transport of signs along the paths of the complement of the
centre lines which does not extend over any of them (`Skein.IsLinkingTransport`); such a
transport exists (`Skein.FramedLink.IsNull.exists_isLinkingTransport`), and the sign depends
neither on it nor on the bands (`Skein.FramedLink.pushOffSign_eq`).
(b) On these links the push-off sign is invariant under isotopy
(`Skein.FramedLink.IsotopicB.pushOffSign_eq`), changes when a crossing is smoothed
(`Skein.IsSkeinTriple.pushOffSign_eq`), does not change when a trivial framed knot is added
(`Skein.IsTrivialUnion.pushOffSign_eq`), is multiplicative for disjoint unions
(`Skein.FramedLink.pushOffSign_union`) and is `1` on the union of two parallel copies of a
framed link (`Skein.FramedLink.pushOffSign_double`).
(c) A sign of the null-homologous links with these properties extends to all framed links
(`Skein.exists_sign_of_linkingSign`): the class of a link modulo two is
`Skein.FramedLink.modTwoClass`; a framed knot is fixed in every class; the sign of a link is the
push-off sign of its union with a thin copy of the knot of its class, after an isotopy moving
the link off that knot; and the defect of multiplicativity of this sign, a symmetric two-cocycle
on the group of classes which is constant on the diagonal, is a coboundary up to that constant
(`CommGroup.exists_eq_mul_mul_of_symmetric_cocycle`), so that a cochain corrects the sign.
Second countability makes `M` sigma-compact, which (c) uses to move the ball of a skein triple
off the fixed knots. -/
theorem exists_skeinModule_equiv_charRing_of_eq_one_or_eq_neg_one_proved
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : Module.finrank ℝ E = 3)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (o : Manifold.Orientation I M) (x : M) (A : ℂˣ) (hA : A = 1 ∨ A = -1) :
    ∃ ψ : SkeinModule o ℂ A ≃ₗ[ℂ] CharacterVariety.CharRing ℂ (FundamentalGroup M x),
      ψ (SkeinModule.mk o ℂ A ∅) = 1 ∧
      ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) L' →
        (L'' : Set M) = (L : Set M) ∪ (L' : Set M) →
        ψ (SkeinModule.mk o ℂ A L'') =
          ψ (SkeinModule.mk o ℂ A L) * ψ (SkeinModule.mk o ℂ A L') := by
  obtain ⟨s, hiso, hflip, htriv, hunion⟩ := exists_sign_framedLink o hE
  exact exists_skeinModule_equiv_charRing_of_sign o hE x s hiso hflip htriv hunion A hA

end Skein
