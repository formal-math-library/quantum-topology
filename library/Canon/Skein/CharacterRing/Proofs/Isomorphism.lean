/-
Proof: the skein module at `A = -1` and the universal character ring.
-/
import Canon.Skein.CharacterRing.Statements
import Canon.Lemmas.CharacterVariety.SkeinCharRingInjective
import Canon.Lemmas.Skein.CharacterRing.Assembly
import Canon.Lemmas.Skein.CharacterRing.Isomorphism

/-!
# The skein module at `A = -1` and the universal character ring: proof

* `Skein.exists_skeinModule_neg_one_equiv_charRing_proved`: the isomorphism of the skein module
  at `A = -1` of a connected oriented 3-manifold with the universal `SL₂`-character ring of its
  fundamental group.
-/

open scoped Manifold ContDiff LaurentPolynomial TensorProduct

namespace Skein

/- In the file of statements, `Mathlib.Order.CompletePartialOrder` is not imported, and the
order of `Set M` in `Disjoint (L : Set M) L'` is not found through its instances.  Their
priority is lowered here, so that the statements below elaborate to the same terms. -/
attribute [local instance 10] CompletePartialOrder.toPartialOrder
  CompletePartialOrder.toOrderBot

/-- **Bullock–Przytycki–Sikora isomorphism** (Przytycki–Sikora, as recalled by Detcherry,
Kalfagianni and Sikora); proved.  Let `M` be a connected oriented 3-manifold and `S₋₁(M)` the
tensor product of its skein module over `ℤ[A, A⁻¹]` with `ℂ`, where `A` acts on `ℂ` as `-1`.
There is a linear isomorphism `ψ` of `S₋₁(M)` onto the universal `SL₂`-character ring of
`π₁(M, x)` over `ℂ` which sends the empty link to `1`, the union of two disjoint framed links
to the product of their images, and a framed link with `k` components, whose core curves
represent `γ 0, …, γ (k-1)`, to `(-1) ^ k` times the product of the traces of the `γ i`.

Route: the source quotes Przytycki and Sikora (2000), where the isomorphism is the composite
of three results of that paper.
(1) Fact 2.7, the change of coefficients of the skein module: `Skein.SkeinModule.baseChangeEquiv`,
used as `Skein.SkeinModule.exists_baseChangeEquiv_of_eq` for `ℤ[A, A⁻¹] → ℂ`, `A ↦ -1`.
(2) Theorem 2.8, the isomorphism of the skein module at `A = -1` with the skein algebra of the
group `π₁(M, x)`, a framed knot going to `-[γ]`: `Skein.exists_linearEquiv_groupSkeinAlgebra`.
Departure: the paper refers for it to Lemmas 1.3 and 1.5 of an earlier paper of its authors;
here the map is `Skein.exists_linearMap_traceLike` for the classes `[γ]`, and its inverse is
defined on the products `[g₁] ⋯ [gₖ]` (`Skein.exists_linearEquiv_groupSkeinAlgebra_of`) from
four facts: every finite family of elements of the group is represented by the core curves of
a framed link (`Skein.Homotopy.exists_hasCores_representsLoop`); framed links with freely
homotopic core curves have the same class at `A = -1`
(`Skein.Homotopy.mk_eq_of_hasCores_of_homotopic`, by moves of an arc of a core curve inside a
chart, across which the class does not change since the two smoothings of a crossing enter the
skein relation at `A = -1` with the same coefficient); a trivial component multiplies the class
by `-2` (`Skein.exists_hasCoreClasses_one_cons_neg_one`); and there are framed links with core
classes `g, h, s`, then `g h, s` and `g h⁻¹, s`, forming a skein triple
(`Skein.Homotopy.exists_hasCoreClasses_skein_triple`).
(3) Theorem 7.1, the isomorphism of the skein algebra of a group with its universal character
ring, `[g]` going to the trace of the universal matrix of `g`:
`CharacterVariety.GroupSkeinAlgebra.toCharRing_injective` and
`CharacterVariety.GroupSkeinAlgebra.toCharRing_surjective`.  Departure: the paper deduces it
from Proposition 9.1 of Brumfiel and Hilden and from its Theorem 3.2; here surjectivity is the
generation of the invariants of `2 × 2` matrices by traces
(`CharacterVariety.CharRing.adjoin_range_tr`), and injectivity comes from a representation in
`SL₂` of a ring extension whose trace is the class `[g]`
(`FormalCovariants.exists_rep_of_isTraceLike`).
The composite is `Skein.exists_tensor_linearEquiv_charRing_of_exists_linearEquiv`.  Second
countability of `M` is not used. -/
theorem exists_skeinModule_neg_one_equiv_charRing_proved
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : Module.finrank ℝ E = 3)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (o : Manifold.Orientation I M) (x : M) :
    letI : Algebra ℤ[T;T⁻¹] ℂ := (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1)).toAlgebra
    ∃ ψ : ℂ ⊗[ℤ[T;T⁻¹]] SkeinModule o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit ≃ₗ[ℂ]
        CharacterVariety.CharRing ℂ (FundamentalGroup M x),
      ψ (1 ⊗ₜ SkeinModule.mk o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit ∅) = 1 ∧
      (∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) L' →
        (L'' : Set M) = (L : Set M) ∪ (L' : Set M) →
        ψ (1 ⊗ₜ SkeinModule.mk o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit L'') =
          ψ (1 ⊗ₜ SkeinModule.mk o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit L) *
            ψ (1 ⊗ₜ SkeinModule.mk o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit L')) ∧
      ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
        ∀ γ : Fin k → FundamentalGroup M x,
          (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
          ψ (1 ⊗ₜ SkeinModule.mk o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit L) =
            (-1) ^ k * ∏ i, CharacterVariety.CharRing.tr ℂ (FundamentalGroup M x) (γ i) :=
  exists_tensor_linearEquiv_charRing_of_exists_linearEquiv o x
    (exists_linearEquiv_groupSkeinAlgebra o hE x)
    (CharacterVariety.GroupSkeinAlgebra.toCharRing_injective ℂ (FundamentalGroup M x))

end Skein
