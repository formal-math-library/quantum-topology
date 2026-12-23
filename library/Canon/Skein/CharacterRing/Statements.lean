/-
The skein module at `A = -1` and the `SL₂(ℂ)`-character ring of the fundamental group.
-/
import Canon.AffineVariety.Coordinates
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.CharacterVariety.CharRing
import Canon.CharacterVariety.Character
import Canon.CharacterVariety.GroupSkein
import Canon.CharacterVariety.InvariantRing
import Canon.CharacterVariety.TraceAlgebra
import Canon.FundamentalGroup.FreeLoop
import Canon.Skein.Algebra
import Canon.Skein.Cores
import Canon.Skein.Module
import Canon.Skein.UnionAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# The skein module at `A = ±1` and the character ring

Statements of the theorem of Bullock and of Przytycki and Sikora, in the forms given by several
authors.  For a connected oriented 3-manifold `M`, the Kauffman bracket skein module of `M` over
`ℂ` at `A = -1` is, with the product given by the disjoint union of links, a commutative algebra,
and it is isomorphic to the coordinate ring of the `SL₂(ℂ)`-character scheme of the fundamental
group of `M`.  The isomorphism sends a link to the product of the trace functions of its
components, each with the sign `-1`.  For a thickened surface the character ring is reduced, so
that the skein module is also the ring of regular functions on the character variety.

A 3-manifold is a Hausdorff, second countable smooth manifold modelled on a real vector space of
dimension three, with or without boundary; a surface is the same in dimension two.  For an
oriented surface `F` the thickened surface is `F × ℝ` with the orientation
`Skein.thickenedOrientation`, and its skein module with the stacking product
`Skein.SkeinAlgebra.mul` is the skein algebra of `F`.  Fundamental groups are taken at any base
point `x`.

For a 3-manifold the product of the skein module at `A = ±1` is the one induced by disjoint
union.  It is expressed through an isomorphism: a linear isomorphism onto a commutative algebra
which sends the empty link to `1` and the union of two disjoint links to the product of their
images carries the product of the algebra back to a product on the skein module for which the
product of disjoint links is their union.  Where the algebra is the character ring these two
conditions are written out, for the skein module at `A = -1` obtained from the module over
`ℤ[A, A⁻¹]` by change of coefficients on the classes `1 ⊗ [L]`; where the algebra is not given in
advance they are the property `Skein.SkeinModule.IsUnionAlgebra`.

## Main statements

* `Skein.exists_skeinModule_neg_one_equiv_charRing`: the isomorphism for 3-manifolds at `A = -1`.
* `Skein.exists_skeinModule_equiv_charRing_of_eq_one_or_eq_neg_one`: the case `A = ±1`.
* `Skein.exists_surjective_algHom_skeinModule_neg_one_characterCoordinateRing`: Bullock's
  surjection onto the ring of characters.
* `Skein.exists_skeinAlgebra_neg_one_equiv_invariantRing`: the isomorphism for surfaces.
* `Skein.isReduced_charRing_fundamentalGroup_surface`: the character ring of a surface group is
  reduced, and its character variety irreducible.
-/

open scoped Manifold ContDiff LaurentPolynomial TensorProduct

universe u

namespace Skein

/-- **Bullock–Przytycki–Sikora isomorphism** (as recalled by Detcherry, Kalfagianni and Sikora).
Let `M` be a connected oriented 3-manifold with fundamental group `π₁(M, x)`, let `S(M)` be its
Kauffman bracket skein module over `ℤ[A, A⁻¹]`, and let `S₋₁(M) = ℂ ⊗ S(M)` be the skein module at
`A = -1`, the tensor product over `ℤ[A, A⁻¹]` with `ℂ` made an algebra over `ℤ[A, A⁻¹]` by
`A ↦ -1`.  There is a linear isomorphism `ψ` from `S₋₁(M)` onto the coordinate ring of the
`SL₂(ℂ)`-character scheme of `π₁(M, x)` such that

* `ψ` sends the empty link to `1` and the union of two disjoint framed links to the product of
  their images, so that disjoint union becomes the product of a commutative algebra on `S₋₁(M)`
  and `ψ` is an isomorphism of algebras;
* for every framed link `L` with `k` components, whose centre lines represent the elements
  `γ 0, …, γ (k-1)` of the fundamental group, `ψ` sends the class of `L` to
  `(-1) ^ k` times the product of the trace functions of the `γ i`.

Catalogue: qt-thm-bullock-przytycki-sikora-isomorphism-2
First proved or stated (we believe): Bullock (1997), Rings of SL2(C)-characters and the Kauffman bracket skein module (up to nilpotents); Przytycki, Sikora (2000), On skein algebras and Sl2(C)-character varieties. -/
theorem exists_skeinModule_neg_one_equiv_charRing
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
  sorry

/-- **Bullock–Przytycki–Sikora isomorphism at `A = ±1`** (Przytycki–Sikora).  Let `M` be a
connected oriented 3-manifold and let `A` be `1` or `-1`.  The Kauffman bracket skein module of
`M` over `ℂ` at `A` is a commutative algebra with the product given by the disjoint union of
framed links, and as an algebra it is isomorphic to the coordinate ring of the
`SL₂(ℂ)`-character scheme of `π₁(M, x)`, the ring of invariants of the universal representation
ring: there is a linear isomorphism `ψ` of the skein module onto that ring which sends the empty
link to `1` and the union of two disjoint framed links to the product of their images, so that
disjoint union becomes the product of a commutative algebra on the skein module and `ψ` is an
isomorphism of algebras.

Catalogue: qt-thm-bullock-przytycki-sikora-isomorphism-3
First proved or stated (we believe): Bullock (1997), Rings of SL2(C)-characters and the Kauffman bracket skein module [up to nilpotents]; Barrett (1999), Skein spaces and spin structures [sign change A to -A]; Przytycki, Sikora (2000), On skein algebras and Sl2(C)-character varieties. -/
theorem exists_skeinModule_equiv_charRing_of_eq_one_or_eq_neg_one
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
          ψ (SkeinModule.mk o ℂ A L) * ψ (SkeinModule.mk o ℂ A L') :=
  sorry

/-- **Bullock's theorem.**  Let `M` be a compact connected oriented 3-manifold, `X(M)` the set of
characters of the representations of `π₁(M, x)` in `SL₂(ℂ)` and `R(M)` its ring of regular
functions, generated by the trace functions.  The skein module of `M` over `ℂ` at `A = -1` is a
commutative algebra `V` under disjoint union (`Skein.SkeinModule.IsUnionAlgebra`), the skein
algebra of `M`: the isomorphism `e` identifies the module with `V`.  There is a surjective
homomorphism of algebras `Φ` from `V` onto `R(M)` which sends every framed knot `K` to the
function `χ ↦ -χ(γ)`, where `γ` is an element of the fundamental group represented by the centre
line of `K`.  Moreover, if framed knots `K 0, …, K (m-1)` generate `V` as an algebra then the
functions `-Φ(K i)` are coordinates on `X(M)`.

Catalogue: qt-thm-bullock-przytycki-sikora-map-is-a-surjection-onto-the-ring-o
Convention: the manifold is connected, which the fundamental group in the source presupposes; an orientation is chosen to form the skein module, and at `A = -1` the module is the same for both orientations.
First proved or stated (we believe): Bullock (1998), Estimating the states of the Kauffman bracket skein module. -/
theorem exists_surjective_algHom_skeinModule_neg_one_characterCoordinateRing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : Module.finrank ℝ E = 3)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (o : Manifold.Orientation I M) (x : M) :
    ∃ (V : Type u) (_ : CommRing V) (_ : Algebra ℂ V) (e : SkeinModule o ℂ (-1) ≃ₗ[ℂ] V),
      SkeinModule.IsUnionAlgebra e ∧
      ∃ Φ : V →ₐ[ℂ] CharacterVariety.characterCoordinateRing (FundamentalGroup M x),
        Function.Surjective Φ ∧
        (∀ (K : FramedLink I M) (c : C(Circle, M)) (γ : FundamentalGroup M x),
          K.HasCores (fun _ : Fin 1 => c) → FundamentalGroup.RepresentsLoop γ c →
          (Φ (e (SkeinModule.mk o ℂ (-1) K)) :
              CharacterVariety.characterSet (FundamentalGroup M x) → ℂ) =
            -CharacterVariety.traceFunction γ) ∧
        ∀ (m : ℕ) (K : Fin m → FramedLink I M),
          (∀ i, ∃ c : C(Circle, M), (K i).HasCores fun _ : Fin 1 => c) →
          Algebra.adjoin ℂ (Set.range fun i => e (SkeinModule.mk o ℂ (-1) (K i))) = ⊤ →
          AffineVariety.IsCoordinateSystem
              (CharacterVariety.characterCoordinateRing (FundamentalGroup M x))
            fun i => -(Φ (e (SkeinModule.mk o ℂ (-1) (K i))) :
              CharacterVariety.characterSet (FundamentalGroup M x) → ℂ) :=
  sorry

/-- **Bullock–Przytycki–Sikora isomorphism for surfaces** (Sikora, Corollary 52).  Let `F` be a
compact connected oriented surface, possibly with boundary, and `ℂ[X]` the ring of
conjugation-invariant regular functions on the set of representations of `π₁(F, x)` in `SL₂(ℂ)`,
the coordinate ring of the character variety.

* The skein algebra of the group `π₁(F, x)` is isomorphic to `ℂ[X]` by an isomorphism of algebras
  sending the class of `g` to the trace function `ρ ↦ tr ρ(g)`.
* There is an isomorphism of algebras `ψ` from the Kauffman bracket skein algebra of `F` over `ℂ`
  at `A = -1` onto `ℂ[X]` which sends every framed link of the thickened surface with `k`
  components, whose centre lines project to loops of `F` representing `γ 0, …, γ (k-1)`, to
  `(-1) ^ k` times the product of the trace functions of the `γ i`.

Catalogue: qt-thm-bullock-przytycki-sikora-isomorphism
First proved or stated (we believe): Bullock (1997), Rings of SL2(C)-characters and the Kauffman bracket skein module [up to nilpotents]; Przytycki, Sikora (2000), On skein algebras and Sl2(C)-character varieties [announced absence of nilpotents for surfaces]; Charles, Marché (2012), Multicurves and regular functions on the representation variety of a surface in SU(2) [proof for negative Euler characteristic]. -/
theorem exists_skeinAlgebra_neg_one_equiv_invariantRing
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
  sorry

/-- **The character ring of a surface group is reduced** (Przytycki–Sikora, Theorem 7.3 (4) and
Corollary 7.4).  Let `S` be a compact connected surface, possibly with boundary, which is
orientable, or non-orientable with even negative Euler characteristic, and let `π = π₁(S, x)`.

* The universal `SL₂`-character ring of `π` over `ℂ` has no nilpotent element other than `0`.
* Neither has the skein algebra of the group `π` over `ℂ`, and it is therefore isomorphic to the
  ring of regular functions on the set of characters of `π`, the class of `g` going to the
  function `χ ↦ χ(g)`.
* The character variety of `π` is irreducible: the ring of regular functions on the set of
  characters is an integral domain.
* If `S` is orientable, the Kauffman bracket skein algebra of `S` over `ℂ` at `A = -1` has no
  nilpotent element other than `0` either, for each of the orientations of `S`.

Catalogue: qt-thm-sl2-character-ring-of-a-surface-group-is-reduced

First proved or stated (we believe): Przytycki, Sikora (2000), On skein algebras and Sl2(C)-character varieties [stated, proof deferred]; Charles, Marché (2012), Multicurves and regular functions on the representation variety of a surface in SU(2) [reducedness for negative Euler characteristic]; Sikora (2012), Character varieties [independent proof, closed orientable].
See more: przytycki-sikora p.33
Convention: the text claims that the character ring and the skein algebras are reduced; that the character variety is irreducible is Corollary 7.4 on the cited page, for the same surfaces. -/
theorem isReduced_charRing_fundamentalGroup_surface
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
    ∀ o : Manifold.Orientation J S, IsReduced (SkeinModule (thickenedOrientation o) ℂ (-1)) :=
  sorry

end Skein
