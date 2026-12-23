import Canon.Topology.ThreeManifold.ReshetikhinTuraev.FramingConstants
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic

noncomputable section

universe w w₁ w₂ w₃

open Set CategoryTheory MonoidalCategory Limits
open scoped unitInterval

namespace RibbonTangle

variable {Lab : Type w}

/-- `L` is a thickening of the surgery annuli `S` of `T`, through `e : L.ι ≃ S`.
(1) For each component `k` of `L`, the framing ribbon of `k` (`FramedLink.ribbonMap`, the
annulus `S¹ × [¼, ¾] × {½}` of its solid torus) is the annulus `e k` of `T`, point for point in
the coordinates `(θ, s) ∈ S¹ × I`. (2) Every band of `T`, and every annulus of `T` outside `S`,
lies in the exterior of `L` (`FramedLink.exterior`), so it survives the surgery as a ribbon of
the surgered 3-manifold.
The comparison is point for point, so `L` carries the parametrisation of the annuli. Since `L`
is any framed link, this asks only that some solid torus around each surgery annulus carries it
as its framing ribbon. That every smooth annulus has such a thickening (a tubular neighbourhood)
is not proved here.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 78), where
surgery is performed along the annuli of a ribbon tangle that are marked as surgery ribbons.
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def IsThickening (T : RibbonTangle Lab) (S : Finset (Fin T.annuli))
    (L : FramedLink (ℝ × ℝ × ℝ)) (e : L.ι ≃ S) : Prop :=
  (∀ (k : L.ι) (p : Circle × I), L.ribbonMap (k, p) = T.toFun (.inr ((e k).1, p))) ∧
    (∀ (b : Fin T.bands) (p : I × I), T.toFun (.inl (b, p)) ∈ L.exterior) ∧
    ∀ j ∉ S, ∀ p : Circle × I, T.toFun (.inr (j, p)) ∈ L.exterior

/-- `Λ` is a linking matrix of the surgery annuli `S` of `T`: for some thickening `L` of them
(`IsThickening`, through `e`), `Λ` read through `e` is a linking matrix of `L` in the library's
sense (`FramedLink.IsLinkingMatrix`: framing numbers on the diagonal, linking numbers of the
cores off it, each annulus oriented by its angle coordinate). Its signature is the library's
`Matrix.intSignature`. The sign conventions are those of `FramedLink.IsLinkingMatrix`: reversing
the sense of one annulus changes the sign of its row and of its column off the diagonal, and
leaves the signature unchanged.
This is a relation and not a function. That `Λ` is determined by `T` and `S` (not by the
thickening) and that it is symmetric are not proved; the same holds of the library's relation.
An annulus with no thickening, or with no smooth knotted band as its image, has no linking
matrix.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 78), where
the linking matrix of the surgery annuli and its signature are introduced.
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def IsLinkingMatrix (T : RibbonTangle Lab) (S : Finset (Fin T.annuli)) (Λ : Matrix S S ℤ) :
    Prop :=
  ∃ (L : FramedLink (ℝ × ℝ × ℝ)) (e : L.ι ≃ S),
    T.IsThickening S L e ∧ L.IsLinkingMatrix (Λ.submatrix e e)

end RibbonTangle

namespace RibbonTangleFunctor

variable {D : Type w} [Category.{w₂} D] [MonoidalCategory D] [RightRigidCategory D]
  [BraidedCategory D] [RibbonCategory D] [Preadditive D] [HasBinaryBiproducts D]
  [Linear ℂ D] [IsAbsolutelySimple ℂ (𝟙_ D)]
  {C : Type w₁} [Category.{w₃} C] [MonoidalCategory C] {Tang : RibbonTangleCategory D C}

/-- Walker's sum `[t]` (`surgerySum`) on a closed tangle `T` (no ends: `T.source = []`,
`T.target = []`), read as a number: the endomorphism `[t]` of `F(∅)` is carried to `𝟙_ D` by the
object isomorphism `F(∅) ≅ 𝟙_ D` of the tangle functor (`TangleFunctor.objIso []`), and read as
the scalar by which it acts (`IsAbsolutelySimple.scalar`, as `RibbonCategory.qtrace` reads its
loop).
The sum, its weight `d_a / X`, the chosen root `X` of `Σ_i d_i²` and its regime are those of
`surgerySum`. Nothing about the dependence of the value on `T` beyond its surgered 3-manifold
and signature is claimed.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 80), on
the value of the sum for a closed tangle.
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def closedSurgeryValue (F : RibbonTangleFunctor Tang)
    (X : {X : ℂ // X ^ 2 = RibbonCategory.globalDim D}) (T : RibbonTangle D)
    (S : Finset (Fin T.annuli)) (hs : T.source = []) (ht : T.target = []) : ℂ :=
  IsAbsolutelySimple.scalar ℂ (((F.toTangleFunctor.objIso []).inv ≫
    eqToHom (by rw [hs]) ≫ F.surgerySum X T S ≫ eqToHom (by rw [ht]) ≫
    (F.toTangleFunctor.objIso []).hom : 𝟙_ D ⟶ 𝟙_ D))

/-- `z` is Walker's sum on the surgery presentation `L`, with extension `n` for the surgered
manifold `L.surgery`: there are a closed ribbon tangle `T` with no bands (every component an
annulus, every annulus a surgery ribbon), a thickening `L` of its annuli (`IsThickening`,
through `e`) and a linking matrix `Λ` of them read through `L` (`FramedLink.IsLinkingMatrix`),
with signature `n` (`Matrix.intSignature`), and `z` is the number of Walker's sum on `T`
(`closedSurgeryValue`, all annuli surgery ribbons).
The argument is the presentation `L`, a framed link in `ℝ³`, not the 3-manifold: the relation
itself names no manifold. The surgered manifold meant is the library's `FramedLink.surgery L`,
which the library builds as a topological space with no orientation; its orientation is that of
`ℝ³`. The extension `n` is the signature of the linking matrix, as the source has it. The labels
of `T` play no part (every annulus is relabelled in the sum).
Not claimed: that `z` is determined by `L` and `n`, or by the extended 3-manifold (Walker
derives the latter from Kirby's theorem and the invariance of `[t]` under handle slides and
balanced (de)stabilisations, (8.16)-(8.22); neither is proved in the library); that every closed
oriented 3-manifold has such a presentation. The value is not normalised by the signature: the
source keeps the signature as the extension, and the normalised number is printed only in
Lyubashenko's coend form, τ(M_L) = λ^{-s(L)} τ(L, σ) (Theorem 7.2.2, p. 55), not over the
semisimple sum.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 78), where
the invariant of a surgery presentation, with the signature of its linking matrix as extension,
is defined.
See more: Müger, From subfactors to categories and topology II, §8.2, prose.
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def IsPresentationValue (F : RibbonTangleFunctor Tang)
    (X : {X : ℂ // X ^ 2 = RibbonCategory.globalDim D}) (L : FramedLink (ℝ × ℝ × ℝ)) (n : ℤ)
    (z : ℂ) : Prop :=
  ∃ (T : RibbonTangle D) (hs : T.source = []) (ht : T.target = []) (_ : T.bands = 0)
    (e : L.ι ≃ (Finset.univ : Finset (Fin T.annuli)))
    (Λ : Matrix (Finset.univ : Finset (Fin T.annuli)) (Finset.univ : Finset (Fin T.annuli)) ℤ),
    T.IsThickening Finset.univ L e ∧ L.IsLinkingMatrix (Λ.submatrix e e) ∧ Λ.intSignature = n ∧
      z = F.closedSurgeryValue X T Finset.univ hs ht

end RibbonTangleFunctor
