import Canon.Topology.Knot.RibbonTangle.Functor
import Canon.CategoryTheory.Monoidal.Fusion.ModularData

noncomputable section

universe w w₁ w₂ w₃

open CategoryTheory MonoidalCategory Limits

namespace RibbonTangle

variable {Lab : Type w}

/-- `T` with each annulus `j ∈ S` relabelled by `l j`. The bands and the annuli outside `S` keep
their labels, and nothing else changes (the parametrisation, the ends and their slots). With
`S = {j}` this is `RibbonTangle.relabel T j`.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 80;
pdf p. 81), where the surgery ribbons of a tangle are labelled to form `(t; l)`.
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
abbrev relabelAnnuli (T : RibbonTangle Lab) (S : Finset (Fin T.annuli)) (l : S → Lab) :
    RibbonTangle Lab :=
  { T with
    label := fun c => match c with
      | .inl b => T.label (.inl b)
      | .inr j => if h : j ∈ S then l ⟨j, h⟩ else T.label (.inr j)
    slot_spec := fun b e => T.slot_spec b e }

end RibbonTangle

namespace RibbonTangleFunctor

variable {D : Type w} [Category.{w₂} D] [MonoidalCategory D] [RightRigidCategory D]
  [BraidedCategory D] [RibbonCategory D] [Preadditive D] [HasBinaryBiproducts D]
  [Linear ℂ D] [IsAbsolutelySimple ℂ (𝟙_ D)]
  {C : Type w₁} [Category.{w₃} C] [MonoidalCategory C] {Tang : RibbonTangleCategory D C}

/-- Walker's sum `[t] = Σ_l s(l) [(t; l)]` with the bracket of the ribbon tangle functor `F`.
The surgery ribbons are the annuli of `T` in `S`. The sum runs over all labellings `l : S → Π_D`
of the surgery ribbons by isomorphism classes of simple objects, each read through a chosen
representative `S_i`. Each term is the value of `F` on `T` relabelled by `l`, weighted by
`s(l) = Π_{j ∈ S} d_{l j} / X`, the product of the weights of its labels. `X` is a chosen
square root of `Σ_i d_i²` (`RibbonCategory.globalDim D`), carried as data with its equation;
the source's X ≠ 0 is not asked: if `globalDim D` = 0 then X = 0 and every `d_i / X` is `0`,
a junk value; `d_i` is `RibbonCategory.qdim ℂ`.
Regime: the source's label set `L` is the finite set of irreducibles of a modular Hopf algebra.
Here the labels are `SimpleClass D`, and the sum is a `finsum`: if a sum has infinitely many
nonzero terms its value is `0`, a junk value outside the source's finite regime. Modularity
(Walker (8.10), the invertibility that the invariance needs) is not assumed, since the formula
does not use it.
Not claimed: the source's statements about the directions of the surgery ribbons (Walker
(8.14)-(8.15)); its invariance under handle slides and balanced (de)stabilisations, and hence
its descent to the 3-manifold obtained by surgery (Walker (8.16)-(8.22)). The source's value is
the good part `[t]_G`, which for a closed `T` (no ends) is the whole of `[t]`. The source's
ribbon graphs carry coupons and the library's ribbon tangles do not, so the sum is taken over
ribbon tangles only. The argument is the surgery presentation, not the 3-manifold.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed pp. 78, 80;
pdf pp. 79, 81), the definition of `[t]` as a weighted sum over labellings of the surgery
ribbons.
See more: Müger, From subfactors to categories and topology II, §8.2, prose (pdf p. 50).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def surgerySum (F : RibbonTangleFunctor Tang)
    (X : {X : ℂ // X ^ 2 = RibbonCategory.globalDim D}) (T : RibbonTangle D)
    (S : Finset (Fin T.annuli)) :
    F.toFunctor.obj (Tang.obj T.source) ⟶ F.toFunctor.obj (Tang.obj T.target) :=
  ∑ᶠ l : S → SimpleClass D,
    (∏ j, RibbonCategory.qdim ℂ (l j).1.out / X.1) •
      F.toFunctor.map (Tang.toHom (T.relabelAnnuli S fun j => (l j).1.out))

end RibbonTangleFunctor
