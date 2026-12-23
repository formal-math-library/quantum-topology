import Canon.Other.Proofs.Knot.Tangle.Sliced
import Canon.Other.Proofs.QuantumInvariant.SignedObject

/-!
# Evaluation of sliced diagrams in a ribbon category

A sliced diagram whose strands are coloured by objects and whose coupons are coloured by morphisms
of a ribbon category becomes a morphism: crossings go to braidings, extrema to the two dualities.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type w} (F : κ → C)

/-- The object that an end stands for, when the colours stand for objects by `F`: `F c` for an
end coloured `c` pointing up, its right dual for one pointing down. -/
def endObject (a : TangleEnd κ) : C := signedObject (F a.1, a.2)

/-- The object that a line of ends stands for. -/
abbrev endsObject (s : List (TangleEnd κ)) : C := tensorList (endObject F) s

/-- A morphism between lines of ends, with identities put on both sides. -/
def padEnds (l r : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
    (f : endsObject F s ⟶ endsObject F t) :
    endsObject F (l ++ (s ++ r)) ⟶ endsObject F (l ++ (t ++ r)) :=
  (tensorListAppendIso _ l (s ++ r)).hom ≫
    endsObject F l ◁ ((tensorListAppendIso _ s r).hom ≫ f ▷ endsObject F r ≫
      (tensorListAppendIso _ t r).inv) ≫
    (tensorListAppendIso _ l (t ++ r)).inv

namespace SlicedTangle

open RibbonCategory

variable [BraidedCategory C] [RibbonCategory C]
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}

/-- The morphism of a crossing: the braiding if the strand from the lower left is on top, the
inverse of the braiding of the other order if it is underneath. -/
def crossingMap (a b : TangleEnd κ) :
    Bool → (endObject F a ⊗ endObject F b ⟶ endObject F b ⊗ endObject F a)
  | true => (β_ (endObject F a) (endObject F b)).hom
  | false => (β_ (endObject F b) (endObject F a)).inv

/-- The morphism of a minimum with left end `a`: a coevaluation of one of the two orientations. -/
def cupMap : ∀ a : TangleEnd κ, 𝟙_ C ⟶ endObject F a ⊗ endObject F a.flip
  | (c, true) => η_ (F c) (F c)ᘁ
  | (c, false) => leftCoevaluation (F c)

/-- The morphism of a maximum with left end `a`: an evaluation of one of the two orientations. -/
def capMap : ∀ a : TangleEnd κ, endObject F a ⊗ endObject F a.flip ⟶ 𝟙_ C
  | (c, true) => leftEvaluation (F c)
  | (c, false) => ε_ (F c) (F c)ᘁ

variable (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

/-- The morphism of an elementary tangle. -/
def Generator.eval : ∀ g : Generator κ Coupon, endsObject F g.src ⟶ endsObject F g.tgt
  | .crossing a b o => endObject F a ◁ (ρ_ (endObject F b)).hom ≫ crossingMap F a b o ≫
      endObject F b ◁ (ρ_ (endObject F a)).inv
  | .cup a => cupMap F a ≫ endObject F a ◁ (ρ_ (endObject F a.flip)).inv
  | .cap a => endObject F a ◁ (ρ_ (endObject F a.flip)).hom ≫ capMap F a
  | .coupon box => G box

/-- The morphism of a slice: that of its elementary tangle, beside identities. -/
def Slice.eval (x : Slice κ Coupon) : endsObject F x.src ⟶ endsObject F x.tgt :=
  padEnds F x.left x.right (x.gen.eval F G)

/-- The composite of the morphisms of the slices of a path, the lowest first. -/
def evalPath : ∀ {s t : List (TangleEnd κ)} (w : List (Slice κ Coupon)),
    IsPath s w t → (endsObject F s ⟶ endsObject F t)
  | _, _, [], h => eqToHom (congrArg (endsObject F) h)
  | _, _, x :: w, h =>
    eqToHom (congrArg (endsObject F) h.1.symm) ≫ x.eval F G ≫ evalPath w h.2

/-- The Reshetikhin–Turaev morphism of one sliced diagram coloured in a ribbon category, from the
object of its bottom line to that of its top line: each crossing goes to a braiding, each extremum
to one of the four duality morphisms and each coupon to the morphism that colours it. It is
defined on diagrams as drawn; that moves do not change it, and that it is functorial on diagrams
up to moves, are theorems about it.


-/
def eval {s t : List (TangleEnd κ)} (d : SlicedTangle κ Coupon s t) :
    endsObject F s ⟶ endsObject F t :=
  evalPath F G d.slices d.isPath

/-- The coupon interpretation of diagrams without coupons. -/
def noCouponMap : ∀ ⦃s t : List (TangleEnd κ)⦄, NoCoupon κ s t →
    (endsObject F s ⟶ endsObject F t) :=
  fun _ _ box => box.elim

end SlicedTangle

end Canon
