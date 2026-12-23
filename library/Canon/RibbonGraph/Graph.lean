/-
Ribbon graphs and their colourings by a monoidal category with duals, after Cooke,
Excision of skein categories and factorisation homology, Definitions 1.1 and 1.2.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Ribbon graphs and colourings

A ribbon graph is put together from finitely many standard pieces, ribbons (framed strands with a
direction) and coupons (squares with a bottom and a top base): a base of a ribbon may be attached
to a base of a coupon, or else to the opposite base of the same ribbon, which then is an annulus. It lies
in no ambient space. Embeddings into a cube, with vectors for the framings and with the free bases
on the bottom and top faces, are a further notion, `RibbonGraphB.Diagram`.

## Main definitions

* `RibbonGraphB`: ribbon graphs.
* `RibbonGraphB.IsFree`: the bases of ribbons that are attached to nothing.
* `RibbonGraphB.Colouring`: colourings of a ribbon graph by a monoidal category with right duals.

The colour of a coupon is a morphism between iterated tensor products, formed by
`RibbonGraphB.tensorList`; for a strict monoidal category this is the tensor product of the source.
-/

open CategoryTheory MonoidalCategory

universe v u

/-- A ribbon graph: `ribbons` ribbons and `coupons` coupons, glued along bases.

A ribbon is a strand with a framing, drawn as a band: the product of its core `[0, 1]` with a
transverse interval, which is the framing. Its bottom base lies over the end `0` of the core and
its top base over the end `1`, written `(r, false)` and `(r, true)` for the ribbon `r`. The ribbon
`r` has the direction `+`, from its bottom base to its top base, when `dir r = true`, and the
direction `-`, from its top base to its bottom base, when `dir r = false`. A coupon is a copy of
the square `[0, 1]²` with a bottom base and a top base.

A base of a ribbon is attached at most once: to a base of a coupon, or else to the opposite base of that
same ribbon, in which case `annular r = true` and the ribbon is an annulus. The list `legs c top`
holds the bases of ribbons attached to the top base (`top = true`) or to the bottom base
(`top = false`) of the coupon `c`, in the order in which they sit along that base.

See more: cooke-excision-skein-categories p.4
Convention: combinatorial form: each ribbon is a standard band (transverse interval = framing, unique up to homotopy on a strand in no space), each coupon a standard square, so the glued object is fixed by its attachments in order along coupon bases; embedded ones are `Diagram`, Def. 1.3. -/
structure RibbonGraphB where
  /-- The number of ribbons. -/
  ribbons : ℕ
  /-- The number of coupons. -/
  coupons : ℕ
  /-- The direction of a ribbon: `true` for `+`, `false` for `-`. -/
  dir (r : Fin ribbons) : Bool
  /-- Whether the two bases of a ribbon are attached to each other. -/
  annular (r : Fin ribbons) : Bool
  /-- The bases of ribbons attached to the top or bottom base of a coupon, in order. -/
  legs (c : Fin coupons) (top : Bool) : List (Fin ribbons × Bool)
  legs_nodup : ∀ c top, (legs c top).Nodup
  legs_disjoint : ∀ c top c' top', (c, top) ≠ (c', top') → (legs c top).Disjoint (legs c' top')
  annular_not_leg : ∀ r e c top, annular r = true → (r, e) ∉ legs c top

namespace RibbonGraphB

/-- A base of a ribbon is free when it is attached to nothing: the ribbon is not an annulus and
the base is attached to no base of a coupon. -/
def IsFree (Γ : RibbonGraphB) (b : Fin Γ.ribbons × Bool) : Prop :=
  Γ.annular b.1 = false ∧ ∀ c top, b ∉ Γ.legs c top

/-- Whether a ribbon is directed upwards at one of its bases, given on which side of the
attaching point the ribbon lies there. With `below = true` the ribbon hangs below the point, as
at the bottom base of a coupon, and it is directed upwards when the base is its last point; with
`below = false` the ribbon stands above the point, as at the top base of a coupon, and it is
directed upwards when the base is its first point. The last point of a ribbon of direction `+`
is its top base. -/
def upward (Γ : RibbonGraphB) (b : Fin Γ.ribbons × Bool) (below : Bool) : Bool :=
  (b.2 == Γ.dir b.1) == below

section Colouring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor product of a list of objects: the unit object for the empty list, the object
itself for a list of length one, and `X ⊗ (the product of the rest)` otherwise. -/
def tensorList : List C → C
  | [] => 𝟙_ C
  | [X] => X
  | X :: Y :: L => X ⊗ tensorList (Y :: L)

variable [RightRigidCategory C]

/-- The object that a base `b` of a ribbon contributes to a coupon, for ribbons coloured by
`col`: the colour of the ribbon if the ribbon is directed upwards at `b`, and its dual
otherwise. -/
def legColour (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (below : Bool)
    (b : Fin Γ.ribbons × Bool) : C :=
  if Γ.upward b below then col b.1 else (col b.1)ᘁ

/-- The object carried by a base of a coupon, for ribbons coloured by `col`: the tensor product,
in the order of attachment, of the objects contributed by the ribbons attached to it. Ribbons
attached to the bottom base hang below the coupon and those attached to the top base stand
above it.

If the ribbons attached to the base have colours `V₁, …, Vₙ` and directions `ε₁, …, εₙ`, this is
the object `V₁^ε₁ ⊗ ⋯ ⊗ Vₙ^εₙ`, where `X^+ = X` and `X^- = Xᘁ` is the dual: the source of the
colour of a coupon for its bottom base and the target for its top base.

See more: cooke-excision-skein-categories p.4
Convention: the direction of a ribbon at a coupon is + when the ribbon points upwards there, into a bottom base or out of a top base; products are bracketed to the right, the empty product is the unit object, and the dual is the right dual. -/
def baseColour (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons) (top : Bool) : C :=
  tensorList ((Γ.legs c top).map (Γ.legColour col !top))

variable (C) in
/-- A colouring of a ribbon graph by a monoidal category `C` with duals: each ribbon is coloured
by an object of `C`, and each coupon by a morphism of `C` from the object carried by its bottom
base to the object carried by its top base.

If the ribbons attached to the bottom base have colours `V₁, …, Vₙ` and directions `ε₁, …, εₙ`,
and those attached to the top base have colours `W₁, …, Wₘ` and directions `η₁, …, ηₘ`, the
coupon is coloured by a morphism `V₁^ε₁ ⊗ ⋯ ⊗ Vₙ^εₙ ⟶ W₁^η₁ ⊗ ⋯ ⊗ Wₘ^ηₘ`, where `X^+ = X` and
`X^- = Xᘁ` is the dual. Here the direction of an attached ribbon is `+` when it is directed
upwards at the coupon, that is, towards the coupon at its bottom base and away from it at its top
base.

See more: cooke-excision-skein-categories p.4
Convention: the direction of a ribbon at a coupon is + when the ribbon points upwards there, into a bottom base or out of a top base; the category need not be strict: products are bracketed to the right, the empty product is the unit object, and the dual is the right dual. -/
structure Colouring (Γ : RibbonGraphB) where
  /-- The colour of a ribbon. -/
  ribbon (r : Fin Γ.ribbons) : C
  /-- The colour of a coupon. -/
  coupon (c : Fin Γ.coupons) : Γ.baseColour ribbon c false ⟶ Γ.baseColour ribbon c true

end Colouring

end RibbonGraphB
