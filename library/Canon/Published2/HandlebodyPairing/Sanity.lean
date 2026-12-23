/-
Tests for the pairing of two ribbon graphs in a handlebody.
-/
import Canon.Lemmas.ModifiedTrace.PointedExample
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Published2.HandlebodyPairing

/-!
# Tests for the pairing of two ribbon graphs in a handlebody

The values are taken in the pointed braided category of a bicharacter `b` on an abelian group.
There a loop `v` round strands of degree `x` is the double braiding `b(x, v) b(v, x)` times the
dimension of `v`. So the core circles of a solid torus with colours `x` and `y` pair to a character
of `v` at `y - x`, and the sum over all colours `v` of the circle is zero for different characters,
as for a basis of the space of the torus.

In the numerical example `b(x, y) = 2^(xy)` on `ℤ/4` with values in `ℤ/5`, the dimension of `x` is
`(-1)^x`.
-/

namespace Published2.HandlebodyPairingSanity

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed ModifiedTrace.Example
open RibbonDiagramB FreeMonoidalCategory Published2.HandlebodyPairing

/-! ### Values for a bicharacter -/

section Pointed

variable {G : Type} {R : Type} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- The dimension of an object of a pointed category with the scalars `t` as twist. -/
def dim (t : G → Rˣ) (x : Pointed b) : R := t x.deg * b.toFun x.deg (-x.deg)

/-- Value. A loop round strands is the double braiding with them times its dimension. -/
theorem scalar_encircled (t : G → Rˣ) (v : Pointed b)
    (X : FreeMonoidalCategory (Pointed b × Bool)) :
    scalar (eval (autOfUnits t) (encircled v X)) =
      b.toFun (obj X).deg v.deg * b.toFun v.deg (obj X).deg * dim t v := by
  change scalar (((ρ_ (obj X)).inv ≫ (𝟙 (obj X) ⊗ₘ η_ v vᘁ)) ≫
    ((α_ (obj X) v vᘁ).inv ≫ (((β_ (obj X) v).hom ≫ (β_ v (obj X)).hom) ⊗ₘ 𝟙 vᘁ) ≫
      (α_ (obj X) v vᘁ).hom) ≫
    (𝟙 (obj X) ⊗ₘ (((autOfUnits t).hom.app v ⊗ₘ 𝟙 vᘁ) ≫ (β_ v vᘁ).hom ≫ ε_ v vᘁ)) ≫
      (ρ_ (obj X)).hom) = _
  simp [dim]
  ring

/-- Value. The passage of strands `x` and `y` is the double braiding of the circle with `y - x`,
times the dimensions of the circle and of the strand that is closed. -/
theorem scalar_passage (t : G → Rˣ) (v x y : Pointed b) :
    scalar (eval (autOfUnits t) (passage v (of (x, true)) (of (y, true)))) =
      b.toFun (-x.deg + y.deg) v.deg * b.toFun v.deg (-x.deg + y.deg) * dim t v * dim t x := by
  have h : ∀ f : xᘁ ⊗ y ⟶ xᘁ ⊗ y, scalar ((((ρ_ (x ⊗ xᘁ)).inv ≫ (𝟙 (x ⊗ xᘁ) ⊗ₘ η_ y yᘁ)) ≫
      (((α_ x xᘁ (y ⊗ yᘁ)).hom ≫ x ◁ (α_ xᘁ y yᘁ).inv) ≫ (𝟙 x ⊗ₘ (f ⊗ₘ 𝟙 yᘁ))) ≫
        (x ◁ (α_ xᘁ y yᘁ).hom ≫ (α_ x xᘁ (y ⊗ yᘁ)).inv)) ≫
      ((((autOfUnits t).hom.app x ⊗ₘ 𝟙 xᘁ) ≫ (β_ x xᘁ).hom ≫ ε_ x xᘁ) ⊗ₘ 𝟙 (y ⊗ yᘁ)) ≫
        (λ_ (y ⊗ yᘁ)).hom) = scalar f * dim t x := by
    intro f
    simp [dim]
    ring
  exact (h _).trans
    (congrArg (· * _) (scalar_encircled t v ((of (x, false)).tensor (of (y, true)))))

/-- Example. The core circles of a solid torus and of its mirror image, with the colours `x` and
`y`. -/
theorem scalar_pairing_core (t : G → Rˣ) (v x y : Pointed b) :
    scalar (eval (autOfUnits t) (pairing unit [(v, of (x, true), of (y, true))]
      ((cup x).comp (struct (ρ_ _).inv)) ((struct (ρ_ _).hom).comp (nestedCap (of (y, false)))))) =
      b.toFun (-x.deg + y.deg) v.deg * b.toFun v.deg (-x.deg + y.deg) *
        (dim t v * dim t x * dim t y) := by
  have h : ∀ f : x ⊗ xᘁ ⟶ y ⊗ yᘁ, scalar ((η_ x xᘁ ≫ (ρ_ (x ⊗ xᘁ)).inv) ≫ (f ⊗ₘ 𝟙 (𝟙_ _)) ≫
      (ρ_ (y ⊗ yᘁ)).hom ≫ ((autOfUnits t).hom.app y ⊗ₘ 𝟙 yᘁ) ≫ (β_ y yᘁ).hom ≫ ε_ y yᘁ) =
        scalar f * dim t y := by
    intro f
    simp [dim]
    ring
  exact (h _).trans ((congrArg (· * dim t y) (scalar_passage t v x y)).trans (by ring))

end Pointed

/-! ### Numbers -/

/-- Value. A strand of degree `1` inside a loop of degree `1`. -/
theorem encircled_one_one :
    scalar (eval signTwist (encircled (ob 1) (of (ob 1, true)))) = 1 := by
  decide

/-- Value. The passage of a strand of degree `1` of both graphs through a circle of degree `1`. -/
theorem passage_one_one :
    scalar (eval signTwist (passage (ob 1) (of (ob 1, true)) (of (ob 1, true)))) = 1 := by
  decide

/-- Value. Two core circles of degree `1` with a surgery circle of degree `1`. -/
theorem pairing_core_one :
    scalar (eval signTwist
      (pairing unit [(ob 1, of (ob 1, true), of (ob 1, true))]
        ((cup (ob 1)).comp (struct (ρ_ _).inv))
        ((struct (ρ_ _).hom).comp (nestedCap (of (ob 1, false)))))) = 4 := by
  decide

/-- Value. Two graphs in a handlebody of genus two, each with one coupon, two loops and an end on
the surface: the first passage is `-1`, the second `1`, and the coupons are `2` and `3`. -/
theorem pairing_genus_two :
    scalar (eval signTwist
      (pairing (of (ob 0, true))
        [(ob 1, of (ob 1, true), of (ob 2, true)), (ob 1, of (ob 1, true), of (ob 3, true))]
        (coupon unit _ (ofScalar 2 rfl)) (coupon _ unit (ofScalar 3 rfl)))) = 4 := by
  decide

/-- Property. In the sum over all colours of the surgery circle, weighted with their dimensions, the
core circles of degrees `0` and `1` are orthogonal, and that of degree `1` is not orthogonal to
itself. -/
theorem sum_pairing_core :
    ∑ v : ZMod 4, (-1) ^ v.val * scalar (eval signTwist
      (pairing unit [(ob v, of (ob 0, true), of (ob 1, true))]
        ((cup (ob 0)).comp (struct (ρ_ _).inv))
        ((struct (ρ_ _).hom).comp (nestedCap (of (ob 1, false)))))) = 0 ∧
    ∑ v : ZMod 4, (-1) ^ v.val * scalar (eval signTwist
      (pairing unit [(ob v, of (ob 1, true), of (ob 1, true))]
        ((cup (ob 1)).comp (struct (ρ_ _).inv))
        ((struct (ρ_ _).hom).comp (nestedCap (of (ob 1, false)))))) = 4 := by
  decide

/-! ### General properties -/

section General

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Property. In a ball, a handlebody of genus zero, the two graphs are put together. -/
theorem isotopic_pairing_nil {P : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C unit P)
    (T' : RibbonDiagramB C P unit) : IsotopicB (pairing P [] T T') (T.comp T') :=
  .comp (.refl T) (.id_comp T')

/-- Property. The pairing depends on the graphs only up to isotopy. -/
theorem isotopic_pairing {P : FreeMonoidalCategory (C × Bool)}
    {l : List (C × FreeMonoidalCategory (C × Bool) × FreeMonoidalCategory (C × Bool))}
    {S T : RibbonDiagramB C unit (ends P (l.map fun D => D.2.1))}
    {S' T' : RibbonDiagramB C (ends P (l.map fun D => D.2.2)) unit} (h : IsotopicB S T)
    (h' : IsotopicB S' T') : IsotopicB (pairing P l S S') (pairing P l T T') :=
  .comp h (.comp (.refl _) h')

end General

end Published2.HandlebodyPairingSanity
