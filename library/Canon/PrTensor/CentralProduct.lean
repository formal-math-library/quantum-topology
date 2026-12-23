/-
The Deligne–Kelly product of central algebras and of centered bimodule categories, as
relations: the monoidal product of 1- and 2-morphisms of the Morita theory of braided tensor
categories.
-/
import Canon.PrTensor.Centered
import Canon.PrTensor.ExternalProduct

/-!
# The monoidal product of central algebras and of centered bimodules

The monoidal product of the Morita theory of braided tensor categories of Brochier, Jordan
and Snyder is the Deligne–Kelly tensor product with its componentwise structures. No
construction of it is chosen here. Instead:

* `PrTensor.CentralAlg.Product C C' PX PY E` is a presentation of the central algebra `E` as
  the product of the central algebras `C` and `C'`: a presentation of its tensor category as
  `C ⊠ C'` under which the central functor of `E` is the product of those of `C` and `C'`;
* `PrTensor.CenteredBimod.Product M M' PC PD Q` is a presentation of the centered bimodule
  category `Q` as the product of the centered bimodule categories `M` and `M'`: a
  presentation of its bimodule category as `M ⊠ M'` under which the centered structure of
  `Q` is the product of those of `M` and `M'`.

Centered bimodule functors and their transformations are multiplied as bimodule functors
and bimodule transformations: `PrTensor.BimodCatB.IsProductFunctor` and
`PrTensor.BimodCatB.IsProductTransformation`.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {X X' XX Y Y' YY : BrTensCat k}

/-- A presentation of the `XX`–`YY`-central algebra `E` as the Deligne–Kelly product of the
`X`–`Y`-central algebra `C` and the `X'`–`Y'`-central algebra `C'`, where the braided tensor
categories `XX` and `YY` are presented as `X ⊠ X'` and `Y ⊠ Y'` by `PX` and `PY`. It
consists of
* a presentation of the tensor category of `E` as the Deligne–Kelly product `C ⊠ C'` of the
  tensor categories of `C` and `C'`, `(c, c') ↦ c ⊠ c'`;
* isomorphisms `F_C (x, y) ⊠ F_C' (x', y') ≅ F_E (x ⊠ x', y ⊠ y')` between the central
  functors, natural in the two pairs and compatible with the monoidal structures of the
  central functors and of the three presentations, under which the half-braiding of
  `F_E (x ⊠ x', y ⊠ y')` with `c ⊠ c'` is the pair of the half-braidings of `F_C (x, y)` with
  `c` and of `F_C' (x', y')` with `c'`.

So the central structure of `E` is the product of the central functors of `C` and `C'`,
followed by the functor from the product of the Drinfeld centres of `C` and `C'` to the
Drinfeld centre of `C ⊠ C'`. This is the monoidal product of 1-morphisms of the Morita
theory of braided tensor categories.

See more: brochier-jordan-snyder-dualizability p.43
See more: brochier-jordan-snyder-dualizability p.44 -/
structure CentralAlg.Product (C : CentralAlg X Y) (C' : CentralAlg X' Y')
    (PX : BrTensCat.Product X X' XX) (PY : BrTensCat.Product Y Y' YY) (E : CentralAlg XX YY)
    where
  /-- The presentation of the tensor category of `E` as `C ⊠ C'`. -/
  toProduct : TensCat.Product C.toTensCat C'.toTensCat E.toTensCat
  /-- The isomorphism `F_C (x, y) ⊠ F_C' (x', y') ≅ F_E (x ⊠ x', y ⊠ y')`. -/
  centralIso (p : X.carrier × Y.bop.carrier) (p' : X'.carrier × Y'.bop.carrier) :
    toProduct.functor.obj ((C.functor.obj p).1, (C'.functor.obj p').1) ≅
      (E.functor.obj (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).1
  /-- The isomorphism of central functors is natural in both pairs. -/
  centralIso_naturality {p q : X.carrier × Y.bop.carrier} {p' q' : X'.carrier × Y'.bop.carrier}
      (f : p ⟶ q) (f' : p' ⟶ q') :
    toProduct.functor.map (Prod.mkHom (C.functor.map f).f (C'.functor.map f').f) ≫
        (centralIso q q').hom =
      (centralIso p p').hom ≫
        (E.functor.map (Prod.mkHom (PX.functor.map (Prod.mkHom f.1 f'.1))
          (PY.functor.map (Prod.mkHom f.2 f'.2)))).f
  /-- The isomorphism of central functors is compatible with the tensor products. -/
  centralIso_tensor (p q : X.carrier × Y.bop.carrier) (p' q' : X'.carrier × Y'.bop.carrier) :
    μ toProduct.functor ((C.functor.obj p).1, (C'.functor.obj p').1)
          ((C.functor.obj q).1, (C'.functor.obj q').1) ≫
        toProduct.functor.map (Prod.mkHom (μ C.functor p q).f (μ C'.functor p' q').f) ≫
          (centralIso (p ⊗ q) (p' ⊗ q')).hom =
      ((centralIso p p').hom ⊗ₘ (centralIso q q').hom) ≫
        (μ E.functor (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))
            (PX.functor.obj (q.1, q'.1), PY.functor.obj (q.2, q'.2))).f ≫
          (E.functor.map (Prod.mkHom (μ PX.functor (p.1, p'.1) (q.1, q'.1))
            (μ PY.functor (p.2, p'.2) (q.2, q'.2)))).f
  /-- The isomorphism of central functors is compatible with the unit objects. -/
  centralIso_unit :
    ε toProduct.functor ≫
        toProduct.functor.map (Prod.mkHom (ε C.functor).f (ε C'.functor).f) ≫
          (centralIso (𝟙_ (X.carrier × Y.bop.carrier)) (𝟙_ (X'.carrier × Y'.bop.carrier))).hom =
      (ε E.functor).f ≫ (E.functor.map (Prod.mkHom (ε PX.functor) (ε PY.functor))).f
  /-- The half-braiding of `F_E (x ⊠ x', y ⊠ y')` with `c ⊠ c'` is the pair of
  half-braidings. -/
  centralIso_halfBraiding (p : X.carrier × Y.bop.carrier) (p' : X'.carrier × Y'.bop.carrier)
      (c : C.carrier) (c' : C'.carrier) :
    ((centralIso p p').hom ▷ toProduct.functor.obj (c, c')) ≫
        ((E.functor.obj (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).2.β
          (toProduct.functor.obj (c, c'))).hom =
      μ toProduct.functor ((C.functor.obj p).1, (C'.functor.obj p').1) (c, c') ≫
        toProduct.functor.map
            (Prod.mkHom ((C.functor.obj p).2.β c).hom ((C'.functor.obj p').2.β c').hom) ≫
          δ toProduct.functor (c, c') ((C.functor.obj p).1, (C'.functor.obj p').1) ≫
            (toProduct.functor.obj (c, c') ◁ (centralIso p p').hom)

variable {C D : CentralAlg X Y} {C' D' : CentralAlg X' Y'} {PX : BrTensCat.Product X X' XX}
  {PY : BrTensCat.Product Y Y' YY} {CC DD : CentralAlg XX YY}

/-- A presentation of the centered bimodule category `Q`, between the central algebras `CC`
and `DD`, as the Deligne–Kelly product of the centered bimodule categories `M`, between `C`
and `D`, and `M'`, between `C'` and `D'`, where `CC` and `DD` are presented as the products
of `C` and `C'` and of `D` and `D'` by `PC` and `PD`. It consists of a presentation of the
underlying bimodule category of `Q` as the Deligne–Kelly product of those of `M` and `M'`,
`(m, m') ↦ m ⊠ m'`, under which the centered structure of `Q` at `m ⊠ m'` is the pair of
the centered structures of `M` and `M'`: for pairs `p` and `p'` it is the composite
`F_CC (p ⊠ p') ⊙ₗ (m ⊠ m') ≅ (F_C (p) ⊙ₗ m) ⊠ (F_C' (p') ⊙ₗ m') ≅
(m ⊙ᵣ F_D (p)) ⊠ (m' ⊙ᵣ F_D' (p')) ≅ (m ⊠ m') ⊙ᵣ F_DD (p ⊠ p')`. This is the monoidal
product of 2-morphisms of the Morita theory of braided tensor categories.

See more: brochier-jordan-snyder-dualizability p.44 -/
structure CenteredBimod.Product (M : CenteredBimod C D) (M' : CenteredBimod C' D')
    (PC : CentralAlg.Product C C' PX PY CC) (PD : CentralAlg.Product D D' PX PY DD)
    (Q : CenteredBimod CC DD) where
  /-- The presentation of the bimodule category of `Q` as `M ⊠ M'`. -/
  toExternalProduct :
    BimodCatB.ExternalProduct M.toBimodCatB M'.toBimodCatB PC.toProduct PD.toProduct Q.toBimodCatB
  /-- The centered structure of `Q` on `m ⊠ m'` is the pair of those of `M` and `M'`. -/
  centering_eq (p : X.carrier × Y.bop.carrier) (p' : X'.carrier × Y'.bop.carrier)
      (m : M.carrier) (m' : M'.carrier) :
    (Q.centering (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))
        ((toExternalProduct.functor.obj m).obj m')).hom =
      ((PC.centralIso p p').inv ⊵ₗ (toExternalProduct.functor.obj m).obj m') ≫
        (toExternalProduct.leftIso (C.functor.obj p).1 (C'.functor.obj p').1 m m').inv ≫
          (toExternalProduct.functor.map (M.centering p m).hom).app
              ((C'.functor.obj p').1 ⊙ₗ m') ≫
            (toExternalProduct.functor.obj (m ⊙ᵣ (D.functor.obj p).1)).map
                (M'.centering p' m').hom ≫
              (toExternalProduct.rightIso m m' (D.functor.obj p).1 (D'.functor.obj p').1).hom ≫
                ((toExternalProduct.functor.obj m).obj m' ⊴ᵣ (PD.centralIso p p').hom)

end PrTensor
