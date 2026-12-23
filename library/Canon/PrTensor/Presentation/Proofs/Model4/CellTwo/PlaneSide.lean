import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.ObjectPlane
import Canon.PrTensor.Presentation.Proofs.Model4.Core.TransposeMorphisms

/-!
# A constant plane over a point of a plane

A morphism of the transposed constant plane of a braided tensor category to the boxes of a plane
over one point of the second preorder gives functors to these boxes that turn both compositions
into the tensor product, compatibly with the interchange and the exchange of middle factors by
the braiding.

## Main definitions

* `BraidedDualizability.BrTensModel.Plane.sideHom`: the morphism of the collages over the point;
* `BraidedDualizability.BrTensModel.Plane.sideμ`, `Plane.sideε`: the comparisons of the
  compositions and units in the other direction.

## Main results

* `BraidedDualizability.BrTensModel.Plane.side_exchange`: the exchange of middle factors;
* `BraidedDualizability.BrTensModel.Plane.side_unit`: the units compose to units;
* `BraidedDualizability.BrTensModel.Plane.side_point`: the two units agree.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace Plane

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (V : Plane k Q P) {i : P}
  (F : PlaneHom (braidedPlane A Q).transpose
    (V.restrict OrderHom.id (OrderHom.const (Fin 1) i)))

/-- The morphism of the collages over the point. -/
abbrev sideHom : CollageHom ((braidedPlane A Q).col 0 0 le_rfl) (V.row i i le_rfl) :=
  F.row 0 0 le_rfl

/-- The functor to a cell over the point. -/
abbrev side {p q : Q} (g : p ≤ q) : A.Obj ⥤ (V.row i i le_rfl).Cell p q g :=
  (V.sideHom F).app p q g

/-- The comparison of the composition in the other direction. -/
abbrev sideμ {p q : Q} (g : p ≤ q) (x y : A.Obj) :
    (V.vprod (le_refl i) (le_refl i)).obj g ((V.side F g).obj x) ((V.side F g).obj y) ≅
      (V.side F g).obj (x ⊗ y) :=
  F.vμ (p := 0) (q := 0) (r := 0) le_rfl le_rfl g x y

/-- The comparison of the units in the other direction. -/
abbrev sideε {p q : Q} (g : p ≤ q) :
    (V.vpoint i).cell p q g ≅ (V.side F g).obj (𝟙_ A.Obj) :=
  F.vε 0 g

/-- The comparison of the composition over the point. -/
abbrev sideν {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (x y : A.Obj) :
    (V.row i i le_rfl).mul g g' ((V.side F g).obj x) ((V.side F g').obj y) ≅
      (V.side F (g.trans g')).obj (x ⊗ y) :=
  (V.sideHom F).μ g g' x y

/-- The comparisons carry the interchange to the exchange of middle factors. -/
theorem side_exchange {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (a b c d : A.Obj) :
    ((V.vprod (le_refl i) (le_refl i)).interchange g g' ((V.side F g).obj a)
          ((V.side F g).obj b) ((V.side F g').obj c) ((V.side F g').obj d)).hom ≫
        (V.vprod (le_refl i) (le_refl i)).map (g.trans g') (V.sideν F g g' a c).hom
            (V.sideν F g g' b d).hom ≫
          (V.sideμ F (g.trans g') (a ⊗ c) (b ⊗ d)).hom ≫
            (V.side F (g.trans g')).map (tensorμ a c b d) =
      (V.row i i le_rfl).mulHom g g' (V.sideμ F g a b).hom (V.sideμ F g' c d).hom ≫
        (V.sideν F g g' (a ⊗ b) (c ⊗ d)).hom := by
  have e := F.vμ_comp (p := 0) (q := 0) (r := 0) (le_refl (0 : Fin 1)) (le_refl (0 : Fin 1))
    g g' a b c d
  have e' : (V.side F (g.trans g')).map (tensorδ a c b d) ≫
      (V.side F (g.trans g')).map (tensorμ a c b d) = 𝟙 _ := by
    rw [← Functor.map_comp, tensorδ_tensorμ, CategoryTheory.Functor.map_id]
  refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e))).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (_ ≫ ·) e').trans (Category.comp_id _)

/-- The units in the other direction compose to units. -/
theorem side_unit {p q r : Q} (g : p ≤ q) (g' : q ≤ r) :
    (V.row i i le_rfl).mulHom g g' (V.sideε F g).hom (V.sideε F g').hom ≫
        (V.sideν F g g' (𝟙_ A.Obj) (𝟙_ A.Obj)).hom ≫
          (V.side F (g.trans g')).map (λ_ (𝟙_ A.Obj)).hom =
      ((V.vpoint i).compIso g g').hom ≫ (V.sideε F (g.trans g')).hom :=
  (F.vε_comp 0 g g').symm

/-- The two units agree over the points. -/
theorem side_point (p : Q) :
    ((V.vpoint i).unitIso p).hom ≫ (V.sideε F (le_refl p)).hom = ((V.sideHom F).ε p).hom := by
  refine (F.vε_unit 0 p).trans ?_
  exact (congrArg (_ ≫ ·) ((V.side F (le_refl p)).map_id _)).trans (Category.comp_id _)

end Plane

end BraidedDualizability.BrTensModel

end
