import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Published2.DeligneSwap.External
import Canon.Published2.ExternalProduct.Regular

/-!
# Tests for the identity bimodule category of a Deligne tensor product
-/

namespace Published2.ExternalProduct.RegularTest

open CategoryTheory MonoidalCategory TensorCat
open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, v, u} k}

/-- The product of two identity bimodule categories takes the value `m ⊠ n` at `(m, n)`. -/
theorem regular_obj (T T' : FinTensorCat.Product C D E) (e : T.functor ≅ T'.functor)
    [e.hom.IsMonoidal] (m : C.carrier) (n : D.carrier) :
    ((regular T T' e).functor.obj m).obj n = T.functor.obj (m, n) :=
  rfl

instance (T : FinTensorCat.Product C D E) : (Iso.refl T.functor).hom.IsMonoidal :=
  inferInstanceAs (NatTrans.IsMonoidal (𝟙 T.functor))

/-- Followed by the change from the second presentation to the first, the comparison of the right
actions is the one that the first presentation alone gives. -/
theorem regular_rightIso_comp (T T' : FinTensorCat.Product C D E) (e : T.functor ≅ T'.functor)
    [e.hom.IsMonoidal] (m c : C.carrier) (n d : D.carrier) :
    ((regular T T' e).rightIso m n c d).hom ≫ (T.functor.obj (m, n) ◁ e.inv.app (c, d)) =
      ((regular T T (Iso.refl _)).rightIso m n c d).hom :=
  (Category.assoc _ _ _).trans (congrArg (Functor.OplaxMonoidal.δ T.functor (m, n) (c, d) ≫ ·)
    ((MonoidalCategory.whiskerLeft_comp (C := E.carrier) _ _ _).symm.trans
      (congrArg (T.functor.obj (m, n) ◁ ·) (e.hom_inv_id_app (c, d)))))

/-- The exchange of the factors carries the product of the identity bimodule categories of `C` and
`D` to that of `D` and `C`. -/
theorem external_regular (T : FinTensorCat.Product C D E) :
    DeligneSwap.external (regular T T (Iso.refl _)) =
      regular (DeligneSwap.product T) (DeligneSwap.product T) (Iso.refl _) :=
  rfl

/-- For every finite tensor category `C`, the identity bimodule category of `C ⊠ Vect = C` is the
product of the identity bimodule categories of `C` and of `Vect`. -/
theorem exists_regular_vect {k : Type w} [Field k] (C : FinTensorCat.{w, w, w + 1} k) :
    ∃ U : FinTensorCat.Product C (FinTensorCat.vect k) C, U.IsRightUnit ∧
      Nonempty (FinBimodCat.ExternalProduct (FinBimodCat.regular C)
        (FinBimodCat.regular (FinTensorCat.vect k)) U U (FinBimodCat.regular C)) :=
  ⟨C.rightUnitProduct, C.rightUnitProduct_isRightUnit, ⟨regular _ _ (Iso.refl _)⟩⟩

end Published2.ExternalProduct.RegularTest
