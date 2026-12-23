import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Published2.DeligneSwap
import Canon.TensorCat.TC.Presentation
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Tests for the symmetry of the Deligne tensor product
-/

namespace Published2.DeligneSwap.Test

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

section Product

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, v, u} k} (T : FinTensorCat.Product C D E)

/-- The exchanged product takes the value `c ⊠ d` at `(d, c)`. -/
theorem product_obj (c : C.carrier) (d : D.carrier) :
    (product T).functor.obj (d, c) = T.functor.obj (c, d) :=
  rfl

/-- Exchanging the factors twice changes nothing. -/
theorem product_product : product (product T) = T :=
  rfl

/-- The structure morphism of the exchanged product at `(d, c)` and `(d', c')` is that of the
product at `(c, d)` and `(c', d')`. -/
theorem μ_product (c c' : C.carrier) (d d' : D.carrier) :
    μ (product T).functor (d, c) (d', c') = μ T.functor (c, d) (c', d') :=
  rfl

end Product

section Flip

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, w, w + 1} k}
  (T : FinTensorCat.Product C D E)

/-- A presentation as `D ⊠ C` differs from one as `C ⊠ D` by the exchange of the factors exactly
when its functor is isomorphic, as a monoidal functor, to that of the exchanged product. -/
theorem isFlip_iff (T' : FinTensorCat.Product D C E) :
    T.IsFlip T' ↔ ∃ e : (product T).functor ≅ T'.functor, e.hom.IsMonoidal := by
  constructor
  · rintro ⟨φ, h1, h2, h3⟩
    refine ⟨NatIso.ofComponents (fun x => φ x.2 x.1) fun f => h1 f.2 f.1, ⟨h3, fun x y => ?_⟩⟩
    exact h2 x.2 y.2 x.1 y.1
  · rintro ⟨e, he⟩
    exact ⟨fun c d => e.app (d, c), fun f g => e.hom.naturality (Prod.mkHom g f),
      fun c c' d d' => he.tensor (d, c) (d', c'), he.unit⟩

/-- An exchanged product differs from the product by the exchange of the factors. -/
theorem isFlip_product : T.IsFlip (product T) :=
  (isFlip_iff T _).2 ⟨Iso.refl _, inferInstanceAs (NatTrans.IsMonoidal (𝟙 _))⟩

/-- The exchange carries the right unit constraint `C ⊠ Vect ≌ C` to the left one. -/
theorem isLeftUnit_product_iff (U : FinTensorCat.Product C (FinTensorCat.vect k) C) :
    (product U).IsLeftUnit ↔ U.IsRightUnit :=
  Iff.rfl

/-- Every finite tensor category `C` is a product `Vect ⊠ C`: exchange the factors of `C ⊠ Vect`. -/
theorem exists_isLeftUnit (C : FinTensorCat.{w, w, w + 1} k) :
    ∃ U : FinTensorCat.Product (FinTensorCat.vect k) C C, U.IsLeftUnit :=
  ⟨product C.rightUnitProduct, (isLeftUnit_product_iff _).2 C.rightUnitProduct_isRightUnit⟩

end Flip

end Published2.DeligneSwap.Test
