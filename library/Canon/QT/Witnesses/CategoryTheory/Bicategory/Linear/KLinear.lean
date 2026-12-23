import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.CategoryTheory.Bicategory.Linear.KLinear.Sanity
import Mathlib.CategoryTheory.Products.Basic

open CategoryTheory CategoryTheory.Bicategory Limits ZeroObject

noncomputable section

namespace QT.Witnesses.CategoryTheory.Bicategory.Linear.KLinear

open _root_.CategoryTheory.KLinearSanity.ZeroCat

/-- On `BModℚ`, the relation `∼_S` for `S` the 2-arrows factoring through the rank-one
projection `(x, y) ↦ (x, 0)` of `ℚ²` is an equivalence relation on the 2-category; it is not
equality, since it identifies that projection with `0`.
Catalogue: qt-def-equivalence-relation-on-a-2-category. -/
theorem simS :
    Bicategory.Congruence (idealRel ℚ firstProjSet : HomRel₂ DeloopingModQ) :=
  Bicategory.idealRel_congruence ℚ firstProjSet

/-- A pair of zero objects is a zero object of the product category. -/
theorem isZero_pair {C D : Type 1} [Category.{0} C] [Category.{0} D] {X : C} {Y : D}
    (hX : IsZero X) (hY : IsZero Y) : IsZero ((X, Y) : C × D) :=
  isZero_mk'
    (fun Z => ⟨⟨(hX.to_ Z.1, hY.to_ Z.2)⟩, fun _ _ => Prod.ext (hX.eq_of_src _ _)
      (hY.eq_of_src _ _)⟩)
    (fun Z => ⟨⟨(hX.from_ Z.1, hY.from_ Z.2)⟩, fun _ _ => Prod.ext (hX.eq_of_tgt _ _)
      (hY.eq_of_tgt _ _)⟩)

/-- `ModuleCat ℚ × ModuleCat ℚ` as an object of the 2-category of categories with a zero
object. -/
def modQSq : KLinearSanity.ZeroCat.{0, 1} where
  carrier := ModuleCat.{0} ℚ × ModuleCat.{0} ℚ
  hasZero := ⟨⟨(0, 0), isZero_pair (isZero_zero _) (isZero_zero _)⟩⟩

/-- The inclusion `V ↦ (V, 0)` of the first factor, a 1-arrow `modQ ⟶ modQ × modQ`. -/
def inl : modQ ⟶ modQSq where
  toFunctor := (𝟭 (ModuleCat.{0} ℚ)).prod' ((Functor.const (ModuleCat.{0} ℚ)).obj 0)
  map_isZero hX := isZero_pair hX (isZero_zero _)

/-- The cokernel of the inclusion of the first factor of `ModuleCat ℚ × ModuleCat ℚ`: the
quotient functor identifying the arrows that factor through some `(V, 0)`.
Catalogue: qt-def-cokernel-of-a-1-arrow-in-a-k-linear-2-category. -/
theorem cokInl : IsCokernel inl (cokerπ inl) :=
  isCokernel_cokerπ inl

end QT.Witnesses.CategoryTheory.Bicategory.Linear.KLinear
