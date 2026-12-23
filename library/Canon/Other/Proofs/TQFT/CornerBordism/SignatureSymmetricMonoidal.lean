import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureCoherenceLaws
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureModification

/-!
# The componentwise signature bordism bicategory is symmetric monoidal

Closed oriented one-manifolds, surfaces with componentwise signature structure and classes of
three-manifolds with componentwise signature structure form a symmetric monoidal bicategory under
disjoint union.

## Main results

* `Canon.SignatureBordismBicategory.symmetricMonoidalBicategory`.
-/

open CategoryTheory

noncomputable section

namespace Canon.SignatureBordismBicategory

open SymmetricMonoidalBicategoryData

/-- The associator, the unitors and the braiding of disjoint union are transformations. -/
theorem isTransformation : IsTransformation SignatureBordismBicategory where
  associatorNat_natural := associatorNat_natural
  associatorNat_id := associatorNat_id
  associatorNat_comp := associatorNat_comp
  leftUnitorNat_natural := leftUnitorNat_natural
  leftUnitorNat_id := leftUnitorNat_id
  leftUnitorNat_comp := leftUnitorNat_comp
  rightUnitorNat_natural := rightUnitorNat_natural
  rightUnitorNat_id := rightUnitorNat_id
  rightUnitorNat_comp := rightUnitorNat_comp
  braidingNat_natural := braidingNat_natural
  braidingNat_id := braidingNat_id
  braidingNat_comp := braidingNat_comp

/-- The coherence 2-cells of disjoint union are modifications. -/
theorem isModification : IsModification SignatureBordismBicategory where
  pentagonator_natural := pentagonator_natural
  middleUnit_natural := middleUnit_natural
  leftUnit_natural := leftUnit_natural
  rightUnit_natural := rightUnit_natural
  hexagonatorForward_natural := hexagonatorForward_natural
  hexagonatorReverse_natural := hexagonatorReverse_natural
  syllepsis_natural := syllepsis_natural

/-- The componentwise signature bordism bicategory is symmetric monoidal under disjoint union.


-/
instance symmetricMonoidalBicategory :
    SymmetricMonoidalBicategory SignatureBordismBicategory where
  isTransformation := isTransformation
  isModification := isModification
  sm1 := sm₁
  sm2i := sm₂i
  sm2ii := sm₂ii
  sm3i := sm₃i
  sm3ii := sm₃ii
  sm4 := sm₄
  sm5 := sm₅
  sm6i := sm₆i
  sm6ii := sm₆ii
  sm7 := sm₇

end Canon.SignatureBordismBicategory

end
