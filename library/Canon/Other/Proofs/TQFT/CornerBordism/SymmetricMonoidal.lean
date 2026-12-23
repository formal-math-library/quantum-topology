import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Coherence
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Modification
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ModificationBraiding
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Transformation

/-!
# Bordisms with corners as a symmetric monoidal bicategory

Oriented manifolds of dimensions `d`, `d + 1` and `d + 2` form a symmetric monoidal bicategory
under disjoint union: the squares of the associator, the unitors and the braiding are
transformations, the coherence 2-cells are modifications, and the equations hold.

## Main results

* `Canon.BordismBicategory.symmetricMonoidalBicategory`.
-/

open CategoryTheory

noncomputable section

namespace Canon.BordismBicategory

open SymmetricMonoidalBicategoryData

variable {d : ℕ}

/-- The associator, the unitors and the braiding of disjoint union are transformations. -/
theorem isTransformation : IsTransformation (BordismBicategory d) where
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
theorem isModification : IsModification (BordismBicategory d) where
  pentagonator_natural := pentagonator_natural
  middleUnit_natural := middleUnit_natural
  leftUnit_natural := leftUnit_natural
  rightUnit_natural := rightUnit_natural
  hexagonatorForward_natural := hexagonatorForward_natural
  hexagonatorReverse_natural := hexagonatorReverse_natural
  syllepsis_natural := syllepsis_natural

/-- Oriented `d`-manifolds, their bordisms, and the diffeomorphism classes of bordisms with
corners between these form a symmetric monoidal bicategory under disjoint union.
-/
instance symmetricMonoidalBicategory : SymmetricMonoidalBicategory (BordismBicategory d) where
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

end Canon.BordismBicategory

end
