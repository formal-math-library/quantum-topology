import Canon.TangleGeneral.DimensionZero.Proofs.StageOne
import Canon.TangleGeneral.DimensionZero.Proofs.ToLabelled

/-!
# The empty tangle and the framed point among configurations

The map from tangles of dimension zero to labelled configurations carries the empty tangles to
the empty configurations and the framed point to the configuration of the origin in the only cell.

## Main results

* `TangleGeneral.DimensionZero.empty_toLabelled`: the empty tangles go to the empty
  configurations.
* `TangleGeneral.DimensionZero.point_toLabelled`: the framed point goes to the origin.
* `TangleGeneral.DimensionZero.desc_point_toLabelled`: the cell of the framed point goes to the
  cell of the origin.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.DimensionZero

variable {k : ℕ}

/-- The empty tangles go to the empty configurations. -/
theorem empty_toLabelled (k : ℕ) :
    Tang.empty 0 k 0 ≫ toLabelled k = toPointDiagram _ ≫ emptyHom (k + 0) := by
  ext K L I : 6
  exact restrict_toSpread_empty I

/-- The framed point goes to the origin in the only cell. -/
theorem point_toLabelled (k : ℕ) :
    ((toLabelled k).app (op (cellIndex (k + 0) k))).app (op ⦋0⦌) (Tang.point 0 k 0) =
      originVertex fun i : Fin (k + 0) => CubeBoundary.cellIndex_len_of_lt i.isLt :=
  toLabelled_point k

/-- A map out of a representable, followed by a map, classifies the image of its point. -/
theorem desc_comp_hom {N : ℕ} {a : Fin N → SimplexCategory} {C D : NUpleSimplicialSpace.{0} N}
    (c : (C.obj (op a)) _⦋0⦌) (φ : C ⟶ D) :
    representable.desc c ≫ φ = representable.desc ((φ.app (op a)).app (op ⦋0⦌) c) := by
  ext K L f : 6
  exact (NatTrans.naturality_apply (φ.app K) (L.unop.const ⦋0⦌ 0).op _).trans
    (congrArg _ (ConcreteCategory.congr_hom (congr_app (φ.naturality _) (op ⦋0⦌)) c))

/-- The cell of the framed point goes to the cell of the origin. -/
theorem desc_point_toLabelled (k : ℕ) :
    representable.desc (C := Tang 0 k 0) (Tang.point 0 k 0) ≫ toLabelled k =
      originHom fun i : Fin (k + 0) => CubeBoundary.cellIndex_len_of_lt i.isLt := by
  rw [desc_comp_hom, point_toLabelled]
  rfl

end TangleGeneral.DimensionZero
