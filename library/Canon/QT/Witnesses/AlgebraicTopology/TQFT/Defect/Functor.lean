import Canon.AlgebraicTopology.TQFT.Defect.Functor
import Mathlib.CategoryTheory.Monoidal.Free.Basic

open CategoryTheory MonoidalCategory

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.Defect.Functor

/-- The objects of `Bord^def_1(D)`: words in signed `D_1`-labelled points (monoidal, no braiding).
-/
abbrev bordOneObjects (D : DefectData.{0} 1) : Type := FreeMonoidalCategory (D.labels 1 × ℤˣ)

/-- `h_*` on objects: relabel every point along `h_1`, keeping its sign. -/
def relabelObjects {D D' : DefectData.{0} 1} (h : D ⟶ D') :
    bordOneObjects D ⥤ bordOneObjects D' :=
  FreeMonoidalCategory.project fun x => FreeMonoidalCategory.of (Prod.map (h.1 1) id x)

/-- The relabelling is monoidal. -/
instance {D D' : DefectData.{0} 1} (h : D ⟶ D') : (relabelObjects h).Monoidal := by
  unfold relabelObjects; infer_instance

end QT.Witnesses.AlgebraicTopology.TQFT.Defect.Functor
