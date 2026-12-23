import Canon.Other.Proofs.Category.MultiadditiveTensor
import Canon.Other.Proofs.Knot.Tangle.ArcDiagramAction
import Canon.Other.Proofs.LinkHomology.BarNatan.ArcDiagramAction
import Canon.Other.Proofs.LinkHomology.BarNatan.Kob

/-!
# Planar arc diagrams acting on Bar-Natan's complexes

A planar arc diagram acts on the complexes of `Kob` as a tensor product of complexes does, through
its multiadditive action on `Cob³/l`.
-/

namespace Canon.ArcCode

open CategoryTheory BarNatan

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) {R : Type*} [CommRing R]

instance : (D.cobFunctor R).IsMultiadditive :=
  ⟨fun f i g g' => D.cobFunctor_map_update_add f i g g'⟩

/-- The tensor product of complexes formed through the action of an arc diagram's code on
smoothings and cobordisms. -/
noncomputable def kobOp (K : ∀ i, Kob R (k i)) : Kob R l :=
  haveI := fun i => (K i).property
  ⟨(D.cobFunctor R).tensorComplex fun i => (K i).obj, inferInstance⟩

end Canon.ArcCode

namespace Canon.PlanarArcDiagram

open BarNatan

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {R : Type*} [CommRing R]

/-- The operation of a planar arc diagram on complexes: the tensor product of the complexes formed
through the action of the diagram on smoothings and cobordisms.



-/
noncomputable def kobOp (D : PlanarArcDiagram k l) (K : ∀ i, Kob R (k i)) : Kob R l :=
  D.toArcCode.kobOp K

end Canon.PlanarArcDiagram
