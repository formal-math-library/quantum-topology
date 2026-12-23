import Canon.Other.Proofs.Lemmas.TQFT.Colouring.Basic
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Congr

/-!
# Components of bordisms with corners

A compact manifold with corners has finitely many connected components, and an equivalence of
bordisms with corners matches the components.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon.CornerBordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d} {W W' : Bordism X Y}

instance locallyConnectedSpace (M : CornerBordism W W') : LocallyConnectedSpace M.carrier :=
  have : LocallyConnectedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) :=
    inferInstanceAs (LocallyConnectedSpace (EuclideanSpace ℝ (Fin d) × EuclideanHalfSpace 1))
  have : LocallyConnectedSpace
      (ModelProd (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))
        (EuclideanHalfSpace 1)) :=
    inferInstanceAs (LocallyConnectedSpace
      (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1) × EuclideanHalfSpace 1))
  ChartedSpace.locallyConnectedSpace
    (ModelProd (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))
      (EuclideanHalfSpace 1)) M.carrier

instance finite_components (M : CornerBordism W W') : Finite (ConnectedComponents M.carrier) :=
  finite_connectedComponents M.carrier

end Canon.CornerBordism

end
