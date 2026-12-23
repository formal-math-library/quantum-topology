import Canon.Topology.Knot.FiniteType.JacobiDiagram.Symmetrization


noncomputable section

namespace JacobiDiagram

def externalFiltrationBC (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*) (k : ℕ) :
    Submodule R (JacobiDiagram X Y →₀ R) :=
  Finsupp.supported R R {D | D.IsBoundaryConnected ∧ D.externalCount ≤ k}

end JacobiDiagram
