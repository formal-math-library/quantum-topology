import Canon.Skein.Cluster.FockGoncharov.PositiveSpace
import Canon.Skein.Cluster.FockGoncharov.Seed

/-!
# The seed tori of a lattice seed

A lattice seed gives two split tori with their positive structures: the seed `X`-torus, whose
characters are the lattice of the seed, and the seed `A`-torus, whose characters are its
quasidual lattice.
-/

noncomputable section

open AlgebraicGeometry Module

namespace ClusterEnsemble.LatticeSeed

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] (s : LatticeSeed I Λ)

def xPositive : PositiveTorus where
  Λ := Λ
  free := Module.Free.of_basis s.basis
  finite := Module.Finite.of_basis s.basis

def aPositive : PositiveTorus where
  Λ := s.quasidualLattice
  free := Module.Free.of_basis s.quasidualBasis
  finite := Module.Finite.of_basis s.quasidualBasis

end ClusterEnsemble.LatticeSeed
