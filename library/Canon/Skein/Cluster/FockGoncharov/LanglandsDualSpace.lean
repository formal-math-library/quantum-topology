import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.SpacesAndSchemes


noncomputable section

open AlgebraicGeometry

namespace ClusterEnsemble.Seed

variable {I : Type} [Fintype I] [DecidableEq I] (s : Seed I)

def langlandsDualAPositiveSpace : PositiveSpace.{0} :=
  s.langlandsDual.toLatticeSeed.aPositiveSpace

def langlandsDualXPositiveSpace : PositiveSpace.{0} :=
  s.langlandsDual.toLatticeSeed.xPositiveSpace

/-- The seed of a coordinate system of the Langlands dual `A`-space of `s`: the objects of the
coordinate groupoid of that space are the seeds of the class of the dual seed. -/
def langlandsDualAPositiveSpace.seed (α : s.langlandsDualAPositiveSpace.G) :
    LatticeSeed I (I → ℤ) :=
  α.obj.as.as

/-- The seed of a coordinate system of the Langlands dual `X`-space of `s`. -/
def langlandsDualXPositiveSpace.seed (α : s.langlandsDualXPositiveSpace.G) :
    LatticeSeed I (I → ℤ) :=
  α.obj.as.as

end ClusterEnsemble.Seed
