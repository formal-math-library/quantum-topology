import Canon.AlgebraicTopology.TQFT.TCFT.DiscChain

open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.TCFT.DiscChain

/-- A disjoint union of Riemann surfaces is a Riemann surface: the carrier of a nodal union. -/
instance riemannSurfaceSum (X Y : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] :
    RiemannSurface (X ⊕ Y) where

end QT.Witnesses.AlgebraicTopology.TQFT.TCFT.DiscChain
