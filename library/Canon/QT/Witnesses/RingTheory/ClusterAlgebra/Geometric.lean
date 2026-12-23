import Canon.RingTheory.ClusterAlgebra.Geometric
import Canon.RingTheory.ClusterAlgebra.Geometric.Sanity
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

noncomputable section

open ClusterAlgebra

namespace QT.Witnesses.RingTheory.ClusterAlgebra.Geometric

/-- The group ring `ℤ[p^{±1}]` of the infinite cyclic group is a domain. -/
instance isDomain_groupRing_int : IsDomain (MonoidAlgebra ℤ (Multiplicative ℤ)) :=
  inferInstance

/-- The `A₂` generalised exchange polynomials `1 + x_{1-i}` on the caterpillar `𝕋_{2,2}`, with
coefficients in `ℤ[p^{±1}]`, `P = Multiplicative ℤ` (Fomin–Zelevinsky, Cluster algebras I, §3,
conditions (3.1)-(3.2)). -/
def a₂Data : GeometricSanity.ex₂.ExchangeData (Multiplicative ℤ) :=
  GeometricSanity.a₂Data (Multiplicative ℤ)

end QT.Witnesses.RingTheory.ClusterAlgebra.Geometric

