import Canon.Cluster.SemifieldSeed

/-!
# The hatted variables of a seed

To every label `j` of a seed `(x, y, B)` with coefficients in a semifield belongs the element
`ŷ_j = y_j ∏ x_i ^ b_ij` of the ambient field. These elements mutate like the coefficients of the
seed, the sum of the field taking the place of the auxiliary addition, and the cluster variables of
the cluster algebra are monomials in `x` times quotients of polynomials in `ŷ` and in `y`.

## Main definition

* `Published.Cluster.hatY S j`: the element `ŷ_j` of the seed `S`.
-/

namespace Published.Cluster

open ClusterAlgebra _root_.Cluster

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {ι : Type*}

/-- The **hatted variable** `ŷ_j = y_j ∏ x_i ^ b_ij` of the seed `(x, y, B)` at the label `j`, an
element of the ambient field: the coefficient `y_j` times the Laurent monomial in the cluster whose
exponents form the column `j` of the exchange matrix.

See more: nakajima-quiver-varieties-cluster p.14
See more: hernandez-leclerc-cluster-algebras-quantum p.27
Convention: the coefficients lie in any semifield, as in Fomin and Zelevinsky, Cluster algebras IV; in the source they are the monomials `y_j = ∏ x_i ^ b_ij` in the frozen variables. -/
noncomputable def hatY [Fintype ι] (S : SemifieldSeed P F ι) (j : ι) : F :=
  SemifieldSeed.coeff (S.y j) * ∏ i, S.x i ^ S.B i j

end Published.Cluster
