import Canon.Topology.FiberBundle.Principal

noncomputable section

open MulOpposite

universe u v w

/-- A `G`-local system on `X`, for a discrete group `G`: a principal `G`-bundle over `X`.  Thus
it is a space with a right action of `G` and an invariant projection to `X` which, near every
point of `X`, is equivariantly the product with `G`, acted on by right multiplication; the
transition functions are locally constant, which is the topological form of a flat connection.
For `G : Type v` and `X : Type u` the total space lies in `Type (max u v)`.

See more: fock-goncharov-moduli-local-systems p.7; fock-goncharov-moduli-local-systems p.7
Convention: a flat connection is read as the discrete topology on the structure group, so a Lie or algebraic group enters as the discrete group of its points. -/
abbrev GLocalSystem (G : Type v) [Group G] [TopologicalSpace G] [DiscreteTopology G] (X : Type u)
    [TopologicalSpace X] : Type _ :=
  PrincipalBundle.{max u v} G X
