/-
The symmetric product of a topological space, with its quotient map.
-/
import Mathlib.Data.Sym.Basic
import Mathlib.Topology.ContinuousMap.Basic

/-!
# The symmetric product of a topological space

The `n`-fold symmetric product of a space `X` is the space of unordered `n`-tuples of points of
`X`, repetitions allowed: the quotient of the product `X ^ n` by the symmetric group permuting the
coordinates, with the quotient topology.  Here its points are the multisets of cardinality `n`
(Mathlib's `Sym X n`), and the topology is the one coinduced from `X ^ n` by the map sending a
tuple to the multiset of its entries; the tests identify the result with the orbit space.

## Main definitions

* `Topology.symmetricProduct`: the topology of `Sym^n(X)` together with the quotient map
  `π : X ^ n → Sym^n(X)`.
-/

universe u

/-- The `n`-fold symmetric product `Sym^n(X)` of a topological space `X`, with its quotient map
`π : X ^ n → Sym^n(X)`.  The points of `Sym^n(X)` are the unordered `n`-tuples of points of `X`,
that is, the multisets of cardinality `n`.  The value is the pair of the topology of `Sym^n(X)`
and the map `π`: the map sends an ordered `n`-tuple, a point of the product of `n` copies of `X`,
to the multiset of its entries, and the topology is the quotient topology, coinduced by `π` from
the product topology.

See more: ozsvath-szabo-holomorphic-disks p.1
Convention: the space is realised on the multisets of cardinality n, with which the orbit space of the symmetric group permuting the coordinates of n-tuples is identified by sending the orbit of a tuple to the multiset of its entries. -/
def Topology.symmetricProduct (X : Type u) [TopologicalSpace X] (n : ℕ) :
    Σ t : TopologicalSpace (Sym X n), @ContinuousMap (Fin n → X) (Sym X n) _ t :=
  ⟨TopologicalSpace.coinduced (fun x : Fin n → X => Sym.ofVector (List.Vector.ofFn x))
      inferInstance,
    @ContinuousMap.mk _ _ _ (_) (fun x => Sym.ofVector (List.Vector.ofFn x))
      continuous_coinduced_rng⟩
