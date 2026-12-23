/-
The string group of a finite-dimensional real inner product space.
-/
import Canon.Lemmas.HomotopyGroup.Basic
import Canon.Topology.VectorBundle.StringStructure
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# String groups

For a finite-dimensional real inner product space `V`, a string group of `V` is a topological
group `S` with a continuous homomorphism `p` to the spin group of `V` which is an isomorphism on
every homotopy group except the third, while the third homotopy group of `S` vanishes.

* `InnerProductSpace.IsStringGroup.inducedMap n f x`: the map `π_n(X, x) → π_n(Y, f x)` induced
  by a continuous map `f`.
* `InnerProductSpace.IsStringGroup.KillsThirdHomotopyGroup f x`: the maps induced by the
  continuous map `f` at the base point `x` are bijective for `n ≠ 3`, and `π_3(X, x)` is trivial.
* `InnerProductSpace.IsStringGroup V p`: the continuous homomorphism `p : S →ₜ* Spin(V)` makes
  the topological group `S` a string group of `V`.
-/

open scoped Topology Topology.Homotopy

namespace InnerProductSpace

/-- The map `π_n(X, x) → π_n(Y, f x)` of homotopy groups induced by a continuous map `f`: the
class of a map `γ` of the `n`-cube that sends the boundary to `x` goes to the class of `f ∘ γ`.
For `n = 0` it is the map of the sets of path components; for `n ≥ 1` it is a homomorphism of
groups. -/
def IsStringGroup.inducedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ)
    (f : C(X, Y)) (x : X) : π_ n X x → π_ n Y (f x) :=
  Quotient.map (GenLoop.map f) fun _ _ h => GenLoop.Homotopic.map f h

/-- The condition of a string group, for a continuous map `f` of topological spaces and a base
point `x`: the map `f` **kills the third homotopy group** at `x` when for every natural number
`n ≠ 3` the induced map `π_n(X, x) → π_n(Y, f x)` is bijective, and `π_3(X, x)` has one element
only. -/
def IsStringGroup.KillsThirdHomotopyGroup {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) : Prop :=
  (∀ n : ℕ, n ≠ 3 → Function.Bijective (IsStringGroup.inducedMap n f x)) ∧
    Subsingleton (π_ 3 X x)

/-- The continuous homomorphism `p` from the topological group `S` to the spin group `Spin(V)`
makes `S` a **string group** of the finite-dimensional real inner product space `V`: for every
natural number `n ≠ 3` the map from `π_n(S)` to `π_n(Spin(V))` induced by `p` is bijective, and
`π_3(S)` has one element only. For `n ≥ 1` the induced map is a homomorphism of groups, so it is
bijective exactly when it is an isomorphism; for `n = 0` it is the map of the sets of path
components. That such a group exists for `dim V ≥ 5` is a theorem of the literature, which is
not proved in this library.

Convention: no bound on `dim V` is asked: below dimension `5`, outside the source's range, the same two conditions are imposed on the library's `Spin(V)`; homotopy groups are taken at the identity elements; an isomorphism of homotopy groups (of sets for `n = 0`) is a bijective induced map.

See more: lurie-elliptic-survey p.36 -/
def IsStringGroup (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {S : Type*} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    (p : S →ₜ* spin V) : Prop :=
  IsStringGroup.KillsThirdHomotopyGroup (p : C(S, spin V)) 1

end InnerProductSpace
