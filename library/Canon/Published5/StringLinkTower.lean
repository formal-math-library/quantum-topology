/-
The homomorphisms between the monoids of string links modulo `C_l`-equivalence, after Habiro,
Claspers and finite type invariants of links, §5.2.
-/
import Canon.Clasper.StringLinkCkMonoid

/-!
# The tower of string links modulo `C_l`-equivalence

Let `S` be an oriented surface and `L(S, n)` the monoid of the `n`-string links in the thickened
surface `S × [0, 1]`.  The higher `l` is, the finer is `C_l`-equivalence, so that the quotient
monoids `L(S, n)/C_l` form a tower

`⋯ → L(S, n)/C_3 → L(S, n)/C_2 → L(S, n)/C_1`.

## Main definition

* `Published5.cProjection h`: the homomorphism from `L(S, n)/C_l` to `L(S, n)/C_k`, where `h` says
  that `C_l`-equivalence implies `C_k`-equivalence.
-/

open scoped Manifold ContDiff

namespace Published5

open Clasper StringLinkClass

/-- The canonical homomorphism `L(S, n)/C_l → L(S, n)/C_k` of the tower of the monoids of string
links modulo `C_l`-equivalence: it sends the `C_l`-class of a string link to its `C_k`-class.

The argument `h` says that `C_l`-equivalent string links are `C_k`-equivalent, without which no map
has this property.  For `1 ≤ k ≤ l` this is Proposition 3.7 of the source.

See more: habiro-claspers p.41
See more: habiro-claspers p.20
Convention: the source uses the map without a name and only for 1 ≤ k ≤ l; here k and l are any numbers for which C_l-equivalence implies C_k-equivalence, so that l = 0 gives the map from L(S, n) itself; S is any oriented Hausdorff surface, with or without boundary, compact and connected or not, and n may be 0. -/
noncomputable def cProjection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S]
    [IsManifold I ∞ S] {n : ℕ} {o : Manifold.Orientation I S} {x : Fin n ↪ I.interior S}
    {k l : ℕ} (h : cEquiv o x l ≤ cEquiv o x k) :
    (cEquiv o x l).Quotient →* (cEquiv o x k).Quotient :=
  Con.map _ _ h

end Published5
