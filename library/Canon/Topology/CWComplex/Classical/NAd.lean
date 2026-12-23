import Canon.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Homotopy.Basic

universe u v

open Set

namespace Topology

/-- An *n-ad* `(X; X₁, …, X_{n-1})` on a space `X`: `n - 1` closed subspaces of `X`, indexed by
`Fin (n - 1)` (the usual `Xᵢ` is `sub (i - 1)`). No nesting, disjointness or nonemptiness is
required. A 1-ad is just the space `X` (no subspaces); a 2-ad is a pair `(X, X₁)` with `X₁` closed.
For `n = 0` there are `0 - 1 = 0` subspaces, as for a 1-ad.

Original citation: May, Ponto, More Concise Algebraic Topology, §17.4.
See more: May, Bialgebras and Hopf algebras; May, A primer on spectral sequences.
Catalogue: ht-def-n-ad. -/
structure NAd (n : ℕ) (X : Type u) [TopologicalSpace X] where
  /-- The subspaces `X₁, …, X_{n-1}`, indexed from `0`. -/
  sub : Fin (n - 1) → Set X
  /-- Every subspace is closed in `X`. -/
  isClosed_sub : ∀ i, IsClosed (sub i)

namespace NAd

variable {n : ℕ} {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A *homotopy equivalence of n-ads* from `(X; X₁, …, X_{n-1})` to `(Y; Y₁, …, Y_{n-1})`: maps
of n-ads `toFun : X → Y` and `invFun : Y → X`, that is continuous maps with `toFun (Xᵢ) ⊆ Yᵢ` and
`invFun (Yᵢ) ⊆ Xᵢ` for every `i`, such that `invFun ∘ toFun` is homotopic to the identity of `X`
and `toFun ∘ invFun` to the identity of `Y` through maps of n-ads: every stage `H(t, -)` of each
homotopy carries every subspace into itself. In particular it restricts to a homotopy equivalence
`Xᵢ ≃ Yᵢ` for every `i`. For a 1-ad it is a homotopy equivalence of spaces. Only the existence of
the homotopies is recorded, as in Mathlib's `ContinuousMap.HomotopyEquiv`.

Original citation: May, Ponto, More Concise Algebraic Topology, §17.4.
See more: May, Bialgebras and Hopf algebras; May, A primer on spectral sequences.
Catalogue: ht-def-n-ad. -/
structure HomotopyEquiv (A : NAd n X) (B : NAd n Y) where
  /-- The forward map of n-ads `X → Y`. -/
  toFun : C(X, Y)
  /-- The backward map of n-ads `Y → X`. -/
  invFun : C(Y, X)
  /-- The forward map carries each `Xᵢ` into `Yᵢ`. -/
  mapsTo_toFun : ∀ i, MapsTo toFun (A.sub i) (B.sub i)
  /-- The backward map carries each `Yᵢ` into `Xᵢ`. -/
  mapsTo_invFun : ∀ i, MapsTo invFun (B.sub i) (A.sub i)
  /-- `invFun ∘ toFun ≃ id_X` through maps of n-ads. -/
  left_inv : (invFun.comp toFun).HomotopicWith (ContinuousMap.id X)
    fun h ↦ ∀ i, MapsTo h (A.sub i) (A.sub i)
  /-- `toFun ∘ invFun ≃ id_Y` through maps of n-ads. -/
  right_inv : (toFun.comp invFun).HomotopicWith (ContinuousMap.id Y)
    fun h ↦ ∀ i, MapsTo h (B.sub i) (B.sub i)

/-- A *CW n-ad*: the n-ad `(X; X₁, …, X_{n-1})` on a CW complex `X` (with its given CW structure,
`Topology.CWSpace X`) in which every subspace `Xᵢ` is a subcomplex, i.e. the carrier of a Mathlib
`Subcomplex` of the CW structure on `univ : Set X`: a closed union of open cells. The empty set
and `X` itself are subcomplexes; a closed set that is not a union of cells (a point inside a
1-cell) is not.

Original citation: May, Ponto, More Concise Algebraic Topology, §17.4.
See more: May, Bialgebras and Hopf algebras; May, A primer on spectral sequences.
Catalogue: ht-def-n-ad. -/
def IsCW [CWSpace X] (A : NAd n X) : Prop :=
  ∀ i, ∃ E : RelCWComplex.Subcomplex (univ : Set X), (E : Set X) = A.sub i

/-- An *m-cofibrant n-ad*: an n-ad `(X; X₁, …, X_{n-1})` that is homotopy equivalent as an n-ad
(`Topology.NAd.HomotopyEquiv`) to some CW n-ad `(Y; Y₁, …, Y_{n-1})`, with `Y` a CW complex in the
same universe as `X`. Every CW n-ad is m-cofibrant; so is the indiscrete two-point space with
any subspaces that are closed, though it is not Hausdorff and carries no CW structure. Each
subspace `Xᵢ` of an m-cofibrant n-ad has the homotopy type of a CW complex. A 2-ad `(X; X₁)` is
m-cofibrant exactly when the pair `(X, X₁)` is homotopy equivalent to a CW pair.

Original citation: May, Ponto, More Concise Algebraic Topology, §17.4.
See more: May, Bialgebras and Hopf algebras; May, A primer on spectral sequences.
Catalogue: ht-def-n-ad. -/
def IsMCofibrant (A : NAd n X) : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CWSpace Y) (B : NAd n Y),
    B.IsCW ∧ Nonempty (A.HomotopyEquiv B)

end NAd

end Topology
