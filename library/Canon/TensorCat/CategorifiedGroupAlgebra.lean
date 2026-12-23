/-
The categorified twisted group algebra of a finite group at a level.
-/
import Canon.TensorCat.TwistedGroupCategory

/-!
# The categorified twisted group algebra of a finite group

A level of a finite group `G` is represented by a normalized cocycle of hermitian lines: a line
`K x y` for every pair of elements and isomorphisms between the two ways to bracket three
elements, coherent on four.  The vector bundles over `G`, with the convolution product twisted
by these lines, form a tensor category `R_(G, λ)`, a categorified twisted group algebra of `G`.
It is the notion `TensorCat.twistedGroupCategory` of the cocycle.

## Main definitions

* `TensorCat.categorifiedGroupAlgebra τ`: the tensor category `R_(G, λ)` for the cocycle `τ` of
  hermitian lines that represents the level `λ`.
-/

namespace TensorCat

open groupCohomology

/-- The twisted group category `R_(G, λ)` of a finite group `G`, for a normalized cocycle `τ`
of hermitian lines representing the level `λ`: the tensor category of the complex vector
bundles over `G`, that is of the `G`-graded complex vector spaces, with the twisted convolution
product `(W ⊗ W')_z = ⊕_{x y = z} K_{x,y} ⊗ W_x ⊗ W'_y` and the associativity constraint given
by the isomorphisms `K_{x,y} ⊗ K_{xy,z} → K_{x,yz} ⊗ K_{y,z}` of the cocycle.  It is a
categorified twisted group algebra of `G`.

See more: freed-remarks-chern-simons p.18
See more: fhlt-tqft-compact-lie-groups p.14
See more: fhlt-tqft-compact-lie-groups p.14
Convention: the level is given by its cocycle `τ`; vector bundles have finite rank, so the graded spaces are finite-dimensional; the category is written in the bases of a frame of `τ` as in `TensorCat.twistedGroupCategory`, and two frames give tensor equivalent categories. -/
noncomputable def categorifiedGroupAlgebra {G : Type} [Group G] [Finite G]
    (τ : HermitianLineCocycle G) : FinTensorCat.{0, 0, 1} ℂ :=
  twistedGroupCategory τ

end TensorCat
