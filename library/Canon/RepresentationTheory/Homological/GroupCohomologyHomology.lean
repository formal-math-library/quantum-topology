import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-!
# Group cohomology and group homology

For a group `π` and a `π`-module `B`, that is, an abelian group with an action of `π` or a module
over the integral group ring `ℤ[π]`, the cohomology groups are `Hⁿ(π; B) = Extⁿ_{ℤ[π]}(ℤ, B)` and
the homology groups are `Hₙ(π; B) = Torₙ^{ℤ[π]}(ℤ, B)`, where `ℤ` carries the trivial action.
Mathlib has both, for representations over any commutative ring, as the (co)homology of the
complexes of inhomogeneous (co)chains, with the comparisons `groupCohomologyIsoExt` and
`groupHomologyIsoTor`.

## Main definitions

* `groupCohomologyHomology B n`: the pair `(Hⁿ(π; B), Hₙ(π; B))`.
-/

universe u

/-- The cohomology and the homology of a group `π` with coefficients in a `π`-module `B`, in
degree `n ≥ 0`: the pair of the `n`-th cohomology group `Hⁿ(π; B) = Extⁿ_{ℤ[π]}(ℤ, B)` and the
`n`-th homology group `Hₙ(π; B) = Torₙ^{ℤ[π]}(ℤ, B)`, where `ℤ` is the trivial `π`-module. A
`π`-module is taken as a representation of `π`, an object of `Rep k π`, over any commutative
ring `k` in place of `ℤ`, and the two groups are Mathlib's `groupCohomology B n` and
`groupHomology B n`, which are `k`-modules.
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.99.
See more: Miller, Lectures on Algebraic Topology, Lecture 52, after Lemma 52.1; Manning–Wang, Cohomology
and the Bowditch boundary, arXiv:1806.07074, Notation 2.16; Guillou, Equivariant homotopy and
cohomology, Definition 1.3.15 -/
noncomputable def groupCohomologyHomology {k π : Type u} [CommRing k] [Group π] (B : Rep k π)
    (n : ℕ) : ModuleCat k × ModuleCat k :=
  (groupCohomology B n, groupHomology B n)
