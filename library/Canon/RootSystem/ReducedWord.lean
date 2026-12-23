/-
Simple reflections on the root lattice of a Cartan datum, reduced words, roots of a word.
-/
import Canon.QuantumGroup.CartanDatum
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Data.Finsupp.Single
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Reduced words in the Weyl group of a Cartan datum

The Weyl group of a Cartan datum `C` on `I` acts on the root lattice `I →₀ ℤ`, whose basis
vectors are the simple roots.  This file defines the simple reflections of the root lattice,
the product of the reflections along a word in `I`, reduced words, the reduced words of greatest
length (in finite type: the reduced words of the longest element of the Weyl group) and the
roots attached to the letters of a word.

The simple reflections of the weight lattice are `CartanDatum.simpleReflection`, in
`Canon.RootSystem.Basic`; the two actions are intertwined by `CartanDatum.toWeight`.  The word
product and the reduced words are the analogues, for the reflection group of a Cartan datum,
of `CoxeterSystem.wordProd` and `CoxeterSystem.IsReduced` in Mathlib.

## Main definitions

* `QuantumGroup.CartanDatum.rootLatticeReflection`: the reflection `s_i` of the root lattice.
* `QuantumGroup.CartanDatum.wordProd`: the composite `s_{i_1} ∘ ⋯ ∘ s_{i_r}` of a word.
* `QuantumGroup.CartanDatum.IsReducedWord`, `QuantumGroup.CartanDatum.IsLongestWord`.
* `QuantumGroup.CartanDatum.wordRoot`: the root `s_{i_1} ⋯ s_{i_{r-1}} (α_{i_r})`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The pairing `μ ↦ ⟨μ, α_i^∨⟩` of the root lattice with the `i`-th simple coroot: the additive
map with value `a i j` on the `j`-th simple root. -/
noncomputable def simpleCoroot (i : I) : (I →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun j => zmultiplesHom ℤ (C.cartan i j)

/-- The simple reflection `s_i` of the root lattice `I →₀ ℤ` of a Cartan datum:
`s_i μ = μ - ⟨μ, α_i^∨⟩ α_i`, so that `s_i α_j = α_j - a i j • α_i` on the simple roots.

See more: garoufalidis-le-q-holonomic p.25
See more: habiro-le-unified-simple-lie p.41
Convention: the reflections are taken on the root lattice, the free abelian group on the simple roots, and not on the real span of the roots. -/
noncomputable def rootLatticeReflection (i : I) : (I →₀ ℤ) →+ (I →₀ ℤ) :=
  AddMonoidHom.id (I →₀ ℤ) - (Finsupp.singleAddHom i).comp (C.simpleCoroot i)

/-- The element `s_{i_1} ⋯ s_{i_r}` of the Weyl group spelled by a word `[i_1, …, i_r]`, as an
additive endomorphism of the root lattice: the composite of the simple reflections, in which
the reflection of the last letter acts first.

See more: habiro-le-unified-simple-lie p.41
See more: garoufalidis-le-q-holonomic p.25 -/
noncomputable def wordProd (w : List I) : (I →₀ ℤ) →+ (I →₀ ℤ) :=
  w.foldr (fun i f => (C.rootLatticeReflection i).comp f) (AddMonoidHom.id (I →₀ ℤ))

/-- A word in the index set is reduced when no shorter word spells the same element of the Weyl
group, that is, has the same product of simple reflections.

See more: garoufalidis-le-q-holonomic p.25
See more: habiro-le-unified-simple-lie p.41 -/
def IsReducedWord (w : List I) : Prop :=
  ∀ w' : List I, C.wordProd w' = C.wordProd w → w.length ≤ w'.length

/-- A longest reduced word: a reduced word such that no reduced word is longer.  When the Weyl
group is finite these are the reduced words of its longest element; when it is infinite there
are none.

See more: habiro-le-unified-simple-lie p.41
See more: garoufalidis-le-q-holonomic p.26 -/
def IsLongestWord (w : List I) : Prop :=
  C.IsReducedWord w ∧ ∀ w' : List I, C.IsReducedWord w' → w'.length ≤ w.length

/-- The root `γ_r = s_{i_1} ⋯ s_{i_{r-1}} (α_{i_r})` attached to the `r`-th letter of a word
`[i_1, …, i_t]`, as an element of the root lattice.  Here the position `r` is counted from `0`,
so the reflections of the letters strictly before it are applied to the simple root of the
letter at it.

See more: garoufalidis-le-q-holonomic p.26
See more: habiro-le-unified-simple-lie p.41
Convention: defined for every word `w` and every position `r` of it, counted from `0`; the sources take for `w` a reduced word of the longest element of the Weyl group. -/
noncomputable def wordRoot (w : List I) (r : Fin w.length) : I →₀ ℤ :=
  C.wordProd (w.take r) (Finsupp.single (w.get r) 1)

end CartanDatum

end QuantumGroup
