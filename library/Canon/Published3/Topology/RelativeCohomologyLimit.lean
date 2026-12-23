import Canon.Lemmas.Links3.Topology.RelativeCohomologySquares
import Canon.Lemmas.RelativeCohomology.ComplRestrict

/-!
# Direct limits of the relative cohomology of decreasing pairs

Let `S p` and `T p` be subsets of a space `X` that become smaller as the index `p` of a directed
set grows, for instance neighbourhoods of a point, or the complements of the compact subsets of
`X`.  The relative cohomology groups `H^n(X, S p)` and `H^n(S p, T p)` with the restriction
homomorphisms form directed systems, and the homomorphisms in the exact sequences of the triples
`T p ⊆ S p ⊆ X` are compatible with the restrictions.  In the limit they give a sequence

`lim H^n(X, S p) → lim H^n(X, T p) → lim H^n(S p, T p) → lim H^(n + 1)(X, S p)`,

which is exact, as direct limits are exact.

## Main definitions

* `Published3.RelativeCohomology.spaceLimit`: the direct limit of the groups `H^n(X, S p)`.
* `Published3.RelativeCohomology.pairLimit`: the direct limit of the groups `H^n(S p, T p)`.
* `Published3.RelativeCohomology.limitInclusion`, `limitRestriction`, `limitConnecting`: the
  three homomorphisms of the limit sequence.
-/

universe u v w x

open AlgebraicTopology

namespace Published3.RelativeCohomology

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A] {ι : Type x} [Preorder ι] {S T : ι → Set X}

open Classical in
/-- The **direct limit** `lim H^n(X, S p; A)` of the relative cohomology of a space `X` modulo
the members of a decreasing family of subsets `S p`: for `p ≤ q` the homomorphism
`H^n(X, S p) → H^n(X, S q)` of the system is induced by the identity of `X`.

See more: standard textbooks
Convention: the colimit of `R`-modules over a preorder, of use for directed ones. -/
noncomputable abbrev spaceLimit (hS : Antitone S) (n : ℕ) : Type (max u v x) :=
  Module.DirectLimit (fun p => relativeCohomology R X A (S p) n) fun _ _ h =>
    restrictSubset R A n (hS h)

open Classical in
/-- The **direct limit** `lim H^n(S p, T p; A)` of the relative cohomology of the members of a
decreasing family of pairs of subsets `(S p, T p)` of a space `X`; the homomorphisms
`H^n(S p, T p) → H^n(S q, T q)` of the system, for `p ≤ q`, are the restrictions.

See more: standard textbooks
Convention: the colimit of `R`-modules over a preorder, of use for directed ones. -/
noncomputable abbrev pairLimit (hS : Antitone S) (hT : Antitone T) (n : ℕ) : Type (max u v x) :=
  Module.DirectLimit (fun p => relativeCohomology R ↥(S p) A (Subtype.val ⁻¹' T p) n) fun _ _ h =>
    restrict R A n (hS h) (hT h)

variable {R A}

open Classical in
/-- The map `lim H^n(X, S p; A) → lim H^n(X, T p; A)` between the direct limits for two decreasing
families with `T p ⊆ S p`: the direct limit of the homomorphisms `H^n(X, S p) → H^n(X, T p)`
induced by the identity of `X`, and the first map in the limit of the exact sequences of the
triples `T p ⊆ S p ⊆ X`.

See more: standard textbooks -/
noncomputable def limitInclusion (hS : Antitone S) (hT : Antitone T) (hTS : ∀ p, T p ⊆ S p)
    (n : ℕ) : spaceLimit R A hS n →ₗ[R] spaceLimit R A hT n :=
  Module.DirectLimit.map (fun p => restrictSubset R A n (hTS p)) fun p q h =>
    restrictSubset_comp_comm R A n (hS h) (hT h) (hTS p) (hTS q)

open Classical in
/-- The map `lim H^n(X, T p; A) → lim H^n(S p, T p; A)` between the direct limits for two
decreasing families of subsets: the direct limit of the restrictions of the classes of `(X, T p)`
to the subspace `S p`, and the second map in the limit of the exact sequences of the triples
`T p ⊆ S p ⊆ X`.

See more: standard textbooks -/
noncomputable def limitRestriction (hS : Antitone S) (hT : Antitone T) (n : ℕ) :
    spaceLimit R A hT n →ₗ[R] pairLimit R A hS hT n :=
  Module.DirectLimit.map (fun p => restrictSpace R A (S p) (T p) n) fun _ _ h =>
    restrictSpace_comp_restrictSubset R A n (hS h) (hT h)

open Classical in
/-- The **connecting homomorphism** `lim H^n(S p, T p; A) → lim H^(n + 1)(X, S p; A)` for two
decreasing families of subsets: the direct limit of the connecting homomorphisms of the triples
`T p ⊆ S p ⊆ X`.

See more: standard textbooks -/
noncomputable def limitConnecting (hS : Antitone S) (hT : Antitone T) (n : ℕ) :
    pairLimit R A hS hT n →ₗ[R] spaceLimit R A hS (n + 1) :=
  Module.DirectLimit.map (fun p => connecting R A (S p) (T p) n) fun _ _ h =>
    connecting_comp_restrict R A n (hS h) (hT h)

end Published3.RelativeCohomology
