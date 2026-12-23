import Canon.Lemmas.RelativeCohomology.Triple

/-!
# Homomorphisms between relative cohomology groups

A continuous map of pairs of spaces induces a homomorphism of relative singular cohomology, in
the opposite direction.  For the inclusion of one pair of subsets of a space into another it is
the restriction of classes.  Subsets `T ⊆ S` of a space `X` form a triple, with a long exact
sequence

`H^n(X, S) → H^n(X, T) → H^n(S, T) → H^(n + 1)(X, S)`

of two restrictions and a connecting homomorphism.

The pair of the subspace `S` and of its part lying in a subset `T` of `X` is written `(S, T)`;
its relative cohomology is `relativeCohomology R ↥S A (Subtype.val ⁻¹' T) n`.

## Main definitions

* `Published3.RelativeCohomology.pullback`: the homomorphism `f^* : H^n(Y, T) → H^n(X, S)`.
* `Published3.RelativeCohomology.restrictSubset`: the homomorphism `H^n(X, S) → H^n(X, S')` for a
  smaller subset `S'`.
* `Published3.RelativeCohomology.restrictSpace`: the restriction `H^n(X, T) → H^n(S, T)` to a
  subspace.
* `Published3.RelativeCohomology.restrict`: the restriction `H^n(S, T) → H^n(S', T')` to a
  smaller pair of subsets.
* `Published3.RelativeCohomology.connecting`: the connecting homomorphism
  `H^n(S, T) → H^(n + 1)(X, S)` of a triple.
-/

universe u v w

open AlgebraicTopology

namespace Published3.RelativeCohomology

variable (R : Type w) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The **induced homomorphism** `f^* : H^n(Y, T; A) → H^n(X, S; A)` of a continuous map of pairs
`f : (X, S) → (Y, T)`, that is, of a continuous map `f : X → Y` that maps `S` into `T`: it sends
the class of a relative cocycle `φ` to the class of the relative cocycle `σ ↦ φ (f ∘ σ)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.32.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Lemma 73.13(1) -/
noncomputable def pullback {S : Set X} {T : Set Y} (n : ℕ) (f : C(X, Y)) (hf : Set.MapsTo f S T) :
    relativeCohomology R Y A T n →ₗ[R] relativeCohomology R X A S n :=
  relativeCohomology.map R A n f hf

/-- The homomorphism `H^n(X, S; A) → H^n(X, S'; A)` for a subset `S'` of a subset `S` of a space
`X`: it is induced by the inclusion of the pair `(X, S')` into the pair `(X, S)`, that is, by the
identity of `X`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.32.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Lemma 73.13(1) -/
noncomputable def restrictSubset {S S' : Set X} (n : ℕ) (h : S' ⊆ S) :
    relativeCohomology R X A S n →ₗ[R] relativeCohomology R X A S' n :=
  pullback R A n (ContinuousMap.id X) fun _ hx => h hx

/-- The restriction `H^n(X, T; A) → H^n(S, T; A)` of relative cohomology to a subspace `S` of a
space `X`: it is induced by the inclusion of the pair `(S, T)` into the pair `(X, T)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.32.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Lemma 73.13(1)
Convention: `(S, T)` is the subspace `S` together with its subset `S ∩ T`; that `T` lies in `S` is not required. -/
noncomputable def restrictSpace (S T : Set X) (n : ℕ) :
    relativeCohomology R X A T n →ₗ[R] relativeCohomology R ↥S A (Subtype.val ⁻¹' T) n :=
  pullback R A n ((ContinuousMap.id X).restrict S) fun _ hx => hx

/-- The **restriction** `H^n(S, T; A) → H^n(S', T'; A)` of relative cohomology to a smaller pair
of subsets of a space `X`: for `S' ⊆ S` and `T' ⊆ T` it is the homomorphism induced by the
inclusion of the pair `(S', T')` into the pair `(S, T)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.32.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Lemma 73.13(1)
Convention: `(S, T)` is the subspace `S` together with its subset `S ∩ T`; that `T` lies in `S` is not required. -/
noncomputable def restrict {S S' T T' : Set X} (n : ℕ) (hS : S' ⊆ S) (hT : T' ⊆ T) :
    relativeCohomology R ↥S A (Subtype.val ⁻¹' T) n →ₗ[R]
      relativeCohomology R ↥S' A (Subtype.val ⁻¹' T') n :=
  pullback R A n ⟨Set.inclusion hS, continuous_inclusion hS⟩ fun _ hx => hT hx

/-- The **connecting homomorphism** `H^n(S, T; A) → H^(n + 1)(X, S; A)` in the long exact
cohomology sequence of a triple `T ⊆ S ⊆ X` of spaces: a relative cocycle of `(S, T)` is extended
to a cochain of `X`, by zero on the singular simplices that do not lie in `S`, and its class goes
to the class of the coboundary of this cochain.

See more: lurie-elliptic-survey p.1
Convention: the class of the coboundary is taken without a sign; `(S, T)` is the subspace `S` together with its subset `S ∩ T`. -/
noncomputable def connecting (S T : Set X) (n : ℕ) :
    relativeCohomology R ↥S A (Subtype.val ⁻¹' T) n →ₗ[R] relativeCohomology R X A S (n + 1) :=
  relativeCohomology.connecting R A S (Subtype.val ⁻¹' T) n

end Published3.RelativeCohomology
