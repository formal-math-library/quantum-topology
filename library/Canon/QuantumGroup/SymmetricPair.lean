/-
Admissible pairs and the coideal subalgebras of quantum symmetric pairs.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.BigOperators.Fin
import Canon.QuantumGroup.RootVector
import Canon.QuantumGroup.RootLattice
import Canon.RootSystem.Basic
import Canon.RootSystem.ReducedWord

/-!
# Quantum symmetric pairs

An admissible pair of a Cartan datum consists of a set `X` of indices and an involution `τ` of the
Dynkin diagram, with Kolb's conditions.  With a twisting character `σ` of the pair and parameters
`c`, `s` it gives the subalgebra `B_{c,s}` of the quantum group, Letzter's quantum analogue of the
enveloping algebra of the fixed Lie algebra of an involution.

## Main definitions

* `QuantumGroup.CartanDatum.IsDiagramAutomorphism`: an automorphism of the Dynkin diagram.
* `QuantumGroup.CartanDatum.IsLongestWordIn`: a reduced word of the longest element of `W_X`.
* `QuantumGroup.CartanDatum.longestWordOf`: the word used for `w_X`.
* `QuantumGroup.CartanDatum.satakeTheta`: the map `Θ = -w_X ∘ τ` of the root lattice.
* `QuantumGroup.CartanDatum.IsAdmissiblePair`: admissible pairs.
* `QuantumGroup.CartanDatum.IsOppositionInvolution`: the opposition involution `τ₀`.
* `QuantumGroup.CartanDatum.IsTwistingCharacter`: the characters `s(X, τ)`.
* `QuantumGroup.CartanDatum.IsAdmissibleParameters`: the parameter sets `C` and `S`.
* `QuantumGroup.Uq.symmetricPairSubalgebra`: the subalgebra `B_{c,s}`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- An automorphism of the Dynkin diagram of a Cartan datum: a permutation `σ` of the index set
with `a (σ i) (σ j) = a i j`.

See more: kolb-quantum-symmetric-kac p.10
See more: balagovic-kolb-universal-k-matrix p.25
Convention: as in the sources only the Cartan matrix has to be preserved; that the symmetrizers are preserved as well, which the quantum group needs, is a separate hypothesis where it is used. -/
structure IsDiagramAutomorphism (σ : Equiv.Perm I) : Prop where
  /-- The Cartan matrix is preserved. -/
  cartan_apply : ∀ i j, C.cartan (σ i) (σ j) = C.cartan i j

/-- A longest reduced word with letters in a set `X` of indices: a reduced word, all of whose
letters lie in `X`, such that no such word has more letters.  It spells the longest element `w_X`
of the parabolic subgroup `W_X`, and there is one exactly when this group is finite.

See more: kolb-quantum-symmetric-kac p.11
See more: balagovic-kolb-universal-k-matrix p.25
Convention: an element of `W_X` is given by a word with letters in `X`; its length in `W_X` is its length in `W`, so reducedness is that of `C.IsReducedWord`. -/
def IsLongestWordIn (X : Set I) (w : List I) : Prop :=
  (∀ i ∈ w, i ∈ X) ∧ C.IsReducedWord w ∧
    ∀ w' : List I, (∀ i ∈ w', i ∈ X) → C.IsReducedWord w' → w'.length ≤ w.length

open scoped Classical in
/-- A word of the longest element `w_X` of `W_X`: a longest reduced word with letters in `X` when
there is one, that is when `X` is of finite type, and the empty word otherwise. -/
noncomputable def longestWordOf (X : Set I) : List I :=
  if h : ∃ w, C.IsLongestWordIn X w then h.choose else []

/-- `longestWordOf X` is a longest word in `X` when there is one. -/
theorem isLongestWordIn_longestWordOf {X : Set I} (h : ∃ w, C.IsLongestWordIn X w) :
    C.IsLongestWordIn X (C.longestWordOf X) := by
  rw [longestWordOf, dif_pos h]
  exact h.choose_spec

/-- The map `-w ∘ τ` of the root lattice for a word `w`, where `τ` permutes the simple roots. -/
noncomputable def thetaWord (τ : Equiv.Perm I) (w : List I) : (I →₀ ℤ) →+ (I →₀ ℤ) :=
  -(C.wordProd w).comp (Finsupp.mapDomain.addMonoidHom τ)

/-- The map `Θ = -w_X ∘ τ` of the root lattice, where `τ` permutes the simple roots and `w_X` is
the longest element of `W_X`; it is an involution for an admissible pair.

See more: balagovic-kolb-universal-k-matrix p.25
Convention: `Θ` is taken on the root lattice `I →₀ ℤ`, where it is determined by its values on the simple roots; the source's map on the whole of the dual Cartan subalgebra is its linear extension; it is meant for `X` of finite type, and for any other `X` it is `-τ`. -/
noncomputable def satakeTheta (X : Set I) (τ : Equiv.Perm I) : (I →₀ ℤ) →+ (I →₀ ℤ) :=
  C.thetaWord τ (C.longestWordOf X)

/-- `τ₀` is the opposition involution: the permutation of the index set with
`w₀ α_i = -α_(τ₀ i)` for a longest element `w₀` of the Weyl group.

See more: balagovic-kolb-universal-k-matrix p.41
Convention: it exists only for a finite Weyl group, and the longest element is then unique. -/
def IsOppositionInvolution (τ₀ : Equiv.Perm I) : Prop :=
  ∃ w₀, C.IsLongestWord w₀ ∧
    ∀ i, C.wordProd w₀ (Finsupp.single i 1) = -Finsupp.single (τ₀ i) 1

variable [Fintype I]

/-- The number `α_i (2 ρ^∨)` for the roots attached to a word `w`: the sum of the pairings
`⟨α_i, β^∨⟩` over these roots `β`.  For a word of `w_X` it is `α_i (2 ρ_X^∨)`. -/
noncomputable def corootSum (w : List I) (i : I) : ℤ :=
  ∑ r : Fin w.length, C.corootPairing (⇑(C.wordRoot w r)) (C.simpleRoot i)

/-- An **admissible pair** `(X, τ)` of a Cartan datum: a set `X` of indices whose Weyl group
`W_X` has a longest element `w_X`, and an automorphism `τ` of the Dynkin diagram with `τ² = id`
and `τ X = X`, such that

* `w_X α_j = -α_(τ j)` for every `j` in `X`;
* `α_i (ρ_X^∨)` is an integer for every `i` outside `X` with `τ i = i`, where `2 ρ_X^∨` is the
  sum of the positive coroots of `X`: the sum of the `⟨α_i, β^∨⟩` over the positive roots `β` of
  `X`, which a reduced word of `w_X` lists, is even.

See more: kolb-quantum-symmetric-kac p.12
See more: balagovic-kolb-universal-k-matrix p.25
Convention: `X` of finite type is read as the existence of a longest word with letters in `X`, which for a Cartan matrix says the same; the positive roots of `X` are the roots attached to the letters of such a word; any Cartan datum is allowed, a decomposable one too. -/
structure IsAdmissiblePair (X : Set I) (τ : Equiv.Perm I) : Prop where
  /-- `τ` is an automorphism of the Dynkin diagram. -/
  isDiagramAutomorphism : C.IsDiagramAutomorphism τ
  /-- `τ` is an involution. -/
  involutive : Function.Involutive τ
  /-- `τ` preserves `X`. -/
  apply_mem_iff : ∀ i, τ i ∈ X ↔ i ∈ X
  /-- `X` is of finite type. -/
  exists_isLongestWordIn : ∃ w, C.IsLongestWordIn X w
  /-- `-w_X` acts on `X` as `τ`. -/
  wordProd_single : ∀ w, C.IsLongestWordIn X w → ∀ j ∈ X,
    C.wordProd w (Finsupp.single j 1) = -Finsupp.single (τ j) 1
  /-- `α_i (ρ_X^∨)` is an integer at the indices outside `X` fixed by `τ`. -/
  even_corootSum : ∀ w, C.IsLongestWordIn X w → ∀ i ∉ X, τ i = i → Even (C.corootSum w i)

/-- The relations of a twisting character for a word `w` in place of `w_X`. -/
def IsWordTwistingCharacter {k : Type*} [Field k] (X : Set I) (τ : Equiv.Perm I) (w : List I)
    (σ : I → k) : Prop :=
  (∀ i, σ i ≠ 0) ∧
    (∀ i, i ∈ X ∨ τ i = i → σ i = 1) ∧
    ∀ i, i ∉ X → τ i ≠ i → σ i = (-1) ^ C.corootSum w i * σ (τ i)

/-- A **twisting character** `s(X, τ)` of an admissible pair `(X, τ)`, with values in a field: it
has no zero value, is `1` at the indices in `X` and at those fixed by `τ`, and satisfies
`σ i = (-1) ^ α_i (2 ρ_X^∨) σ (τ i)` at the others, where `2 ρ_X^∨` is the sum of the positive
coroots of `X`, listed by a longest word in `X`.

See more: kolb-quantum-symmetric-kac p.12
See more: balagovic-kolb-universal-k-matrix p.25
Convention: Kolb fixes one such function by a total order on the indices, with values `1` and `(± i) ^ α_j (2 ρ_X^∨)`; Balagović and Kolb define any non-zero values with these relations, which is the form taken here; the pair is required to be admissible, as where they are defined. -/
def IsTwistingCharacter {k : Type*} [Field k] (X : Set I) (τ : Equiv.Perm I) (σ : I → k) : Prop :=
  C.IsAdmissiblePair X τ ∧ C.IsWordTwistingCharacter X τ (C.longestWordOf X) σ

/-- The conditions on parameters `c`, `s` with a map `Θ` of the root lattice in place of the map
of the pair. -/
def IsAdmissibleParametersFor {k : Type*} [Field k] (X : Set I) (τ : Equiv.Perm I)
    (Θ : (I →₀ ℤ) →+ (I →₀ ℤ)) (c s : {i // i ∉ X} → k) : Prop :=
  (∀ i, c i ≠ 0) ∧
    (∀ i j : {i // i ∉ X}, τ i = j → (j : I) ≠ i →
      (RootDatum.rootLattice C).pairing i (Θ (Finsupp.single (i : I) 1)) = 0 →
        c i = c j) ∧
    ∀ j : {i // i ∉ X}, s j ≠ 0 → (τ j = j ∧ ∀ l ∈ X, C.cartan j l = 0) ∧
      ∀ i : {i // i ∉ X}, τ i = i → (∀ l ∈ X, C.cartan i l = 0) → i ≠ j →
        Even (C.cartan i j)

/-- The conditions on parameters `c`, `s` with the word `w` in place of `w_X`. -/
def IsWordAdmissibleParameters {k : Type*} [Field k] (X : Set I) (τ : Equiv.Perm I) (w : List I)
    (c s : {i // i ∉ X} → k) : Prop :=
  C.IsAdmissibleParametersFor X τ (C.thetaWord τ w) c s

/-- The parameters `c` and `s`, families indexed by the indices outside `X`, of a quantum
symmetric pair are admissible, `c ∈ C` and `s ∈ S`: every `c_i` is nonzero;
`c_i = c_(τ i)` whenever `τ i ≠ i` and `(α_i, Θ α_i) = 0` for `Θ = -w_X ∘ τ`; and `s_j ≠ 0` only
if `j` lies in `I_ns = {i ∉ X : τ i = i and a i l = 0 for all l in X}` and `a i j` is even for
every `i` in `I_ns` other than `j`.

See more: balagovic-kolb-universal-k-matrix p.26
Convention: as `a i j ≤ 0` for `i ≠ j`, `a i j ∈ -2 ℕ` says that it is even; in `S` the index of `s` is the column of `a`, as Balagović and Kolb print it (Kolb's earlier paper prints the transpose); the coefficients lie in any field. -/
def IsAdmissibleParameters {k : Type*} [Field k] (X : Set I) (τ : Equiv.Perm I)
    (c s : {i // i ∉ X} → k) : Prop :=
  C.IsAdmissibleParametersFor X τ (C.satakeTheta X τ) c s

end CartanDatum

namespace Uq

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)

/-- The element `T_w (E_j)` of the quantum group, the image of `E_j` under the composite of
Lusztig's braid operators `T''_{i,1}` along the word `w`: the root vector at the last position
of the word `w` followed by `j`. -/
noncomputable def braidImageE (w : List I) (j : I) : Uq k q (RootDatum.rootLattice C) :=
  posRootVector k q C (w ++ [j]) ⟨w.length, by simp⟩

/-- The subalgebra generated by `E_j`, `F_j`, `K_j^{±1}` for `j` in `X`, the `K_β` with
`-w τ β = β` and the `F_i + c_i T_w (E_(τ i)) K_i⁻¹ + s_i K_i⁻¹` for `i` outside `X`, for a word
`w`, where `T_w` is the composite of Lusztig's `T''_{i,1}` along `w`. -/
noncomputable def wordSubalgebra (X : Set I) (τ : Equiv.Perm I) (w : List I)
    (c s : {i // i ∉ X} → k) : Subalgebra k (Uq k q (RootDatum.rootLattice C)) :=
  Algebra.adjoin k
    ({x | ∃ j ∈ X, x = E k q (RootDatum.rootLattice C) j ∨
        x = F k q (RootDatum.rootLattice C) j ∨
        x = K k q (RootDatum.rootLattice C) (Finsupp.single j 1) ∨
        x = K k q (RootDatum.rootLattice C) (Finsupp.single j (-1))} ∪
      {x | ∃ β : I →₀ ℤ, C.thetaWord τ w β = β ∧ x = K k q (RootDatum.rootLattice C) β} ∪
      {x | ∃ i : {i // i ∉ X}, x = F k q (RootDatum.rootLattice C) i +
        c i • (braidImageE k q C w (τ i) *
          K k q (RootDatum.rootLattice C) (Finsupp.single (i : I) (-1))) +
        s i • K k q (RootDatum.rootLattice C) (Finsupp.single (i : I) (-1))})

/-- The subalgebra **`B_{c,s}` of a quantum symmetric pair** in `U_q(𝔤)`, with torus part indexed
by the root lattice, for an admissible pair `(X, τ)`, a twisting character `σ` of the pair and
parameters `c`, `s` indexed by the indices outside `X`: it is generated by

* `E_j`, `F_j`, `K_j` and `K_j⁻¹` for `j` in `X`;
* the `K_β` with `Θ β = β`, for `Θ = satakeTheta X τ`;
* `B_i = F_i + c_i X_i K_i⁻¹ + s_i K_i⁻¹` for `i` outside `X`, with
  `X_i = -σ (τ i) T_(w_X) (E_(τ i))`,

where `T_(w_X)` is the composite of Lusztig's `T''_{i,1}` along a reduced word of `w_X`.

See more: balagovic-kolb-universal-k-matrix p.26
See more: kolb-quantum-symmetric-kac p.21
Convention: the parameters may be any functions, as in Kolb's definition, and the conditions `c ∈ C`, `s ∈ S` are separate hypotheses where they are used; a zero value of `c_i` is allowed too; the torus is the root lattice, as in `U_q(𝔤')`. -/
noncomputable def symmetricPairSubalgebra [Fintype I] (X : Set I) (τ : Equiv.Perm I)
    (σ : {σ : I → k // C.IsTwistingCharacter X τ σ}) (c s : {i // i ∉ X} → k) :
    Subalgebra k (Uq k q (RootDatum.rootLattice C)) :=
  Algebra.adjoin k
    ({x | ∃ j ∈ X, x = E k q (RootDatum.rootLattice C) j ∨
        x = F k q (RootDatum.rootLattice C) j ∨
        x = K k q (RootDatum.rootLattice C) (Finsupp.single j 1) ∨
        x = K k q (RootDatum.rootLattice C) (Finsupp.single j (-1))} ∪
      {x | ∃ β : I →₀ ℤ, C.satakeTheta X τ β = β ∧ x = K k q (RootDatum.rootLattice C) β} ∪
      {x | ∃ i : {i // i ∉ X}, x = F k q (RootDatum.rootLattice C) i +
        (-σ.1 (τ i) * c i) • (braidImageE k q C (C.longestWordOf X) (τ i) *
          K k q (RootDatum.rootLattice C) (Finsupp.single (i : I) (-1))) +
        s i • K k q (RootDatum.rootLattice C) (Finsupp.single (i : I) (-1))})

end Uq

end QuantumGroup
