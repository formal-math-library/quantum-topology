/-
Tests for chains of extensions by cyclic groups.
-/
import Canon.TensorCat.CyclicExtensionChain
import Canon.TensorCat.Nilpotent.Sanity
import Canon.Lemmas.TensorCat.ModuleCategoryInstances
import Canon.Lemmas.TensorCat.NilpotentSequence
import Canon.Lemmas.TensorCat.TrivialRep
import Canon.Lemmas.TensorCat.VecG.Tensor

/-!
# Tests for chains of extensions by cyclic groups

* Link: a tensor category has a chain of extensions by cyclic groups exactly when it is
  cyclically nilpotent in the sense of the inductive proposition
  `TensorCat.IsCyclicallyNilpotent`.
* The chain of the source: the vector spaces have the chain without steps, and a chain
  without steps says that the category is the vector spaces; a faithful grading by a cyclic
  group whose trivial component is a tensor category with a chain adds one step; a category
  with a chain is the vector spaces or has such a last step; for a fusion category the steps
  can be taken by groups of prime order, so that the chain increases strictly.
* Real examples: the representations of the group with two elements (one step, the parity
  grading); the graded vector spaces of a finite solvable group; those of the infinite cyclic
  group.
* Failures: the representations of the symmetric group on three letters; the graded vector
  spaces of the symmetric group on five letters, which are reached from the vector spaces in
  one step by a group that is not cyclic. For a finite group `G` the graded vector spaces
  have a chain exactly when `G` is solvable.
* Properties: invariance under tensor equivalence; a category with a chain is nilpotent.
-/

namespace TensorCat

namespace CyclicExtensionChainSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe x w v₁ v₂ u₁ u₂

/-! ### Link with the inductive proposition, and the steps of a chain -/

section Chain

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- A tensor category has a chain of extensions by cyclic groups exactly when it is
cyclically nilpotent: the inductive proposition builds the chain one step at a time. -/
theorem hasCyclicExtensionChain_iff_isCyclicallyNilpotent [IsTensor k C] :
    HasCyclicExtensionChain k C ↔ IsCyclicallyNilpotent k C := by
  constructor
  · rintro ⟨n, E, i₁, i₂, i₃, i₄, h0, hn, hstep⟩
    have key : ∀ i ≤ n, IsCyclicallyNilpotent k (E i) := by
      intro i
      induction i with
      | zero => exact fun _ => IsCyclicallyNilpotent.vec _ h0
      | succ i ih =>
        intro hi
        obtain ⟨G, _, _, γ, hγ, he⟩ := hstep i hi
        exact IsCyclicallyNilpotent.extension _ (E i) G γ hγ he (ih (by omega))
    exact IsCyclicallyNilpotent.of_isTensorEquivalent k (key n le_rfl) hn
  · exact fun h => h.exists_sequence

/-- The vector spaces have a chain: the one without steps. -/
theorem hasCyclicExtensionChain_fgModuleCat (k : Type w) [Field k] :
    HasCyclicExtensionChain k (FGModuleCat.{w} k) :=
  ⟨0, fun _ => FGModuleCat.{w} k, inferInstance, inferInstance, inferInstance, inferInstance,
    IsTensorEquivalent.refl k _, IsTensorEquivalent.refl k _, fun _ hi => absurd hi (by omega)⟩

/-- A chain without steps says that the category is the vector spaces: there is a category
tensor equivalent both to the vector spaces and to `C` exactly when `C` is tensor equivalent
to the vector spaces. -/
theorem exists_chain_zero_iff :
    (∃ (E : Type u₁) (_ : Category.{v₁} E) (_ : Preadditive E) (_ : Linear k E)
      (_ : MonoidalCategory E),
      IsTensorEquivalent k E (FGModuleCat.{w} k) ∧ IsTensorEquivalent k E C) ↔
      IsTensorEquivalent k C (FGModuleCat.{w} k) :=
  ⟨fun ⟨_, _, _, _, _, h0, hn⟩ => hn.symm.trans h0,
    fun h => ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, h,
      IsTensorEquivalent.refl k C⟩⟩

/-- One more step: a tensor category with a faithful grading by a cyclic group, finite or
not and in any universe, whose component of degree `1` is tensor equivalent to a tensor
category with a chain, in any universes, has a chain. -/
theorem hasCyclicExtensionChain_of_grading [IsTensor k C] {G : Type x} [Group G] [IsCyclic G]
    (γ : Grading G C) (hγ : γ.IsFaithful)
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [IsTensor k D] (hD : HasCyclicExtensionChain k D)
    (he : IsTensorEquivalent k D (γ.component 1).FullSubcategory) :
    HasCyclicExtensionChain k C :=
  hasCyclicExtensionChain_iff_isCyclicallyNilpotent.2
    (NilpotentSanity.isCyclicallyNilpotent_of_grading γ hγ
      (NilpotentSanity.isCyclicallyNilpotent_of_isTensorEquivalent
        (hasCyclicExtensionChain_iff_isCyclicallyNilpotent.1 hD) _ he))

/-- A tensor category with a chain is the vector spaces or has a last step: a faithful
grading by a cyclic group whose component of degree `1` is cyclically nilpotent, that is,
is reached from the vector spaces by the earlier steps of the chain. -/
theorem exists_grading_of_hasCyclicExtensionChain [IsTensor k C]
    (h : HasCyclicExtensionChain k C) :
    IsTensorEquivalent k C (FGModuleCat.{w} k) ∨
      ∃ (G : Type u₁) (_ : Group G) (_ : IsCyclic G) (γ : Grading G C), γ.IsFaithful ∧
        IsCyclicallyNilpotent k (γ.component 1).FullSubcategory := by
  cases hasCyclicExtensionChain_iff_isCyclicallyNilpotent.1 h with
  | vec _ h => exact Or.inl h
  | extension _ D G γ hγ hD hDn =>
    exact Or.inr ⟨G, inferInstance, inferInstance, γ, hγ,
      NilpotentSanity.isCyclicallyNilpotent_of_isTensorEquivalent hDn _ hD⟩

/-- Having a chain is invariant under tensor equivalence, also between tensor categories in
different universes. -/
theorem hasCyclicExtensionChain_of_isTensorEquivalent [IsTensor k C]
    (h : HasCyclicExtensionChain k C)
    (C' : Type u₂) [Category.{v₂} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
    [IsTensor k C'] (e : IsTensorEquivalent k C C') : HasCyclicExtensionChain k C' :=
  hasCyclicExtensionChain_iff_isCyclicallyNilpotent.2
    (NilpotentSanity.isCyclicallyNilpotent_of_isTensorEquivalent
      (hasCyclicExtensionChain_iff_isCyclicallyNilpotent.1 h) C' e)

/-- A category with a chain of extensions by cyclic groups is nilpotent: cyclic groups are
groups. -/
theorem isNilpotent_of_hasCyclicExtensionChain [IsTensor k C]
    (h : HasCyclicExtensionChain k C) : IsNilpotent k C :=
  NilpotentSanity.isNilpotent_of_isCyclicallyNilpotent
    (hasCyclicExtensionChain_iff_isCyclicallyNilpotent.1 h)

/-- In a fusion category the steps can be taken by groups of prime order, which have more
than one element, so that the chain increases strictly: a fusion category with a chain is
the vector spaces or has a faithful grading by a group with a prime number of elements
whose component of degree `1` is cyclically nilpotent. -/
theorem exists_prime_extension_of_hasCyclicExtensionChain [IsFusion k C]
    (h : HasCyclicExtensionChain k C) :
    IsTensorEquivalent k C (FGModuleCat.{w} k) ∨
      ∃ (G : Type) (_ : Group G) (_ : Finite G) (γ : Grading G C),
        (Nat.card G).Prime ∧ γ.IsFaithful ∧
          IsCyclicallyNilpotent k (γ.component 1).FullSubcategory := by
  rcases NilpotentSanity.exists_prime_extension_of_isCyclicallyNilpotent
    (hasCyclicExtensionChain_iff_isCyclicallyNilpotent.1 h) with h | h
  · exact Or.inl h
  · obtain ⟨D, i₁, i₂, i₃, i₄, G, i₅, i₆, γ, hp, hD, hγ, he⟩ := h
    exact Or.inr ⟨G, i₅, i₆, γ, hp, hγ,
      NilpotentSanity.isCyclicallyNilpotent_of_isTensorEquivalent hD _ he⟩

end Chain

/-! ### Representations -/

section Rep

/-- The representations of the group with two elements over a field in which `2 ≠ 0` have a
chain with one step: they are graded by parity, faithfully and by a cyclic group, and the
even representations are the vector spaces. -/
theorem hasCyclicExtensionChain_rep_two :
    ∀ {k : Type} [Field k], (2 : k) ≠ 0 → HasCyclicExtensionChain k (FDRep k ℤˣ) :=
  fun h2 => hasCyclicExtensionChain_iff_isCyclicallyNilpotent.2
    (NilpotentSanity.isCyclicallyNilpotent_rep_two h2)

/-- The representations of the symmetric group on three letters over a field in which
`2 ≠ 0` and `3 ≠ 0` have no chain. -/
theorem not_hasCyclicExtensionChain_rep_perm :
    ∀ {k : Type} [Field k], (2 : k) ≠ 0 → (3 : k) ≠ 0 →
      ¬ HasCyclicExtensionChain k (FDRep k (Equiv.Perm (Fin 3))) :=
  fun h2 h3 h => NilpotentSanity.not_isCyclicallyNilpotent_rep_perm h2 h3
    (hasCyclicExtensionChain_iff_isCyclicallyNilpotent.1 h)

end Rep

/-! ### Graded vector spaces -/

section GradedVectorSpaces

open groupCohomology

attribute [local instance] VecG.isTensor

/-- For a finite group `G` and a 3-cocycle `ω`, the graded vector spaces `Vec_G^ω` have a
chain of extensions by cyclic groups exactly when `G` is solvable. -/
theorem hasCyclicExtensionChain_vecG_iff {k : Type u₁} [Field k] {G : Type v₁} [Group G]
    [Finite G] (ω : mulCocycles₃ G kˣ) :
    HasCyclicExtensionChain k (VecG k ω) ↔ Group.IsSolvable G :=
  hasCyclicExtensionChain_iff_isCyclicallyNilpotent.trans
    (NilpotentSanity.isCyclicallyNilpotent_vecG_iff ω)

/-- The groups of a chain need not be finite: the vector spaces graded by the infinite
cyclic group, with any 3-cocycle, have a chain. -/
theorem hasCyclicExtensionChain_vecG_int {k : Type u₁} [Field k]
    (ω : mulCocycles₃ (Multiplicative ℤ) kˣ) : HasCyclicExtensionChain k (VecG k ω) :=
  hasCyclicExtensionChain_iff_isCyclicallyNilpotent.2
    (NilpotentSanity.isCyclicallyNilpotent_vecG_int ω)

/-- The graded vector spaces of the symmetric group on five letters have no chain of
extensions by cyclic groups, whatever the 3-cocycle, although they are nilpotent: they are
reached from the vector spaces in one step by the symmetric group itself. -/
theorem not_hasCyclicExtensionChain_vecG_perm_five :
    ∀ {k : Type} [Field k] (ω : mulCocycles₃ (Equiv.Perm (Fin 5)) kˣ),
      ¬ HasCyclicExtensionChain k (VecG k ω) :=
  fun ω h => NilpotentSanity.not_isCyclicallyNilpotent_vecG_perm_five ω
    (hasCyclicExtensionChain_iff_isCyclicallyNilpotent.1 h)

/-- The graded vector spaces of the symmetric group on five letters are nilpotent. -/
theorem isNilpotent_vecG_perm_five {k : Type} [Field k]
    (ω : mulCocycles₃ (Equiv.Perm (Fin 5)) kˣ) : IsNilpotent k (VecG k ω) :=
  NilpotentSanity.isNilpotent_vecG ω

end GradedVectorSpaces

end CyclicExtensionChainSanity

end TensorCat
