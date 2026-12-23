/-
Tests of the crossed product of the completed algebra of chord diagrams on `n` strands with the
group algebra of the symmetric group.
-/
import Mathlib.Data.Complex.Basic
import Canon.StrandChord.CrossedProduct
import Canon.Lemmas.Algebra.SkewMonoidAlgebraTensor
import Canon.Lemmas.StrandChord.PermuteChord

/-!
# Tests of the crossed product `P_n ⋊ R[S_n]`

The product of two pairs, the unit and the scalars; the pairs are linear in the first entry,
span the algebra and make it the module `P_n ⊗ R[S_n]`; the algebra `P_n` and the group `S_n`
sit inside, a permutation acting on `P_n` by conjugation; values on chords on three strands,
which fix the direction of the action; the algebra on three strands is not commutative and is
not the tensor product of the two algebras.
-/

namespace StrandChord

namespace crossedProductSanity

open CompletedChordAlgebra Diagram crossedProduct

open scoped TensorProduct

attribute [local instance] CompletedChordAlgebra.permAction

variable (R : Type*) [CommRing R] {n : ℕ}

/-- The product of two pairs: `(D₁, s₁) (D₂, s₂) = (D₁ · s₁(D₂), s₁ s₂)`. -/
theorem pair_mul_pair (D₁ D₂ : CompletedChordAlgebra R (Fin n)) (s₁ s₂ : Equiv.Perm (Fin n)) :
    pair R D₁ s₁ * pair R D₂ s₂ = pair R (D₁ * permute R s₁ D₂) (s₁ * s₂) :=
  SkewMonoidAlgebra.single_mul_single

/-- The unit of the crossed product is the pair `(1, 1)`. -/
theorem one_eq_pair : (1 : crossedProduct R n) = pair R 1 1 :=
  rfl

/-- The scalar `r` of the crossed product is the pair `(r, 1)`. -/
theorem algebraMap_eq_pair (r : R) :
    algebraMap R (crossedProduct R n) r = pair R (algebraMap R _ r) 1 :=
  rfl

/-- A pair is additive in its first entry. -/
theorem pair_add (D E : CompletedChordAlgebra R (Fin n)) (s : Equiv.Perm (Fin n)) :
    pair R (D + E) s = pair R D s + pair R E s :=
  SkewMonoidAlgebra.single_add s D E

/-- A pair is homogeneous in its first entry. -/
theorem pair_smul (r : R) (D : CompletedChordAlgebra R (Fin n)) (s : Equiv.Perm (Fin n)) :
    pair R (r • D) s = r • pair R D s :=
  (SkewMonoidAlgebra.smul_single r s D).symm

/-- The pairs span the crossed product. -/
theorem span_range_pair :
    Submodule.span R (Set.range fun p : CompletedChordAlgebra R (Fin n) × Equiv.Perm (Fin n) =>
      pair R p.1 p.2) = (⊤ : Submodule R (crossedProduct R n)) :=
  SkewMonoidAlgebra.span_range_single R

/-- As a module the crossed product is `P_n ⊗ R[S_n]`, the pair `(D, s)` being `D ⊗ s`. -/
theorem exists_linearEquiv_tensorProduct :
    ∃ e : crossedProduct R n ≃ₗ[R]
        CompletedChordAlgebra R (Fin n) ⊗[R] MonoidAlgebra R (Equiv.Perm (Fin n)),
      ∀ D s, e (pair R D s) = D ⊗ₜ[R] MonoidAlgebra.of R (Equiv.Perm (Fin n)) s :=
  ⟨SkewMonoidAlgebra.tensorEquiv R _ _, fun D s => SkewMonoidAlgebra.tensorEquiv_single R s D⟩

/-- Two pairs with the same permutation are equal only if their first entries are. -/
theorem pair_eq_pair_iff (D E : CompletedChordAlgebra R (Fin n)) (s : Equiv.Perm (Fin n)) :
    pair R D s = pair R E s ↔ D = E :=
  (SkewMonoidAlgebra.single_injective s).eq_iff

/-- Two pairs with distinct permutations are equal only if both are zero. -/
theorem eq_zero_of_pair_eq_pair {D E : CompletedChordAlgebra R (Fin n)}
    {s t : Equiv.Perm (Fin n)} (h : pair R D s = pair R E t) (hst : s ≠ t) : D = 0 :=
  SkewMonoidAlgebra.eq_zero_of_single_eq_single h hst

/-- The algebra `P_n` is a subalgebra of the crossed product, by `D ↦ (D, 1)`. -/
theorem exists_algHom_pair_one :
    ∃ f : CompletedChordAlgebra R (Fin n) →ₐ[R] crossedProduct R n,
      Function.Injective f ∧ ∀ D, f D = pair R D 1 :=
  ⟨{ toFun := fun D => pair R D 1
     map_one' := rfl
     map_mul' := fun D E => by rw [pair_mul_pair, permute_one, mul_one]
     map_zero' := SkewMonoidAlgebra.single_zero 1
     map_add' := fun D E => pair_add R D E 1
     commutes' := fun _ => rfl }, SkewMonoidAlgebra.single_injective 1, fun _ => rfl⟩

/-- The symmetric group is a subgroup of the units of the crossed product, by `s ↦ (1, s)`. -/
theorem exists_monoidHom_pair_one [Nontrivial R] :
    ∃ g : Equiv.Perm (Fin n) →* crossedProduct R n,
      Function.Injective g ∧ ∀ s, g s = pair R 1 s := by
  refine ⟨SkewMonoidAlgebra.of _ _, fun s t h => ?_, fun s => SkewMonoidAlgebra.of_apply _ _ s⟩
  by_contra hst
  have h1 : SkewMonoidAlgebra.single s (1 : CompletedChordAlgebra R (Fin n)) =
      SkewMonoidAlgebra.single t 1 := h
  exact one_ne_zero_of_nontrivial R (Fin n) (SkewMonoidAlgebra.eq_zero_of_single_eq_single h1 hst)

/-- A permutation acts on `P_n` by conjugation in the crossed product: `s D s⁻¹ = s(D)`. -/
theorem pair_one_mul_pair_mul_pair_inv (D : CompletedChordAlgebra R (Fin n))
    (s : Equiv.Perm (Fin n)) :
    pair R 1 s * pair R D 1 * pair R 1 s⁻¹ = pair R (permute R s D) 1 := by
  rw [pair_mul_pair, pair_mul_pair, map_one, one_mul, mul_one, mul_one, mul_inv_cancel]

/-- The commutation rule of a permutation with an element of `P_n`: `s D = s(D) s`. -/
theorem pair_one_mul_pair_one (D : CompletedChordAlgebra R (Fin n)) (s : Equiv.Perm (Fin n)) :
    pair R 1 s * pair R D 1 = pair R (permute R s D) 1 * pair R 1 s := by
  rw [pair_mul_pair, pair_mul_pair, map_one, one_mul, mul_one, mul_one, one_mul]

/-- Over the complex numbers, on three strands, the transposition of the first two strands
carries the chord between the first and the last strand to the chord between the last two
strands. -/
theorem pair_swap_mul_pair_chord :
    pair ℂ 1 (Equiv.swap (0 : Fin 3) 1) * pair ℂ (ofDiagram ℂ (chord (0 : Fin 3) 2)) 1 =
      pair ℂ (ofDiagram ℂ (chord (1 : Fin 3) 2)) (Equiv.swap (0 : Fin 3) 1) := by
  rw [pair_mul_pair, one_mul, mul_one, permute_ofDiagram_chord_of_ne ℂ _ (by decide)]
  rfl

/-- Over the complex numbers, on three strands, the cyclic permutation `0 ↦ 1 ↦ 2 ↦ 0` carries
the chord between the first two strands to the chord between the last two strands. -/
theorem pair_finRotate_mul_pair_chord :
    pair ℂ 1 (finRotate 3) * pair ℂ (ofDiagram ℂ (chord (0 : Fin 3) 1)) 1 =
      pair ℂ (ofDiagram ℂ (chord (1 : Fin 3) 2)) (finRotate 3) := by
  rw [pair_mul_pair, one_mul, mul_one, permute_ofDiagram_chord_of_ne ℂ _ (by decide)]
  rfl

/-- The crossed product on three strands over the complex numbers is not commutative: a
transposition does not commute with a chord that it moves. -/
theorem pair_swap_mul_pair_chord_ne :
    pair ℂ 1 (Equiv.swap (0 : Fin 3) 1) * pair ℂ (ofDiagram ℂ (chord (0 : Fin 3) 2)) 1 ≠
      pair ℂ (ofDiagram ℂ (chord (0 : Fin 3) 2)) 1 * pair ℂ 1 (Equiv.swap (0 : Fin 3) 1) := by
  rw [pair_swap_mul_pair_chord, pair_mul_pair, map_one, mul_one, one_mul]
  exact fun h => ofDiagram_chord_zero_two_ne_chord_one_two ℂ ((pair_eq_pair_iff ℂ _ _ _).1 h).symm

/-- The crossed product on three strands over the complex numbers is not the tensor product of
the algebras `P_3` and `ℂ[S_3]`: the rule `(D₁, s₁) (D₂, s₂) = (D₁ D₂, s₁ s₂)` fails. -/
theorem not_forall_pair_mul_pair_eq :
    ¬ ∀ (D₁ D₂ : CompletedChordAlgebra ℂ (Fin 3)) (s₁ s₂ : Equiv.Perm (Fin 3)),
      pair ℂ D₁ s₁ * pair ℂ D₂ s₂ = pair ℂ (D₁ * D₂) (s₁ * s₂) := by
  intro h
  have h1 := h 1 (ofDiagram ℂ (chord (0 : Fin 3) 2)) (Equiv.swap (0 : Fin 3) 1) 1
  rw [pair_swap_mul_pair_chord, one_mul, mul_one] at h1
  exact ofDiagram_chord_zero_two_ne_chord_one_two ℂ ((pair_eq_pair_iff ℂ _ _ _).1 h1).symm

/-- On one strand the symmetric group is trivial and every element is a pair `(D, 1)`. -/
theorem exists_eq_pair_one (x : crossedProduct R 1) : ∃ D, x = pair R D 1 := by
  refine ⟨SkewMonoidAlgebra.coeff x 1, SkewMonoidAlgebra.ext fun s => ?_⟩
  rw [Subsingleton.elim s 1]
  exact (Finsupp.single_eq_same).symm

end crossedProductSanity

end StrandChord
