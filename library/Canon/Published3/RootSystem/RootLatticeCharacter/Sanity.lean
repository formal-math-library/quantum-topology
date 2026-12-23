/-
Tests for characters in the group ring of the root lattice.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType
import Canon.Lemmas.RootSystem.HighestRootCharacter
import Canon.Lemmas.RootSystem.MarkTwoThree
import Canon.Lemmas.RootSystem.TensorMultiplicityOne
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.Verlinde.RankOneCharacter
import Canon.Published3.RootSystem.RootLatticeCharacter

/-!
# Tests for characters in the group ring of the root lattice

* Embedded into the group ring of the weight lattice, the character is Weyl's character.
* The highest weight has multiplicity one.
* For `𝔰𝔩₂` and the highest weight `m α` the weights are `(m - j) α` with `0 ≤ j ≤ 2 m`.
* For a simple Lie algebra with roots of one length the highest root gives the adjoint
  representation: the weights are the roots, and `0` with the rank as its multiplicity.
-/

namespace Published3.RootLatticeCharacterSanity

open QuantumGroup CartanDatum AddMonoidAlgebra

variable {I : Type*} [Fintype I] {C : CartanDatum I}

private theorem mapDomain_sum_single {ι : Type*} (s : Finset ι) (f : ι → I → ℤ) :
    mapDomain C.toWeight (∑ j ∈ s, single (f j) (1 : ℤ)) = ∑ j ∈ s, single (C.toWeight (f j)) 1 :=
  (map_sum (mapDomainRingHom ℤ (AddMonoidHom.mk' C.toWeight C.toWeight_add)) _ s).trans
    (Finset.sum_congr rfl fun _ _ => mapDomain_single)

/-- In the group ring of the weight lattice it is Weyl's character. -/
theorem mapDomain_rootLatticeCharacter (hC : C.IsFiniteType) {β : I → ℤ}
    (hβ : C.IsDominant (C.toWeight β)) :
    mapDomain C.toWeight (rootLatticeCharacter hC β) = C.weylCharacter (C.toWeight β) := by
  refine AddMonoidAlgebra.ext ?_
  rw [coeff_mapDomain, rootLatticeCharacter, coeff_comapDomain]
  refine Finsupp.mapDomain_comapDomain _ hC.toWeight_injective _ fun z hz => ?_
  obtain ⟨ν, -, rfl⟩ :=
    hC.exists_of_coeff_weylCharacter_ne_zero hβ (Finsupp.mem_support_iff.1 hz)
  exact ⟨β - ν, by rw [sub_eq_add_neg, toWeight_add, toWeight_neg, ← sub_eq_add_neg]⟩

/-- The highest weight has multiplicity one. -/
theorem coeff_rootLatticeCharacter_self (hC : C.IsFiniteType) {β : I → ℤ}
    (hβ : C.IsDominant (C.toWeight β)) : (rootLatticeCharacter hC β).coeff β = 1 := by
  rw [rootLatticeCharacter, coeff_comapDomain, Finsupp.comapDomain_apply,
    hC.coeff_weylCharacter_self hβ]

/-- The characters of `𝔰𝔩₂`. -/
theorem rootLatticeCharacter_typeA_one (m : ℕ) :
    rootLatticeCharacter (isFiniteType_typeA 1) (fun _ => m) =
      ∑ j ∈ Finset.range (2 * m + 1), single (fun _ => (m : ℤ) - j) 1 := by
  have hC := isFiniteType_typeA 1
  have h (n : ℤ) (i : Fin 1) : (typeA 1).toWeight (fun _ => n) i = 2 * n := by
    rw [toWeight_apply, Fin.sum_univ_one, Subsingleton.elim i 0, (typeA 1).cartan_diag, mul_comm]
  refine mapDomain_injective hC.toWeight_injective ?_
  rw [mapDomain_rootLatticeCharacter hC fun i => by rw [h]; positivity,
    Verlinde.weylCharacter_eq_sum_of_unique _ _ (2 * m) (by rw [h]; push_cast; rfl),
    mapDomain_sum_single]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ext i
  rw [h, Pi.sub_apply, h, Pi.smul_apply, simpleRoot, Subsingleton.elim i default,
    (typeA 1).cartan_diag, nsmul_eq_mul]
  ring

/-- The adjoint representation. -/
theorem rootLatticeCharacter_highestRoot (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    (hd : C.IsSymmetric) :
    rootLatticeCharacter hC C.highestRoot =
      (∑ᶠ β ∈ C.roots, single β (1 : ℤ)) + single 0 (Fintype.card I : ℤ) := by
  classical
  refine mapDomain_injective hC.toWeight_injective ?_
  rw [mapDomain_rootLatticeCharacter hC (hC.toWeight_highestRoot_nonneg C hI),
    C.weylCharacter_toWeight_highestRoot_of_isSymmetric hC hI hd, mapDomain_add, mapDomain_single,
    toWeight_zero, finsum_mem_eq_finite_toFinset_sum _ hC.finite_roots,
    finsum_mem_eq_finite_toFinset_sum _ hC.finite_roots, mapDomain_sum_single]

end Published3.RootLatticeCharacterSanity
