/-
Tests for the character of the adjoint representation.
-/
import Canon.Published3.RootSystem.AdjointCharacter
import Canon.Lemmas.Links3.RootSystem.AdjointCharacter
import Canon.Lemmas.RootSystem.SmallRank

/-!
# Tests for `Canon.Published3.RootSystem.AdjointCharacter`

* It is the official formal character of the adjoint module: for a semisimple Lie algebra with the
  Cartan matrix of the datum, the weights of the datum being read as linear forms on the Cartan
  subalgebra.
* For an indecomposable datum of finite type it is the official Weyl character of the highest root.
* The coefficients: the rank at `0`, one at each root, zero elsewhere; their sum, the dimension of
  the Lie algebra, is the rank plus the number of roots.
* It is invariant under the Weyl group.
* Type `A₁`: the character is `e^2 + 1 + e^(-2)`, and with `1` it makes up the square of the
  character of the standard representation.  Type `G₂`: the dimension is `14`.
* For the affine datum `A₁⁽¹⁾`, outside the domain, only the multiple of `e^0` remains.
-/

namespace Published3.AdjointCharacterSanity

open QuantumGroup CartanDatum

section General

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- For a datum of finite type the sum over the roots is finite. -/
theorem adjointCharacter_eq_sum (hC : C.IsFiniteType) :
    adjointCharacter C = AddMonoidAlgebra.single 0 (Fintype.card I : ℤ) +
      ∑ β ∈ hC.finite_roots.toFinset, AddMonoidAlgebra.single (C.toWeight β) (1 : ℤ) := by
  rw [adjointCharacter, finsum_mem_eq_finite_toFinset_sum _ hC.finite_roots]

/-- The coefficient of `e^x` counts the roots of weight `x`, and the rank for `x = 0`. -/
theorem coeff_adjointCharacter (hC : C.IsFiniteType) (x : I → ℤ) :
    (adjointCharacter C).coeff x = (if 0 = x then (Fintype.card I : ℤ) else 0) +
      ∑ β ∈ hC.finite_roots.toFinset, if C.toWeight β = x then 1 else 0 := by
  rw [adjointCharacter_eq_sum hC, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sum,
    Finsupp.add_apply, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The weight `0` has the multiplicity of the rank. -/
theorem coeff_adjointCharacter_zero (hC : C.IsFiniteType) :
    (adjointCharacter C).coeff 0 = Fintype.card I := by
  rw [coeff_adjointCharacter hC, if_pos rfl, Finset.sum_eq_zero, add_zero]
  intro β hβ
  refine if_neg fun h => C.ne_zero_of_mem_roots (hC.finite_roots.mem_toFinset.1 hβ) ?_
  exact hC.toWeight_injective (h.trans C.toWeight_zero.symm)

/-- Every root has the multiplicity one. -/
theorem coeff_adjointCharacter_toWeight (hC : C.IsFiniteType) {β : I → ℤ} (hβ : β ∈ C.roots) :
    (adjointCharacter C).coeff (C.toWeight β) = 1 := by
  have h0 : 0 ≠ C.toWeight β := fun h =>
    C.ne_zero_of_mem_roots hβ (hC.toWeight_injective (h.symm.trans C.toWeight_zero.symm))
  rw [coeff_adjointCharacter hC, if_neg h0, zero_add,
    Finset.sum_eq_single β (fun γ _ hγ => if_neg fun h => hγ (hC.toWeight_injective h))
      fun h => absurd (hC.finite_roots.mem_toFinset.2 hβ) h, if_pos rfl]

/-- There are no further weights. -/
theorem coeff_adjointCharacter_eq_zero (hC : C.IsFiniteType) {x : I → ℤ} (hx : x ≠ 0)
    (h : ∀ β ∈ C.roots, C.toWeight β ≠ x) : (adjointCharacter C).coeff x = 0 := by
  rw [coeff_adjointCharacter hC, if_neg hx.symm, zero_add]
  exact Finset.sum_eq_zero fun β hβ => if_neg (h β (hC.finite_roots.mem_toFinset.1 hβ))

/-- The dimension of the adjoint representation, the sum of the coefficients of its character, is
the rank plus the number of roots. -/
theorem sum_coeff_adjointCharacter (hC : C.IsFiniteType) :
    ((adjointCharacter C).coeff.sum fun _ n => n) = Fintype.card I + C.roots.ncard := by
  rw [adjointCharacter_eq_sum hC, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sum,
    Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl,
    ← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  rw [Finset.sum_const, Set.ncard_eq_toFinset_card _ hC.finite_roots, nsmul_one]

/-- The weights of the roots are permuted by the Weyl group. -/
theorem exists_toWeight_eq [DecidableEq I] (w : C.weylGroup) {β : I → ℤ} (hβ : β ∈ C.roots) :
    ∃ γ ∈ C.roots, C.toWeight γ = (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (C.toWeight β) := by
  refine C.weylGroup_apply_mem (S := C.toWeight '' C.roots) ?_ w.2 ⟨β, hβ, rfl⟩
  rintro i _ ⟨γ, hγ, rfl⟩
  exact ⟨C.rootReflection i γ, C.rootReflection_mem_roots i hγ, C.toWeight_rootReflection i γ⟩

/-- The character is invariant under the Weyl group. -/
theorem coeff_adjointCharacter_weylGroup [DecidableEq I] (hC : C.IsFiniteType) (w : C.weylGroup)
    (x : I → ℤ) : (adjointCharacter C).coeff ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x) =
      (adjointCharacter C).coeff x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero]
  by_cases h : ∃ β ∈ C.roots, C.toWeight β = x
  · obtain ⟨β, hβ, rfl⟩ := h
    obtain ⟨γ, hγ, h⟩ := exists_toWeight_eq w hβ
    rw [← h, coeff_adjointCharacter_toWeight hC hγ, coeff_adjointCharacter_toWeight hC hβ]
  · push Not at h
    rw [coeff_adjointCharacter_eq_zero hC hx h, coeff_adjointCharacter_eq_zero hC (by simpa)]
    intro β hβ hβx
    obtain ⟨γ, hγ, h1⟩ := exists_toWeight_eq w⁻¹ hβ
    refine h γ hγ (h1.trans ?_)
    rw [hβx]
    exact (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)).symm_apply_apply x

/-- The adjoint representation of a simple Lie algebra is the irreducible representation whose
highest weight is the highest root. -/
theorem weylCharacter_toWeight_highestRoot [DecidableEq I] (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) :
    C.weylCharacter (C.toWeight C.highestRoot) = adjointCharacter C :=
  Links.AdjointCharacter.weylCharacter_toWeight_highestRoot hC hI

end General

section LieAlgebra

open LieAlgebra LieAlgebra.IsKilling LieModule Module UniversalEnvelopingAlgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base} {I : Type*} [Fintype I] {C : CartanDatum I}

/-- Let `L` be a semisimple Lie algebra with simple roots `α_i`, and let `C` have the same Cartan
matrix.  If `ω` sends the weight with coordinates `x i` to the linear form on the Cartan subalgebra
with the values `x i` at the simple coroots, then it sends the adjoint character to the formal
character of `L` under the bracket. -/
theorem formalCharacter_eq_mapDomain_adjointCharacter
    [Module (UniversalEnvelopingAlgebra K L) L] [IsScalarTower K (UniversalEnvelopingAlgebra K L) L]
    (hL : ∀ x v : L, ι K x • v = ⁅x, v⁆) {e : I ≃ ↥b.support} {ω : (I → ℤ) →+ Dual K H}
    (hω : ∀ x i, ω x ((rootSystem H).coroot (e i : H.root)) = x i)
    (hC : ∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : K)) :
    formalCharacter H L = AddMonoidAlgebra.mapDomain ω (adjointCharacter C) :=
  Links.AdjointCharacter.formalCharacter_adjoint hL hω hC

end LieAlgebra

section Examples

/-- Type `A₁`: the weights of `𝔰𝔩₂` are `2`, `0` and `-2`. -/
theorem adjointCharacter_typeA1 : adjointCharacter (typeA 1) =
    AddMonoidAlgebra.single ![2] 1 + AddMonoidAlgebra.single ![0] 1 +
      AddMonoidAlgebra.single ![-2] 1 := by
  have h : (typeA 1).roots = ↑({![1], ![-1]} : Finset (Fin 1 → ℤ)) := by
    ext β
    rw [mem_roots_typeA1]
    simp
  have h1 : (typeA 1).toWeight ![1] = ![2] := by decide
  have h2 : (typeA 1).toWeight ![-1] = ![-2] := by decide
  have h3 : (0 : Fin 1 → ℤ) = ![0] := by decide
  rw [adjointCharacter, h, finsum_mem_coe_finset, Finset.sum_pair (by decide), h1, h2, h3,
    Fintype.card_fin, ← add_assoc]
  exact congrArg (· + _) (add_comm _ _)

/-- The endomorphisms of the standard representation of `𝔰𝔩₂` are `𝔰𝔩₂` and the multiples of the
identity. -/
theorem sq_eq_adjointCharacter_add_one :
    (AddMonoidAlgebra.single ![1] 1 + AddMonoidAlgebra.single ![-1] 1) ^ 2 =
      adjointCharacter (typeA 1) + 1 := by
  have h1 : (![1] : Fin 1 → ℤ) + ![1] = ![2] := by decide
  have h2 : (![1] : Fin 1 → ℤ) + ![-1] = ![0] := by decide
  have h3 : (![-1] : Fin 1 → ℤ) + ![1] = ![0] := by decide
  have h4 : (![-1] : Fin 1 → ℤ) + ![-1] = ![-2] := by decide
  have h5 : (1 : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) = AddMonoidAlgebra.single ![0] 1 := by
    rw [AddMonoidAlgebra.one_def]
    exact congrArg (AddMonoidAlgebra.single · 1) (by decide)
  rw [adjointCharacter_typeA1, h5, sq, mul_add, add_mul, add_mul]
  simp only [AddMonoidAlgebra.single_mul_single, h1, h2, h3, h4, mul_one]
  abel

/-- The Lie algebra of type `G₂` has the dimension `14`. -/
theorem sum_coeff_adjointCharacter_typeG2 :
    ((adjointCharacter typeG2).coeff.sum fun _ n => n) = 14 := by
  have h : typeG2.roots = ↑(([![3, 2], ![3, 1], ![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0],
      ![0, -1], ![-1, -1], ![-2, -1], ![-3, -1], ![-3, -2]] : List (Fin 2 → ℤ)).toFinset) := by
    ext β
    rw [mem_roots_typeG2, Finset.mem_coe, List.mem_toFinset]
  rw [sum_coeff_adjointCharacter typeG2_isFiniteType_and_isIndecomposable.1, h,
    Set.ncard_coe_finset, Fintype.card_fin]
  decide

/-- Outside the domain: the roots of the affine datum `A₁⁽¹⁾` are infinitely many, and only the
multiple of `e^0` remains. -/
theorem adjointCharacter_affineA1 : adjointCharacter affineA1 = AddMonoidAlgebra.single 0 2 := by
  have hinf : affineA1.roots.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ![(n : ℤ) + 1, n])
      (fun m n h => ?_) fun n => (mem_roots_affineA1 n).1
    exact Nat.cast_injective (R := ℤ) (congrFun h 1)
  rw [adjointCharacter, finsum_mem_eq_zero_of_infinite, add_zero, Fintype.card_fin, Nat.cast_ofNat]
  convert hinf
  ext β
  simp

end Examples

end Published3.AdjointCharacterSanity
