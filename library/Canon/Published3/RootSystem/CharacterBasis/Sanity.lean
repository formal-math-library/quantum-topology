/-
Tests for the basis of the irreducible characters.
-/
import Canon.Lemmas.Links3.RootSystem.RepresentationRingSL
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Published3.RootSystem.CharacterBasis
import Canon.QuantumGroup.WeylCharacter.Sanity

/-!
# Tests for the irreducible characters

* The element of index `x` is the Weyl character of `x`; that of index `0` is `1`.
* The coefficients are the dimensions of the weight spaces of the simple module of highest weight
  `x`.
* For `SL_N` the isomorphism from the representation ring maps the set of the classes of the
  irreducible representations onto the basis.
* For `SL_3` the element of index `(1, 0)` is the character of the defining representation.
-/

namespace Published3.CharacterBasisSanity

open QuantumGroup

variable {I : Type*} [Fintype I] {C : CartanDatum I} (hC : C.IsFiniteType)

/-- The element of index `x` is the Weyl character of `x`. -/
theorem characterBasis_apply (x : {x : I → ℤ // C.IsDominant x}) :
    (characterBasis hC x).1 = C.weylCharacter x := by
  rw [characterBasis, Module.Basis.mk_apply]

/-- The element of index `0` is the unit, the character of the trivial representation. -/
theorem characterBasis_zero : characterBasis hC ⟨0, fun _ => le_rfl⟩ = 1 :=
  Subtype.ext ((characterBasis_apply hC _).trans
    (WeylCharacterSanity.weylCharacter_zero C hC.weylAlternant_rho_ne_zero))

/-- The coefficient of `e^z` in the element of index `x` is the dimension of the weight space of
weight `z` of the simple module of highest weight `x` of the quantum group, for a parameter that is
not a root of unity. -/
theorem coeff_characterBasis [DecidableEq I] {k : Type*} [Field k] {q : kˣ}
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (x : {x : I → ℤ // C.IsDominant x}) (z : I → ℤ) :
    (characterBasis hC x).1.coeff z = Module.finrank k (weightSpace q (RootDatum.rootLattice C)
      (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) (C.weight z)) := by
  rw [characterBasis_apply, hC.coeff_weylCharacter hq x.2]

/-- For `SL_3` the element of index `(1, 0)` is the character `e^(1, 0) + e^(-1, 1) + e^(0, -1)` of
the defining representation. -/
theorem characterBasis_slThree (hC : (slDatum 3).IsFiniteType) :
    (characterBasis hC ⟨![1, 0], by decide⟩).1 = AddMonoidAlgebra.single ![1, 0] 1 +
      AddMonoidAlgebra.single ![-1, 1] 1 + AddMonoidAlgebra.single ![0, -1] 1 :=
  (characterBasis_apply hC _).trans (CartanDatum.weylCharacter_fundamental_of_typeA2 _ (by decide))

/-- For `SL_(n + 1)` the classes of the irreducible representations correspond to the elements of
the basis under an isomorphism from the representation ring to the character ring. -/
theorem exists_ringEquiv_image (n : ℕ) (hC : (slDatum (n + 1)).IsFiniteType) :
    ∃ e : AlgebraicGroup.SLn.RepresentationRing (n + 1) ≃+* characterRing (slDatum (n + 1)),
      e '' AlgebraicGroup.SLn.irreducibleClasses (n + 1) = Set.range (characterBasis hC) :=
  let ⟨e, _, he⟩ := exists_ringEquiv_characterRing n hC
  ⟨e, he⟩

end Published3.CharacterBasisSanity
