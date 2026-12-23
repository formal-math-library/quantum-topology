/-
Tests for the character ring of a Cartan datum.
-/
import Canon.Lemmas.Links3.RootSystem.RepresentationRingSL
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Published3.RootSystem.CharacterRing

/-!
# Tests for the character ring

* An element is in the character ring when its coefficients are invariant under the simple
  reflections.
* The character ring of `slDatum N` is isomorphic to the representation ring of `SL_N`.
* For `SL_2` the character `e^1 + e^(-1)` of the defining representation is in the ring, and `e^1`
  is not.  For `SL_3` the character of the defining representation is in the ring, although it is
  not invariant under `x ↦ -x`.
-/

namespace Published3.CharacterRingSanity

open QuantumGroup AddMonoidAlgebra

/-- An element of the group ring is in the character ring exactly when its coefficients at a weight
and at the image of the weight under each simple reflection agree. -/
theorem mem_characterRing_iff {I : Type*} {C : CartanDatum I} {E : AddMonoidAlgebra ℤ (I → ℤ)} :
    E ∈ characterRing C ↔ ∀ i x, E.coeff (C.simpleReflection i x) = E.coeff x := by
  have hw (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) :
      mapDomain w E = E ↔ ∀ x, E.coeff (w x) = E.coeff x := by
    have h (x : I → ℤ) : (mapDomain w E).coeff (w x) = E.coeff x := by
      rw [coeff_mapDomain, Finsupp.mapDomain_apply w.injective]
    refine ⟨fun hE x => by rw [← h x, hE], fun hE => coeff_injective (Finsupp.ext fun y => ?_)⟩
    rw [← w.apply_symm_apply y, h, hE]
  rw [mem_characterRing]
  refine ⟨fun h i x => ?_, fun h ⟨w, hmem⟩ => (hw _).2 ?_⟩
  · rw [← C.simpleReflectionEquiv_apply]
    exact (hw _).1 (h ⟨_, C.simpleReflectionEquiv_mem i⟩) x
  · induction hmem using Subgroup.closure_induction with
    | mem s hs =>
      obtain ⟨i, hi⟩ := hs
      exact fun x => by rw [hi, h]
    | one => exact fun x => rfl
    | mul s t _ _ hs ht => exact fun x => by rw [LinearEquiv.mul_apply, hs, ht]
    | inv s _ hs => exact fun x => by rw [← hs, ← LinearEquiv.mul_apply, mul_inv_cancel]; rfl

/-- The character ring of the Cartan datum of `sl_(n + 1)` is isomorphic to the representation ring
of `SL_(n + 1)`. -/
theorem nonempty_representationRing_equiv (n : ℕ) :
    Nonempty (AlgebraicGroup.SLn.RepresentationRing (n + 1) ≃+* characterRing (slDatum (n + 1))) :=
  ⟨(exists_ringEquiv_characterRing n (CartanDatum.isFiniteType_typeA n)).choose⟩

/-- For `SL_2` the ring contains `e^1 + e^(-1)` and does not contain `e^1`. -/
theorem slTwo_mem : single ![1] 1 + single ![-1] 1 ∈ characterRing (slDatum 2) ∧
    single ![1] 1 ∉ characterRing (slDatum 2) := by
  have h1 (a : ℤ) (x : Fin 1 → ℤ) : ![a] = x ↔ a = x 0 := by
    simp [funext_iff]
  have h2 (i : Fin 1) (x : Fin 1 → ℤ) : (slDatum 2).simpleReflection i x 0 = -x 0 := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h : (slDatum 2).cartan (0 : Fin 1) (0 : Fin 1) = 2 := (slDatum 2).cartan_diag _
    change x 0 - x 0 * (slDatum 2).cartan (0 : Fin 1) (0 : Fin 1) = -x 0
    rw [h]
    ring
  constructor
  · refine mem_characterRing_iff.2 fun (i : Fin 1) (x : Fin 1 → ℤ) => ?_
    simp only [coeff_add, coeff_single, Finsupp.add_apply, Finsupp.single_apply, h1, h2]
    split_ifs <;> omega
  · intro h
    have h3 := mem_characterRing_iff.1 h (0 : Fin 1) ![1]
    simp only [coeff_single, Finsupp.single_apply, h1, h2] at h3
    simp at h3

/-- For `SL_3` the character `e^(1, 0) + e^(-1, 1) + e^(0, -1)` of the defining representation is in
the ring. -/
theorem slThree_mem : single ![1, 0] 1 + single ![-1, 1] 1 + single ![0, -1] 1 ∈
    characterRing (slDatum 3) := by
  have h : (slDatum 3).cartan = (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) := by decide
  have h1 := CartanDatum.weylCharacter_fundamental_of_typeA2 (C := slDatum 3) h
  rw [← h1]
  exact weylCharacter_mem_characterRing _ _

end Published3.CharacterRingSanity
