/-
Tests for representations of the Hecke algebra given by idempotents.
-/
import Canon.Published3.Hecke.Antisymmetriser
import Canon.Published3.Hecke.OfIdempotents
import Canon.Published3.KazhdanWenzl.HeckeRepresentation

/-!
# Tests for representations of the Hecke algebra given by idempotents

The homomorphism is the only one with the given values on the idempotent generators, every
homomorphism from the Hecke algebra arises, and the representations on tensor powers are a case.
-/

namespace Published3.HeckeOfIdempotentsSanity

open Hecke HeckeAlgebraB

section Values

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {q γ : k} (hγ : γ * (1 + q) ^ 2 = q) {n : ℕ}

/-- The idempotent generators go to the given idempotents. -/
theorem ofIdempotents_idem (e : Fin (n - 1) → A) (he : ∀ i, e i * e i = e i)
    (hcomm : ∀ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j → e i * e j = e j * e i)
    (hbraid : ∀ i j : Fin (n - 1), (j : ℕ) = i + 1 →
      e i * e j * e i - γ • e i = e j * e i * e j - γ • e j) (i : Fin (n - 1)) :
    ofIdempotents hγ e he hcomm hbraid (idem q i) = e i := by
  rw [idem, map_smul, map_sub, map_smul, map_one, ofIdempotents, lift_T, sub_sub_cancel, smul_smul,
    inv_mul_cancel₀ (one_add_ne_zero hγ), one_smul]

/-- Every homomorphism from the Hecke algebra is given by the images of the idempotent
generators. -/
theorem eq_ofIdempotents (φ : HeckeAlgebraB k (q - 1) q n →ₐ[k] A) :
    ∃ he hcomm hbraid, φ = ofIdempotents hγ (fun i => φ (idem q i)) he hcomm hbraid := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_, algHom_ext _ _ fun i => ?_⟩
  · rw [← map_mul, idem_mul_self hγ]
  · rw [← map_mul, idem_comm i j hij, map_mul]
  · simpa only [map_sub, map_mul, map_smul] using congrArg φ (idem_relation hγ i j hij)
  · rw [ofIdempotents, lift_T, ← sub_idem hγ, map_sub, map_smul, map_smul, map_one]

/-- All idempotents equal to `1` give the sign representation. -/
theorem ofIdempotents_one :
    ofIdempotents hγ (n := n) (fun _ => (1 : k)) (fun _ => one_mul 1) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) = signRep q n :=
  algHom_ext _ _ fun i => by
    rw [ofIdempotents, lift_T, signRep, lift_T, smul_eq_mul, smul_eq_mul]
    ring

end Values

section Monoidal

open CategoryTheory MonoidalCategory BraidRep KazhdanWenzl

universe w v u

/-- The representation on the tensor powers of an object given by an idempotent `a` is the one
given by the copies of `a` on neighbouring factors. -/
theorem idempotentRep_eq {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} {q γ : k}
    (hγ : γ * (1 + q) ^ 2 = q) (a : X ⊗ X ⟶ X ⊗ X) (ha : a ≫ a = a) (hrel : BraidRelation γ a)
    (n : ℕ) : ∃ he hcomm hbraid, idempotentRep q γ hγ a ha hrel n =
      ofIdempotents hγ (adjacent a n) he hcomm hbraid := by
  have h : ∀ i, idempotentRep q γ hγ a ha hrel n (idem q i) = adjacent a n i := fun i => by
    rw [idem, map_smul, map_sub, map_smul, map_one, idempotentRep, heckeRep, lift_T,
      adjacent_generator, sub_sub_cancel, smul_smul, inv_mul_cancel₀ (one_add_ne_zero hγ), one_smul]
  simpa only [h] using eq_ofIdempotents hγ (idempotentRep q γ hγ a ha hrel n)

end Monoidal

end Published3.HeckeOfIdempotentsSanity
