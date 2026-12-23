import Canon.Published2.KnotDGA.BraidRepresentation
import Canon.Lemmas.KnotContact.AddStrand
import Canon.Lemmas.KnotContact.AugmentationSet
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Tests of the representation of the braid group on the algebra of cords

The values of an Artin generator, also in the signs of Ng, the agreement with the action of words,
the cords to and from a strand that the braid leaves alone, whose coefficients are the matrices
`Φ^L` and `Φ^R`, and the full twist of two strands, which acts trivially by `φ` and not by `φ^ext`.
-/

namespace Published2.KnotDGA.BraidRepresentationSanity

open KnotContact

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The first Artin generator on three strands. -/
theorem crossingAutomorphism_values :
    let φ := crossingAutomorphism R (n := 3) 0
    let a := cord R (ι := Fin 3)
    φ (a 0 1) = -a 1 0 ∧ φ (a 1 0) = -a 0 1 ∧ φ (a 2 1) = a 2 0 ∧ φ (a 1 2) = a 0 2 ∧
      φ (a 2 0) = a 2 1 - a 2 0 * a 0 1 ∧ φ (a 0 2) = a 1 2 - a 1 0 * a 0 2 := by
  simp [crossingAutomorphism, crossingImage, cord, letterFst, letterSnd]

/-- The endomorphism that multiplies the cord from `i` to `j` by `s i j`. -/
private noncomputable def scale (s : Fin n → Fin n → R) :
    CordAlgebra R (Fin n) →ₐ[R] CordAlgebra R (Fin n) :=
  FreeAlgebra.lift R fun p => s p.1.1 p.1.2 • FreeAlgebra.ι R p

private theorem scale_cord (s : Fin n → Fin n → R) (i j : Fin n) :
    scale s (cord R i j) = s i j • cord R i j := by
  by_cases h : i = j <;> simp [scale, cord, h]

private theorem crossingAutomorphism_cord (k : Fin (n - 1)) {i j : Fin n} (h : i ≠ j) :
    crossingAutomorphism R k (cord R i j) = crossingImage R (letterFst k) (letterSnd k) i j := by
  rw [cord, dif_neg h]
  exact FreeAlgebra.lift_ι_apply ..

/-- In the signs of Ng: after all cords are negated, and the strand `k` has changed its sign, the
automorphism of the generator `σ k` has the values that Ng gives. -/
theorem crossingAutomorphism_signs (k : Fin (n - 1)) :
    let p : Fin n := letterFst k
    let q : Fin n := letterSnd k
    let a := cord R (ι := Fin n)
    let ψ (x : CordAlgebra R (Fin n)) := scale (fun _ _ => -1) (crossingAutomorphism R k
      (scale (fun _ _ => -1) (scale (fun i j => if i = p ∨ j = p then -1 else 1) x)))
    ψ (a p q) = a q p ∧ ψ (a q p) = a p q ∧ ∀ i, i ≠ p → i ≠ q →
      ψ (a p i) = -a q i - a q p * a p i ∧ ψ (a i p) = -a i q - a i p * a p q ∧
      ψ (a q i) = a p i ∧ ψ (a i q) = a i p ∧ ∀ j, j ≠ p → j ≠ q → ψ (a i j) = a i j := by
  have hpq : (letterFst k : Fin n) ≠ letterSnd k := by
    simp only [letterFst, letterSnd, Fin.ext_iff, ne_eq]
    omega
  intro p q a ψ
  have hψ {i j : Fin n} (h : i ≠ j) : ψ (a i j) = (if i = p ∨ j = p then -1 else 1 : R) •
      -scale (fun _ _ => -1) (crossingImage R p q i j) := by
    simp only [ψ, a, scale_cord, map_smul, crossingAutomorphism_cord k h, p, q, smul_neg,
      neg_smul, one_smul, map_neg]
  have hs (i j : Fin n) : scale (fun _ _ => -1) (cord R i j) = -cord R i j := by
    rw [scale_cord, neg_smul, one_smul]
  change p ≠ q at hpq
  refine ⟨?_, ?_, fun i hip hiq => ⟨?_, ?_, ?_, ?_, fun j hjp hjq => ?_⟩⟩
  · rw [hψ hpq]
    simp [crossingImage, hs, a]
  · rw [hψ hpq.symm]
    simp [crossingImage, hs, a, hpq.symm]
  · rw [hψ hip.symm]
    simp [crossingImage, hs, a, hip, hiq, hpq]
    abel
  · rw [hψ hip]
    simp [crossingImage, hs, a, hip, hiq, hpq]
    abel
  · rw [hψ hiq.symm]
    simp [crossingImage, hs, a, hip, hiq, hpq.symm]
  · rw [hψ hiq]
    simp [crossingImage, hs, a, hip, hiq, hpq.symm]
  · by_cases hij : i = j
    · subst hij
      simp [ψ, a, cord]
    · rw [hψ hij]
      simp [crossingImage, hs, a, hip, hiq, hjp, hjq]

/-- An Artin generator acts by its automorphism. -/
theorem braidRepresentation_σ (k : Fin (n - 1)) :
    braidRepresentation R n (Braid.BraidGroup.σ k) = crossingAutomorphism R k :=
  Braid.BraidGroup.lift_σ ..

/-- The braid of a word acts as the word. -/
theorem braidRepresentation_mk (w : List (Fin (n - 1) × Bool)) (x : CordAlgebra R (Fin n)) :
    braidRepresentation R n (Braid.BraidGroup.mk n (FreeGroup.mk w)) x = braidAction R n w x := by
  induction w generalizing x with
  | nil => rw [← FreeGroup.one_eq_mk, map_one, map_one]; rfl
  | cons g w ih =>
    rw [show FreeGroup.mk (g :: w) = FreeGroup.mk [g] * FreeGroup.mk w from rfl, map_mul, map_mul,
      AlgEquiv.mul_apply, ih]
    obtain ⟨k, _ | _⟩ := g
    · rw [show FreeGroup.mk [(k, false)] = (FreeGroup.of k)⁻¹ from rfl, map_inv, map_inv,
        Braid.BraidGroup.mk_of, braidRepresentation_σ]
      rfl
    · rw [show FreeGroup.mk [(k, true)] = FreeGroup.of k from rfl, Braid.BraidGroup.mk_of,
        braidRepresentation_σ]
      rfl

/-- The braids leave the new strand alone: the matrices `Φ^L` and `Φ^R` are the coefficients of
`φ^ext` on the cords to and from it. -/
theorem extendedRepresentation_newStrand (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    let φ := extendedRepresentation R n (Braid.BraidGroup.mk n (FreeGroup.mk w))
    φ (cord R i.castSucc (Fin.last n)) =
        ∑ j, cordEmb (leftMatrix R n w i j) * cord R j.castSucc (Fin.last n) ∧
      φ (cord R (Fin.last n) i.castSucc) =
        ∑ j, cord R (Fin.last n) j.castSucc * cordEmb (rightMatrix R n w j i) := by
  have e (β : Braid.BraidGroup (n + 1)) (x : CordAlgebra R (Fin (n + 1))) :
      braidRepresentation R (n + 1) β x = (NgDGA.braidTwist R (n + 1) β).val.φ x := by
    obtain ⟨u, rfl⟩ := Braid.BraidGroup.mk_surjective _ β
    rw [← FreeGroup.mk_toWord (x := u), braidRepresentation_mk, braidTwist_mk]
  have h := extends_braidTwist (R := R) (Braid.BraidGroup.mk n (FreeGroup.mk w))
  rw [braidTwist_mk w] at h
  simp only [extendedRepresentation, MonoidHom.comp_apply, e, cord, dif_neg,
    (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne', not_false_eq_true]
  exact ⟨h.to_last i, h.from_last i⟩

/-- With a third strand added, the first Artin generator moves the ends of its cords. -/
theorem extendedRepresentation_two :
    extendedRepresentation R 2 (Braid.BraidGroup.σ 0) (cord R 2 1) = cord R 2 0 := by
  rw [extendedRepresentation, MonoidHom.comp_apply, Braid.BraidGroup.inclSucc_σ,
    braidRepresentation_σ]
  simp [crossingAutomorphism, crossingImage, cord, letterFst, letterSnd]

/-- The full twist of two strands acts trivially on their cords, so that `φ` is not injective, but
not on the cords to a third strand. -/
theorem fullTwist [Nontrivial R] :
    braidRepresentation R 2 (Braid.BraidGroup.σ 0 ^ 2) = 1 ∧
      extendedRepresentation R 2 (Braid.BraidGroup.σ 0 ^ 2) ≠ 1 := by
  have h (m : ℕ) (k : Fin (m - 1)) (x : CordAlgebra R (Fin m)) :
      braidRepresentation R m (Braid.BraidGroup.σ k ^ 2) x =
        crossingAutomorphism R k (crossingAutomorphism R k x) := by
    rw [sq, map_mul, braidRepresentation_σ]; rfl
  constructor
  · refine AlgEquiv.coe_toAlgHom_injective (FreeAlgebra.hom_ext (funext fun p => ?_))
    obtain ⟨⟨i, j⟩, hij⟩ := p
    change braidRepresentation R 2 _ (FreeAlgebra.ι R _) = _
    rw [h]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | simp [crossingAutomorphism, crossingImage, cord, letterFst, letterSnd]
  · intro h'
    have e := congrArg (fun f : CordAlgebra R (Fin 3) ≃ₐ[R] CordAlgebra R (Fin 3) =>
      FreeAlgebra.lift R (fun _ => (1 : R)) (f (cord R 2 1))) h'
    rw [extendedRepresentation, MonoidHom.comp_apply, map_pow, Braid.BraidGroup.inclSucc_σ] at e
    simp only [h 3] at e
    simp [crossingAutomorphism, crossingImage, cord, letterFst,
      letterSnd] at e

end Published2.KnotDGA.BraidRepresentationSanity
