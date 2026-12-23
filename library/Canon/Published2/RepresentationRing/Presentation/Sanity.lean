/-
Tests for the representation ring of a presented group.
-/
import Canon.Lemmas.Checks.CharacterVariety.UniversalRings
import Canon.Published2.RepresentationRing.Presentation
import Canon.Published3.CharacterVariety.RepresentationIdeal.Sanity

/-!
# Tests for the representation ring of a presented group

* The isomorphism carries the universal matrix of a generator to the class of its generic matrix,
  and it is the only isomorphism that does.
* The quotient by the ideal of a presentation has the universal property: its maps to an algebra `B`
  are the representations of the presented group in `SL_n(B)`.
* The universal matrix of an element of order two in `SL₂` is diagonal.
-/

namespace Published2.RepresentationRing.PresentationSanity

open Matrix MvPolynomial Published3.CharacterVariety

variable {R : Type*} [CommRing R] {n : ℕ} {α : Type*} {rels : Set (FreeGroup α)}

/-- The universal matrix of a generator goes to the class of its generic matrix. -/
theorem presentationEquiv_universalRep (a : α) (i j : Fin n) :
    presentationEquiv R n rels ((Skein.universalRep R n _ (PresentedGroup.of a)).1 i j) =
      Ideal.Quotient.mk (representationIdeal R n rels) (X (a, i, j)) :=
  (aeval_X _ _).trans (classRep_of_apply rels a i j)

/-- For the infinite cyclic group the upper right entry of the universal matrix of the generator in
`SL₂` goes to the class of `x₀₁`. -/
theorem presentationEquiv_upper_right : presentationEquiv ℤ 2 (∅ : Set (FreeGroup Unit))
    ((Skein.universalRep ℤ 2 _ (PresentedGroup.of ())).1 0 1) =
      Ideal.Quotient.mk (representationIdeal ℤ 2 ∅) (X ((), 0, 1)) :=
  presentationEquiv_universalRep () 0 1

/-- The inverse carries the class of the generic matrix of a generator to its universal matrix. -/
theorem presentationEquiv_symm_mk (a : α) (i j : Fin n) :
    (presentationEquiv R n rels).symm (Ideal.Quotient.mk _ (X (a, i, j))) =
      (Skein.universalRep R n _ (PresentedGroup.of a)).1 i j :=
  (AlgEquiv.symm_apply_eq _).2 (presentationEquiv_universalRep a i j).symm

/-- Only this isomorphism carries the universal matrices of the generators to the classes of their
generic matrices. -/
theorem eq_presentationEquiv (e : Skein.SLRepRing R n (PresentedGroup rels) ≃ₐ[R]
      MvPolynomial (α × Fin n × Fin n) R ⧸ representationIdeal R n rels)
    (he : ∀ a i j, e ((Skein.universalRep R n _ (PresentedGroup.of a)).1 i j) =
      Ideal.Quotient.mk (representationIdeal R n rels) (X (a, i, j))) :
    e = presentationEquiv R n rels := by
  have h : e.symm.toAlgHom = (presentationEquiv R n rels).symm.toAlgHom :=
    Ideal.Quotient.algHom_ext _ <| MvPolynomial.algHom_ext fun x =>
      ((AlgEquiv.symm_apply_eq _).2 (he x.1 x.2.1 x.2.2).symm).trans
        (presentationEquiv_symm_mk x.1 x.2.1 x.2.2).symm
  rw [← AlgEquiv.symm_symm e, ← AlgEquiv.symm_symm (presentationEquiv R n rels)]
  exact congrArg AlgEquiv.symm (AlgEquiv.ext fun x => DFunLike.congr_fun h x)

/-- **The universal property of the quotient.**  The algebra maps from the quotient by the ideal of
the representation scheme to an algebra `B` are the representations of the presented group in `SL_n(B)`. -/
theorem existsUnique_algHom {B : Type*} [CommRing B] [Algebra R B]
    (ρ : PresentedGroup rels →* SpecialLinearGroup (Fin n) B) :
    ∃! f : MvPolynomial (α × Fin n × Fin n) R ⧸ representationIdeal R n rels →ₐ[R] B,
      ∀ a i j, f (Ideal.Quotient.mk _ (X (a, i, j))) = (ρ (PresentedGroup.of a)).1 i j := by
  refine ⟨(Skein.SLRepRing.lift ρ).comp (presentationEquiv R n rels).symm.toAlgHom,
    fun a i j => ?_, fun f hf => ?_⟩
  · exact (congrArg _ (presentationEquiv_symm_mk a i j)).trans (aeval_X _ _)
  · refine Ideal.Quotient.algHom_ext _ <| MvPolynomial.algHom_ext fun x => ?_
    exact (hf x.1 x.2.1 x.2.2).trans
      ((congrArg _ (presentationEquiv_symm_mk x.1 x.2.1 x.2.2)).trans (aeval_X _ _)).symm

/-- For matrices of size two the universal representation ring is the official one. -/
theorem presentationEquiv_repRing (a : α) (i j : Fin 2) :
    presentationEquiv R 2 rels (Checks.UniversalRings.repRingEquiv R (PresentedGroup rels)
        (CharacterVariety.RepRing.univMatrix R _ (PresentedGroup.of a) i j)) =
      Ideal.Quotient.mk (representationIdeal R 2 rels) (X (a, i, j)) :=
  presentationEquiv_universalRep a i j

/-- **The group of order two.**  The universal matrix of its generator in `SL₂` over the rational
numbers is diagonal. -/
theorem universalRep_two : (Skein.universalRep ℚ 2
    (PresentedGroup {(FreeGroup.of () * FreeGroup.of () : FreeGroup Unit)})
      (PresentedGroup.of ())).1 0 1 = 0 := by
  refine (presentationEquiv ℚ 2 {FreeGroup.of () * FreeGroup.of ()}).injective ?_
  rw [presentationEquiv_universalRep, map_zero, Ideal.Quotient.eq_zero_iff_mem]
  have h := Ideal.mul_mem_left _ (C (1 / 2)) (RepresentationIdeal.Sanity.two_mul_X_mem ℚ)
  rwa [← mul_assoc, ← map_ofNat C 2, ← map_mul, one_div, inv_mul_cancel₀ two_ne_zero, map_one,
    one_mul] at h

end Published2.RepresentationRing.PresentationSanity
