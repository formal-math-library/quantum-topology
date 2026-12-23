import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.Generators
import Canon.SU2Rep.SymplecticVolume
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Surface groups are standard and Hopfian

A group with standard generators is the standard one-relator group of its genus, so a surjection
onto it from that group is one-to-one.

## Main results

* `ConjectureProofs.SymplecticVolume.nonempty_mulEquiv_orientableWord`: standard generators give
  an isomorphism with the standard one-relator group.
* `ConjectureProofs.SymplecticVolume.injective_of_surjective_orientableWord`: Hopficity.
-/

noncomputable section

open Canon Canon.SurfaceWord

namespace ConjectureProofs.SymplecticVolume

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}

/-- A group with standard generators of genus `g` is the standard one-relator group of genus
`g`. -/
theorem nonempty_mulEquiv_orientableWord (hab : SU2Rep.IsStandardGenerators a b) :
    Nonempty (PresentedGroup {orientableWord g} ≃* Γ) := by
  obtain ⟨hs, hk⟩ := hab
  let E : Fin g ⊕ Fin g ≃ Fin g × Fin 2 :=
    { toFun := Sum.elim (fun i => (i, 0)) fun i => (i, 1)
      invFun := fun p => ![Sum.inl p.1, Sum.inr p.1] p.2
      left_inv := by rintro (i | i) <;> rfl
      right_inv := by rintro ⟨i, j⟩; fin_cases j <;> rfl }
  have hE : FreeGroup.map E
      (SU2Rep.commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = orientableWord g := by
    rw [SU2Rep.commutatorProd, List.take_of_length_le (by simp), orientableWord, map_list_prod,
      List.map_ofFn]
    simp [E, Function.comp_def, commutatorElement_def]
  obtain ⟨e⟩ := nonempty_mulEquiv_of_map E hE
  exact ⟨e.symm.trans ((QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hs))⟩

/-- A surjection onto a surface group from the standard group of the same genus is one-to-one. -/
theorem injective_of_surjective_orientableWord (hab : SU2Rep.IsStandardGenerators a b)
    {f : PresentedGroup {orientableWord g} →* Γ} (hf : Function.Surjective f) :
    Function.Injective f := by
  obtain ⟨θ⟩ := nonempty_mulEquiv_orientableWord hab
  have h := injective_of_surjective_surfaceGroup (f := θ.symm.toMonoidHom.comp f)
    (θ.symm.surjective.comp hf)
  exact Function.Injective.of_comp (f := θ.symm) h

end ConjectureProofs.SymplecticVolume

end
