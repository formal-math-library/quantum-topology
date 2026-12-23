import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists
import Canon.Lemmas.QuantumAffine.ModuleMonomial
import Canon.Lemmas.QuantumAffine.QCharacterGlue
import Canon.Lemmas.QuantumAffine.TensorCharacter
import Canon.Lemmas.QuantumAffine.TrivialModule
import Canon.QuantumGroup.QuantumAffineQCharacter.Statements

/-!
# The q-character is a ring homomorphism

The q-character is additive on short exact sequences, tensor products of type 1 modules exist and
their q-characters are the products, and the trivial module has q-character `1`.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

/-- The q-character is a ring homomorphism on the Grothendieck group.

Route: the published proof reads the q-character off the universal R-matrix, whose existence
and triangularity give the multiplicativity, and takes tensor products from the coproduct in the
Drinfeld–Jimbo generators.  Here the q-character is the generating series of the joint generalised
eigenspaces of the Cartan series.  The proposition on their eigenvalues that the published proof
cites is `exists_monomial`: each of them is a monomial.  The corollary that the fundamental modules
generate the Grothendieck ring serves the injectivity of the q-character alone, which is not part of
the statement, and is not used.  Additivity is `exists_addMonoidHom_qCharacter`.  A tensor product
is built by `exists_isTensorProduct` with neither braid group nor R-matrix: the coproduct of the
finite quantum group and of the two affine generators is extended to all currents, and the relations
of the new realisation are detected by the adjoint action.  Multiplicativity is
`qCharacter_of_isTensorProduct`, from the triangularity of the Cartan series for the height of the
first factor. -/
theorem qCharacter_ringHom_proved {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (q : ℂˣ) (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q) :
    ∃ φ : RepGroup C q →+ QCharacterRing I,
      (∀ V : TypeOneModule C q, ⨆ m, lWeightSpace C q V m = ⊤) ∧
      (∀ V : TypeOneModule C q, φ (RepGroup.of C q V) = qCharacter C q V) ∧
      (∀ V W : TypeOneModule C q, ∃ T, IsTensorProduct C q V W T) ∧
      (∀ V W T : TypeOneModule C q, IsTensorProduct C q V W T →
        φ (RepGroup.of C q T) = φ (RepGroup.of C q V) * φ (RepGroup.of C q W)) ∧
      (∃ V : TypeOneModule C q, IsTrivialModule C q V) ∧
      ∀ V : TypeOneModule C q, IsTrivialModule C q V →
        φ (RepGroup.of C q V) = 1 := by
  obtain ⟨φ, hφ, -⟩ := exists_addMonoidHom_qCharacter (C := C) hq
  refine ⟨φ, fun V => ?_, hφ, exists_isTensorProduct hfin hsimple hq, fun V W T h => ?_,
    exists_isTrivialModule, fun V hV => ?_⟩
  · set A := loopAction C q V V.typeOne.1 (qPow_sub_inv_ne_zero hq)
    refine eq_top_iff.2 (A.iSup_lSpace.ge.trans (iSup_le fun p => ?_))
    by_cases hp : A.lSpace p = ⊥
    · exact hp.le.trans bot_le
    obtain ⟨m, rfl⟩ := exists_monomial hfin hfin.shortStrings V.typeOne hq hp
    exact (lWeightSpace_eq_lSpace V.typeOne.1 (qPow_sub_inv_ne_zero hq) m).ge.trans
      (le_iSup (fun m => lWeightSpace C q V m) m)
  · rw [hφ, hφ, hφ, qCharacter_of_isTensorProduct hfin hsimple hq V W T h]
  · rw [hφ, qCharacter_of_isTrivialModule hq V hV]

end QuantumGroup.QuantumAffine
