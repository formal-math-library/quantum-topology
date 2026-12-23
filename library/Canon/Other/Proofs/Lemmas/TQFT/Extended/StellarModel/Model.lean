import Canon.Other.Proofs.Lemmas.TQFT.Extended.CoevaluationFlips
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.FlipRev
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Frobenius
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Swallowtail
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.SymmetryCap
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.SymmetryCup
import Canon.Other.Proofs.Lemmas.TQFT.Extended.UnorientedCells

/-!
# The model of a stellar Frobenius algebra

A stellar separable symmetric Frobenius algebra gives values to the generators of the presentation
of unoriented 2-dimensional bordisms in the Morita bicategory, and every relation holds.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory Bord2 Bord2.Unoriented SymmetricMonoidalComputad
open Canon.SymmetricMonoidalBicategoryData

variable {k : Type u} [CommRing k] {A : Alg2 k}

/-- The values of the two elbows given by a context between an algebra and its opposite. -/
noncomputable def elbowBimodule (s : A ≌ opp A) : ∀ {a b : Word Unit}, Elbow a b →
    (a.eval (fun _ => A) ⟶ b.eval (fun _ => A))
  | _, _, .ev => evMor s
  | _, _, .coev => coevMor s

end Canon.Alg2

namespace Canon.StellarFrobenius

open CategoryTheory Bicategory Alg2 Bord2 Bord2.Unoriented SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free
open Canon.SymmetricMonoidalBicategoryData

variable {k : Type u} [CommRing k] (X : StellarFrobenius k)

/-- An element which, inserted in the copairing in either order, gives the unit. -/
lemma exists_window : ∃ z : X.algebra, sandwich X.frobenius.copairing z = 1 ∧
    exchangeSandwich X.frobenius.copairing z = 1 := by
  obtain ⟨T, hT⟩ := TensorProduct.exists_finset X.frobenius.copairing
  obtain ⟨z, hz⟩ :=
    FrobeniusTriple.exists_sum_mul_mul_eq_one X.frobenius X.isSymmetric X.isSeparable
  refine ⟨z, ?_⟩
  rw [hT]
  simp only [map_sum, LinearMap.sum_apply, sandwich_tmul, exchangeSandwich_tmul, ← mul_assoc]
  exact hz T Prod.fst Prod.snd hT

/-- An element which, inserted in the copairing, gives the unit. -/
noncomputable def window : X.algebra :=
  X.exists_window.choose

/-- The values of the generators. -/
@[reducible]
noncomputable def interpretation : Unoriented.computad.Interpretation (Alg2 k) where
  obj _ := X.algebra
  hom := elbowBimodule X.stellar.context
  hom₂ η := match η with
    | .cup => cupHom X.stellar.context X.window
    | .cap => capHom X.stellar.context X.isSymmetric
    | .saddle => saddleHom X.stellar.context (X.frobenius.isBicentralTensor X.isSymmetric)
    | .saddle' => saddleInv X.stellar.context (X.frobenius.isBicentralTensor X.isSymmetric)
    | .cuspDeath => X.stellar.cuspIso.hom
    | .cuspBirth => X.stellar.cuspIso.inv
    | .evUntwist => X.stellar.evTwistIso.inv
    | .evTwist => X.stellar.evTwistIso.hom
    | .coevUntwist => X.stellar.coevTwistIso.inv
    | .coevTwist => X.stellar.coevTwistIso.hom

lemma reflectedOf_hom :
    (reflectedOf X.interpretation).hom = X.stellar.cuspReflIso.hom := by
  simp only [StellarStructure.cuspReflIso, StellarStructure.reflectIso, Iso.trans_hom,
    Category.assoc]
  rfl

lemma reflectedOf_inv :
    (reflectedOf X.interpretation).inv = X.stellar.cuspReflIso.inv := by
  simp only [StellarStructure.cuspReflIso, StellarStructure.reflectIso, Iso.trans_inv,
    Category.assoc]
  rfl

/-- The value of a 2-morphism of the generators. -/
noncomputable abbrev value {x y : Gen} {f g : x ⟶ y} (η : f ⟶ g) :=
  evalCell (⟨X.interpretation, fun h => h.elim⟩ :
    Unoriented.computad.freePresentation.Model (Alg2 k)) η

set_option maxHeartbeats 4000000 in
-- The values of the cells have to be unfolded.
/-- The Morse relations hold for the values of the cells. -/
theorem morse_cellsOf {x y : Alg2 k} {k' l : x ⟶ y} {η θ : k' ⟶ l}
    (h : (cellsOf X.interpretation).MorseRelation η θ) : η = θ := by
  have hinv := fun n m => X.counit_counitPairing m n
  cases h
  · exact cupSaddle_eq _ (X.frobenius.isBicentralTensor X.isSymmetric)
      (cellsOf X.interpretation) rfl rfl X.exists_window.choose_spec.2
  · exact cupSaddleEv_eq _ (X.frobenius.isBicentralTensor X.isSymmetric)
      (cellsOf X.interpretation) rfl rfl X.exists_window.choose_spec.1
  · exact saddleCap_eq _ (cellsOf X.interpretation) X.frobenius X.isSymmetric hinv rfl rfl
  · exact saddleCapEv_eq _ (cellsOf X.interpretation) X.frobenius X.isSymmetric hinv rfl rfl
  · exact cupSaddle_eq _ (X.frobenius.isBicentralTensor X.isSymmetric)
      (cellsOf X.interpretation) rfl rfl X.exists_window.choose_spec.2
  · exact cupSaddleEv_eq _ (X.frobenius.isBicentralTensor X.isSymmetric)
      (cellsOf X.interpretation) rfl rfl X.exists_window.choose_spec.1
  · exact saddleCap_eq _ (cellsOf X.interpretation) X.frobenius X.isSymmetric hinv rfl rfl
  · exact saddleCapEv_eq _ (cellsOf X.interpretation) X.frobenius X.isSymmetric hinv rfl rfl

set_option maxHeartbeats 4000000 in
-- The values of the reflected cusps have to be unfolded.
/-- The cusp flips hold for the values of the cells. -/
theorem cuspFlip_cellsOf {x y : Alg2 k} {k' l : x ⟶ y} {η θ : k' ⟶ l}
    (h : (cellsOf X.interpretation).CuspFlip η θ) : η = θ := by
  have hinv := fun n m => X.counit_counitPairing m n
  refine (cellsOf X.interpretation).cuspFlip_eq_of_folds ?_ X.stellar.cuspIso.hom_inv_id ?_ ?_
    X.stellar.cuspIso.inv_hom_id ?_ ?_ ?_ ?_ h
  · exact fun h => X.morse_cellsOf h
  · exact (congrArg₂ (· ≫ ·) X.reflectedOf_inv X.reflectedOf_hom).trans
      X.stellar.cuspReflIso.inv_hom_id
  · exact (congrArg₂ (· ≫ ·) X.reflectedOf_hom X.reflectedOf_inv).trans
      X.stellar.cuspReflIso.hom_inv_id
  · exact X.stellar.flipCuspSaddle_eq (cellsOf X.interpretation) X.frobenius X.isSymmetric hinv
      rfl rfl rfl X.reflectedOf_inv
  · exact X.stellar.flipCuspSaddleRev_eq (cellsOf X.interpretation) X.frobenius X.isSymmetric
      hinv rfl rfl rfl X.reflectedOf_hom
  · exact X.stellar.flipCuspSaddle_eq (cellsOf X.interpretation) X.frobenius X.isSymmetric hinv
      rfl rfl rfl X.reflectedOf_inv
  · exact X.stellar.flipCuspSaddleRev_eq (cellsOf X.interpretation) X.frobenius X.isSymmetric
      hinv rfl rfl rfl X.reflectedOf_hom

set_option maxHeartbeats 4000000 in
-- The values of the relations are long pastings that have to be unfolded.
/-- Every relation holds. -/
theorem value_relation {x y : Gen} {f g : x ⟶ y} {η θ : f ⟶ g} (h : Relation η θ) :
    X.value η = X.value θ := by
  have hinv := fun n m => X.counit_counitPairing m n
  cases h with
  | morse h =>
    cases h
    · exact cupSaddle_eq _ (X.frobenius.isBicentralTensor X.isSymmetric) (cellsOf X.interpretation)
        rfl rfl
        X.exists_window.choose_spec.2
    · exact cupSaddleEv_eq _ (X.frobenius.isBicentralTensor X.isSymmetric)
        (cellsOf X.interpretation) rfl rfl
        X.exists_window.choose_spec.1
    · exact saddleCap_eq _ (cellsOf X.interpretation) X.frobenius X.isSymmetric hinv rfl rfl
    · exact saddleCapEv_eq _ (cellsOf X.interpretation) X.frobenius X.isSymmetric hinv rfl rfl
    · exact cupSaddle_eq _ (X.frobenius.isBicentralTensor X.isSymmetric) (cellsOf X.interpretation)
        rfl rfl
        X.exists_window.choose_spec.2
    · exact cupSaddleEv_eq _ (X.frobenius.isBicentralTensor X.isSymmetric)
        (cellsOf X.interpretation) rfl rfl
        X.exists_window.choose_spec.1
    · exact saddleCap_eq _ (cellsOf X.interpretation) X.frobenius X.isSymmetric hinv rfl rfl
    · exact saddleCapEv_eq _ (cellsOf X.interpretation) X.frobenius X.isSymmetric hinv rfl rfl
  | cuspInversion => exact X.stellar.cuspIso.hom_inv_id
  | cuspInversion' => exact X.stellar.cuspIso.inv_hom_id
  | swallowtail =>
    refine (eval_swallowtail X.interpretation).trans ?_
    exact X.stellar.swallowtail_eq (cellsOf X.interpretation) rfl X.reflectedOf_hom
  | swallowtailEv =>
    refine (eval_swallowtailEv X.interpretation).trans ?_
    exact X.stellar.swallowtailEv_eq (cellsOf X.interpretation) rfl X.reflectedOf_hom
  | cuspFlip h =>
    cases h
    · exact (eval_flipCuspSaddle X.interpretation).trans
        ((X.cuspFlip_cellsOf .flip).trans (eval_flipSaddleCusp X.interpretation).symm)
    · exact (eval_flipCuspSaddleRev X.interpretation).trans
        ((X.cuspFlip_cellsOf .flipRev).trans (eval_flipSaddleCuspRev X.interpretation).symm)
    · exact (eval_flipCuspSaddle X.interpretation).trans
        ((X.cuspFlip_cellsOf .flip).trans (eval_flipSaddleCusp X.interpretation).symm)
    · exact (eval_flipCuspSaddleRev X.interpretation).trans
        ((X.cuspFlip_cellsOf .flipRev).trans (eval_flipSaddleCuspRev X.interpretation).symm)
    · exact (eval_flipCoevCuspSaddle X.interpretation).trans
        ((X.cuspFlip_cellsOf .flipCoev).trans (eval_flipCoevSaddleCusp X.interpretation).symm)
    · exact (eval_flipCoevCuspSaddleRev X.interpretation).trans
        ((X.cuspFlip_cellsOf .flipCoevRev).trans (eval_flipCoevSaddleCuspRev X.interpretation).symm)
    · exact (eval_flipCoevCuspSaddle X.interpretation).trans
        ((X.cuspFlip_cellsOf .flipCoev).trans (eval_flipCoevSaddleCusp X.interpretation).symm)
    · exact (eval_flipCoevCuspSaddleRev X.interpretation).trans
        ((X.cuspFlip_cellsOf .flipCoevRev).trans (eval_flipCoevSaddleCuspRev X.interpretation).symm)
  | evTwistUntwist => exact X.stellar.evTwistIso.hom_inv_id
  | evUntwistTwist => exact X.stellar.evTwistIso.inv_hom_id
  | coevTwistUntwist => exact X.stellar.coevTwistIso.hom_inv_id
  | coevUntwistTwist => exact X.stellar.coevTwistIso.inv_hom_id
  | evTwistTwice => exact X.stellar.evTwistIso_twice
  | coevTwistTwice => exact X.stellar.coevTwistIso_twice
  | symmetryCap =>
    exact X.stellar.symmetryCap_eq X.isSymmetric fun n m => X.counit_unitPairing_flipInv n m
  | symmetryCup =>
    exact X.stellar.symmetryCup_eq X.frobenius X.counit_unitPairing_flipInv X.isSymmetric
      (cellsOf X.interpretation) X.exists_window.choose_spec.1 X.exists_window.choose_spec.2
      rfl rfl

/-- A stellar separable symmetric Frobenius algebra as a model of the presentation of unoriented
2-dimensional bordisms: the point goes to the algebra, the elbows to the bimodules of its
context. -/
noncomputable def model : Unoriented.presentation.Model (Alg2 k) where
  toInterpretation := X.interpretation
  rel h := X.value_relation h

end Canon.StellarFrobenius
