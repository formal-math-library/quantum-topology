import Canon.BraidedDualizability.Invertible.Proofs
import Canon.CraneYetter.Proofs.ConjectureProofs.FramedTheory
import Canon.Lemmas.DefectTQFT.Walls.LocalModular
import Canon.Lemmas.FurtherProofs.Anomaly.Proofs.InvertibleFusion
import Canon.Lemmas.FurtherProofs.Anomaly.Proofs.PointInvertible

/-!
# The framed field theory of a modular category is invertible

The first half of the assertion of Freed–Teleman and of Walker on the four-dimensional field
theory of a modular category. A modular category has trivial Müger centre, so it is invertible in
`BrTens` and hence in `BrFus`. So the value at the point of its framed field theory is invertible,
and then the theory is.

## Main results

* `FurtherProofs.isInvertibleTheory_of_isModular`: in a model of `BrFus`.
* `FurtherProofs.exists_framedTheory_and_forall_isInvertibleTheory`: with existence, the clauses
  of `ReshetikhinTuraev.exists_isInvertibleTheory_isDBrane_isPairInvariant` on the framed theory.
-/

open CategoryTheory Simplicial Opposite HigherCat BraidedDualizability

namespace FurtherProofs

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {C : Type 1} [Category.{0} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- In every model of `BrFus` a framed field theory with a modular category as its value at the
point is invertible. -/
theorem isInvertibleTheory_of_isModular (hθ : TensorCat.IsModular k θ)
    {X : PrTensor.BrTensCat k} {I : C ⥤ X.carrier} [I.Braided] [I.Additive] [I.Linear k]
    (hI : PrTensor.IsIndCompletion I) {S : PrTensor.SubBrTens k} (hS : S.IsBrFus) (hX : S.obj X)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4} (hB : IsSymmetricMonoidalComplete B)
    (Q : PrTensor.BrTensPresentation S B)
    (Z : (symmMonoidalFun (HigherBord.PBordFrGamma 4 4) B).Obj)
    (hZ : IsEquivalentObj (B.obj (1 : ℕ))
      ((HigherBord.PBordFrGamma.evalPoint 4 B).app (op ⦋0⦌) Z) (Q.obj ⟨X, hX⟩)) :
    symmMonoidalFun.IsInvertibleTheory Z := by
  have := hθ.1.1
  have h := isInvertibleObj_obj Q (isInvertibleObject_of_isBrFus hS hX
    (((isInvertibleObject_iff_hasTrivialMugerCenter_proved k C).2 X I hI).2
      (DefectTQFT.Walls.hasTrivialMugerCenter_of_isModular hθ)))
  exact isInvertibleTheory_of_isInvertibleObj_evalPoint (by norm_num) hB Z
    ((CobordismProgram.isInvertibleObj_congr (hB.2 (1 : ℕ)).1 hZ).2 h)

variable (k) in
/-- `BrFus` exists and has models that are strict at the unit. In every model, for every
presentation, a modular category is a fully dualizable object and the value at the point of a framed
field theory, and every such theory is invertible. -/
theorem exists_framedTheory_and_forall_isInvertibleTheory :
    (∃ S : PrTensor.SubBrTens k, S.IsBrFus) ∧
      ∀ S : PrTensor.SubBrTens k, S.IsBrFus →
        (∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4, IsSymmetricMonoidalComplete B ∧
          ∃ Q : PrTensor.BrTensPresentation S B,
            PrTensor.BrTensPresentation.IsStrictAtUnit Q) ∧
        ∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4, IsSymmetricMonoidalComplete B →
          ∀ (C : Type 1) [Category.{0} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
            [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C), TensorCat.IsModular k θ →
          (∃ (X : PrTensor.BrTensCat k) (I : C ⥤ X.carrier) (_ : I.Braided) (_ : I.Additive)
            (_ : I.Linear k), PrTensor.IsIndCompletion I) ∧
          ∀ (X : PrTensor.BrTensCat k) (I : C ⥤ X.carrier) [I.Braided] [I.Additive]
            [I.Linear k], PrTensor.IsIndCompletion I →
          ∃ hX : S.obj X, ∀ R : PrTensor.BrTensPresentation S B,
            IsFullyDualizable B (R.obj ⟨X, hX⟩) ∧
              (∃ Z : (symmMonoidalFun (HigherBord.PBordFrGamma 4 4) B).Obj,
                IsEquivalentObj (B.obj (1 : ℕ))
                  ((HigherBord.PBordFrGamma.evalPoint 4 B).app (op ⦋0⦌) Z) (R.obj ⟨X, hX⟩)) ∧
              ∀ Z : (symmMonoidalFun (HigherBord.PBordFrGamma 4 4) B).Obj,
                IsEquivalentObj (B.obj (1 : ℕ))
                    ((HigherBord.PBordFrGamma.evalPoint 4 B).app (op ⦋0⦌) Z) (R.obj ⟨X, hX⟩) →
                  symmMonoidalFun.IsInvertibleTheory Z := by
  refine ⟨Closure.exists_isBrFus k, fun S hS => ⟨CraneYetter.exists_model S hS,
    fun B hB C _ _ _ _ _ _ θ hθ => ?_⟩⟩
  have := hθ.1.1
  refine ⟨Invertible.exists_indCompletion k C, fun X I _ _ _ hI =>
    ⟨CraneYetter.obj_of_isIndCompletion hS X I hI, fun R => ⟨?_, ?_,
      isInvertibleTheory_of_isModular hθ hI hS _ hB R⟩⟩⟩
  · obtain ⟨-, -, h⟩ :=
      PrTensor.exists_adjunction_of_preservesCompactObjects_and_exists_brFus_hasDuals_proved k
    exact ⟨B, 𝟙 B, R.obj _, hB.1, (h S hS).2 B hB ⟨R⟩,
      (isEquivalentObj_iff_of_isCompleteNFoldSegal (hB.2 (1 : ℕ)) _ _).2 rfl⟩
  · obtain ⟨_, Z, hZ, -⟩ := CraneYetter.exists_framedTheory hS hB R X I hI
    exact ⟨Z, hZ⟩

end FurtherProofs
