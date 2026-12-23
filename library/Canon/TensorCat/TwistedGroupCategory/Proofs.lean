/-
The gauge theory of a finite group in dimension three, as a fully extended field theory: proof.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.TwistedReduction
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.TwistedStep
import Canon.TensorCat.TwistedGroupCategory.Statements

/-!
# The twisted gauge theory of a finite group in dimension three: proof

* `TensorCat.exists_oriented_fieldTheory_twistedGroupCategory_proved`: the proof.
-/

namespace TensorCat

open CategoryTheory Simplicial Opposite HigherCat

/-- For every level, the twisted group category is the value at the point of an oriented field
theory in every presentation of the 3-category of finite tensor categories over `ℂ`.

Route: Freed, Hopkins, Lurie and Teleman sketch three constructions and prove none. We follow
their third, through the cobordism hypothesis (`HigherBord.cobordism_hypothesis_framed_proved`).
Full dualizability: the category is separable
(`FusionFieldTheory.Dualizable.isSplitSeparable_finTensorCat_vecG`), so it lies in a part of the
target with duals (`FusionFieldTheory.exists_separableTarget_twisted`). The fixed point of the
rotation group, which the source names and does not construct, is
`FusionFieldTheory.hasRotationFixedPoint_twisted`. The passage from it to oriented theories is
`FusionFieldTheory.exists_orientedTheory_of_exists_fixedPoint`, used by
`FusionFieldTheory.twistedGaugeTheory_clauses` at the `Vec_G^ω` of a level. Departures: the other
two constructions are not used, and the target is any presentation of the 3-category, of which one
exists by `TensorCat.TCPresentation.exists_presentation`. -/
theorem exists_oriented_fieldTheory_twistedGroupCategory_proved (G : Type) [Group G] [Finite G]
    (τ : groupCohomology.HermitianLineCocycle G) :
    (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
        IsSymmetricMonoidal A ∧ (∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) ∧
          Nonempty (TCPresentation ℂ A)) ∧
      (∃ (X Q : Type) (_ : TopologicalSpace X) (_ : T2Space X)
          (_ : Topology.CWComplex (Set.univ : Set X)) (_ : TopologicalSpace Q)
          (_ : MulAction (Matrix.rotationGroup 3) Q)
          (_ : ContinuousSMul (Matrix.rotationGroup 3) Q)
          (E : X → Type) (_ : ∀ x, NormedAddCommGroup (E x)) (_ : ∀ x, InnerProductSpace ℝ (E x))
          (_ : TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E))
          (_ : FiberBundle (EuclideanSpace ℝ (Fin 3)) E)
          (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E)
          (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E)
          (pr : Q → X) (φ : Q → (Bundle.orthonormalFrameBundle 3 E).TotalSpace),
          Bundle.IsClassifyingReduction
            (Matrix.rotationGroup.inclusion 3 :
              Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ) ∧
      ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsSymmetricMonoidal A →
        (∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) → ∀ P : TCPresentation ℂ A,
        ∀ {X Q : Type} [TopologicalSpace X] [T2Space X]
          [Topology.CWComplex (Set.univ : Set X)] [TopologicalSpace Q]
          [MulAction (Matrix.rotationGroup 3) Q] [ContinuousSMul (Matrix.rotationGroup 3) Q]
          (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
          [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
          [FiberBundle (EuclideanSpace ℝ (Fin 3)) E]
          [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
          [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
          (pr : Q → X) (φ : Q → (Bundle.orthonormalFrameBundle 3 E).TotalSpace),
          Bundle.IsClassifyingReduction
              (Matrix.rotationGroup.inclusion 3 :
                Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ →
            ∃ Z : (symmMonoidalFun
                (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) A).Obj,
              ∀ q : Q,
                IsEquivalentObj (A.obj (1 : ℕ))
                  ((HigherBord.PBordStrGamma.evalPoint
                    ((Bundle.orthonormalFrameBundle 3 E).proj (φ q)) (φ q).snd A).app
                    (op ⦋0⦌) Z)
                  (P.obj (twistedGroupCategory τ)) :=
  FusionFieldTheory.twistedGaugeTheory_clauses
    (fun ω A hA P => FusionFieldTheory.hasRotationFixedPoint_twisted hA P ω) τ

end TensorCat
