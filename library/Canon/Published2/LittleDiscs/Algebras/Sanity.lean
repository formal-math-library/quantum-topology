import Canon.Published2.LittleCubes.Reversal.Sanity
import Canon.Published2.LittleDiscs.Algebras
import Canon.Published2.LittleDiscs.Operad.Sanity

/-!
# Tests for the action of the isometries on the algebras over the little discs

* The isometries act from the right, by composition with their action on the operad.
* The identity of the operad is an algebra in it, whose image is the map of the isometry.
* On the line the reflection sends the algebra of a monoid to that of the opposite monoid.
-/

namespace Published2.LittleDiscsAlgebrasSanity

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat Published2.LittleDiscs

universe u

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ ψ : E ≃ₗᵢ[ℝ] E)
  {P : SSet.{u}} (q : P ⟶ NFin.{u})

theorem rotateAlgebras_ι :
    rotateAlgebras φ q ≫ (operadAlgebras (operad.liftProj 1 (continuous_one_apply E)) q).ι =
      (operadAlgebras (operad.liftProj 1 (continuous_one_apply E)) q).ι ≫
        (MonoidalClosed.pre (SSet.uliftFunctor.map (rotateOperad φ))).app P :=
  rfl

theorem rotateAlgebras_one : rotateAlgebras (1 : E ≃ₗᵢ[ℝ] E) q = 𝟙 _ := by
  rw [← cancel_mono (operadAlgebras (operad.liftProj 1 (continuous_one_apply E)) q).ι,
    rotateAlgebras_ι, rotateOperad_one, CategoryTheory.Functor.map_id]
  exact (congrArg (fun α => (operadAlgebras (operad.liftProj 1 (continuous_one_apply E)) q).ι ≫
    α.app P) (MonoidalClosed.pre_id _)).trans ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The isometries act from the right. -/
theorem rotateAlgebras_comp :
    rotateAlgebras φ q ≫ rotateAlgebras ψ q = rotateAlgebras (φ * ψ) q := by
  rw [← cancel_mono (operadAlgebras (operad.liftProj 1 (continuous_one_apply E)) q).ι,
    Category.assoc, rotateAlgebras_ι, rotateAlgebras_ι, ← rotateOperad_comp,
    CategoryTheory.Functor.map_comp]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (rotateAlgebras_ι φ q)).trans
    ((Category.assoc _ _ _).trans ?_))
  exact congrArg (fun α => (operadAlgebras (operad.liftProj 1 (continuous_one_apply E)) q).ι ≫
    α.app P) (MonoidalClosed.pre_map _ _).symm

/-- The value of the image of an algebra on an operation is its value on the operation moved by the
isometry. -/
theorem rotateAlgebras_edge
    (A : (InfinityCat.operadAlgebras (operad.liftProj 1 (continuous_one_apply E)) q :
      SSet.{u}) _⦋0⦌)
    {m n : ℕ} (c : Operation E Unit (Fin m) (Fin n)) :
    ((homVertexEquiv _ _).symm ((rotateAlgebras φ q).app _ A).1).app (op ⦋1⦌)
        (ULift.up (operad.edge 1 (continuous_one_apply E) c)) =
      ((homVertexEquiv _ _).symm A.1).app _
        (ULift.up (operad.edge 1 (continuous_one_apply E) (c.rotate φ))) :=
  congrArg (fun e => ((homVertexEquiv _ _).symm A.1).app (op ⦋1⦌) (ULift.up e))
    (LittleDiscsOperadSanity.rotateOperad_edge φ c)

/-- The identity of the ∞-operad of little discs is an algebra in it; its image is the map of
operads of the isometry. -/
theorem rotateAlgebras_id :
    (homVertexEquiv _ _).symm
      ((rotateAlgebras φ (operad.liftProj.{u} 1 (continuous_one_apply E))).app (op ⦋0⦌)
        ⟨homVertexEquiv _ _ (𝟙 _), (homVertexEquiv_mem_operadAlgebras_iff _ _ _).2
          ⟨Category.id_comp _, fun _ h => h⟩⟩).1 = SSet.uliftFunctor.map (rotateOperad φ) :=
  rfl

/-! ### Dimension one -/

/-- The little discs of the line are the little cubes of dimension one, by a map of ∞-operads. -/
theorem isOperadMap_line : IsOperadMap (operad.liftProj.{u} 1 (continuous_one_apply ℝ))
    (LittleCubesOperad.liftProj.{u} 1) (SSet.uliftFunctor.map operadIso.hom) := by
  refine isOperadMap_of_iso (SSet.uliftFunctor.mapIso operadIso) ?_
  ext d x
  exact congrArg (fun g : operad 1 (continuous_one_apply ℝ) ⟶ NFin => (g.app d x.down ⋙
    LittleCubesOperad.liftFinPtd : ComposableArrows FinPtd.{u} _)) operadIso_hom_proj

/-- On the line the reflection acts on the algebras over little discs as on those over little cubes.
-/
theorem restrictAlgebras_line :
    restrictAlgebras isOperadMap_line q ≫ rotateAlgebras (LinearIsometryEquiv.neg ℝ) q =
      LittleCubes.conjAlgebras (-1) 1 q ≫ restrictAlgebras isOperadMap_line q := by
  have h : SSet.uliftFunctor.{u, 0}.map (rotateOperad (LinearIsometryEquiv.neg ℝ)) ≫
      SSet.uliftFunctor.map operadIso.hom = SSet.uliftFunctor.map operadIso.hom ≫
        SSet.uliftFunctor.map (LittleCubes.conjOperad (-1) 1) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, rotateOperad_neg]
  have h' := (MonoidalClosed.pre_map _ _).symm.trans
    ((congrArg MonoidalClosed.pre h).trans (MonoidalClosed.pre_map _ _))
  rw [← cancel_mono (operadAlgebras (operad.liftProj 1 (continuous_one_apply ℝ)) q).ι]
  exact congrArg (fun α => (operadAlgebras (LittleCubesOperad.liftProj 1) q).ι ≫ α.app P) h'

/-- On the line the reflection sends the algebra of a monoid in sets to that of the opposite monoid.
-/
theorem rotateAlgebras_monoid {M : Type} (m m' : Monoid M) (h : ∀ a b : M, m'.mul a b = m.mul b a) :
    (rotateAlgebras (LinearIsometryEquiv.neg ℝ) TypeProd.proj).app (op ⦋0⦌)
        ((restrictAlgebras isOperadMap_line TypeProd.proj).app _
          ⟨_, @LittleCubesAlgebrasSanity.monoid_mem M m⟩) =
      (restrictAlgebras isOperadMap_line TypeProd.proj).app _
        ⟨_, @LittleCubesAlgebrasSanity.monoid_mem M m'⟩ := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (restrictAlgebras_line TypeProd.proj)
    (op ⦋0⦌)) _).trans ?_
  exact congrArg ((restrictAlgebras isOperadMap_line TypeProd.proj).app _)
    (LittleCubesReversalSanity.conjAlgebras_monoid m m' h)

end Published2.LittleDiscsAlgebrasSanity
