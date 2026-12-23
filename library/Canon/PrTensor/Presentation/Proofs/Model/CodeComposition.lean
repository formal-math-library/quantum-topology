import Canon.PrTensor.Presentation.Proofs.Model.BimoduleCode

/-!
# Composition of coded bimodule functors

Decoding after encoding is the identity, so moving cocontinuous bimodule functors to codes respects
composition up to an isomorphism, which is natural in both functors.

## Main definitions

* `BraidedDualizability.TensModel.conjugateCompIso`: composites of conjugates.
* `BraidedDualizability.TensModel.TensorCatBimodule.codeMapComp`: composites of coded functors.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear
open Canon

namespace BraidedDualizability.TensModel

universe u v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

section Cancel

variable {k : Type u} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M' : Type u₃} [Category.{v₃} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction C M'] [MonoidalRightAction D M'] [BimoduleCategory k C D M']
  {M : Type u₄} [Category.{v₄} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₅} [Category.{v₅} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory k C D N]
  {N' : Type u₆} [Category.{v₆} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction C N'] [MonoidalRightAction D N'] [BimoduleCategory k C D N']
  {R : Type u₇} [Category.{v₇} R] [Preadditive R] [Linear k R]
  [MonoidalLeftAction C R] [MonoidalRightAction D R] [BimoduleCategory k C D R]
  {R' : Type u₈} [Category.{v₈} R'] [Preadditive R'] [Linear k R']
  [MonoidalLeftAction C R'] [MonoidalRightAction D R'] [BimoduleCategory k C D R']

/-- Conjugates compose by cancelling the functors that meet. -/
def conjugateCompIso (P : BimoduleFunctor k C D M' M)
    (E : BimoduleFunctor k C D N N') (E' : BimoduleFunctor k C D N' N)
    (Q : BimoduleFunctor k C D R R') (ε : E.comp E' ≅ BimoduleFunctor.id k C D N)
    (F : BimoduleFunctor k C D M N) (G : BimoduleFunctor k C D N R) :
    ((conjugate P E).obj F).comp ((conjugate E' Q).obj G) ≅
      (conjugate P Q).obj (F.comp G) :=
  BimoduleFunctor.isoOfNatIso
    (NatIso.ofComponents
      (fun x ↦ Q.toFunctor.mapIso (G.toFunctor.mapIso
        { hom := ε.hom.toNatTrans.app (F.toFunctor.obj (P.toFunctor.obj x))
          inv := ε.inv.toNatTrans.app (F.toFunctor.obj (P.toFunctor.obj x))
          hom_inv_id := congrArg (fun η : E.comp E' ⟶ E.comp E' ↦
            η.toNatTrans.app (F.toFunctor.obj (P.toFunctor.obj x))) ε.hom_inv_id
          inv_hom_id := congrArg
            (fun η : BimoduleFunctor.id k C D N ⟶ BimoduleFunctor.id k C D N ↦
              η.toNatTrans.app (F.toFunctor.obj (P.toFunctor.obj x))) ε.inv_hom_id }))
      fun {x y} f ↦ by
        change Q.toFunctor.map (G.toFunctor.map (E'.toFunctor.map (E.toFunctor.map
            (F.toFunctor.map (P.toFunctor.map f))))) ≫ Q.toFunctor.map (G.toFunctor.map _) =
          Q.toFunctor.map (G.toFunctor.map _) ≫
            Q.toFunctor.map (G.toFunctor.map (F.toFunctor.map (P.toFunctor.map f)))
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg Q.toFunctor.map ((G.toFunctor.map_comp _ _).symm.trans
          ((congrArg G.toFunctor.map (ε.hom.toNatTrans.naturality
            (F.toFunctor.map (P.toFunctor.map f)))).trans (G.toFunctor.map_comp _ _))))
    (fun c x ↦ by
      let e (y : N) : E'.toFunctor.obj (E.toFunctor.obj y) ⟶ y := ε.hom.toNatTrans.app y
      have hn {y y' : N} (f : y ⟶ y') :
          E'.toFunctor.map (E.toFunctor.map f) ≫ e y' = e y ≫ f :=
        ε.hom.toNatTrans.naturality f
      have hε (y : N) : μₗ E'.toFunctor c (E.toFunctor.obj y) ≫
          E'.toFunctor.map (μₗ E.toFunctor c y) ≫ e (c ⊙ₗ y) = c ⊴ₗ e y :=
        (Category.assoc _ _ _).symm.trans ((ε.hom.left_comm c y).trans (Category.comp_id _))
      change (((μₗ Q.toFunctor c _ ≫ Q.toFunctor.map
              (μₗ G.toFunctor c _ ≫ G.toFunctor.map (μₗ E'.toFunctor c _))) ≫
            Q.toFunctor.map (G.toFunctor.map (E'.toFunctor.map
              (μₗ E.toFunctor c _ ≫ E.toFunctor.map
                (μₗ F.toFunctor c _ ≫ F.toFunctor.map (μₗ P.toFunctor c x))))))) ≫
          Q.toFunctor.map (G.toFunctor.map (e (F.toFunctor.obj (P.toFunctor.obj (c ⊙ₗ x))))) =
        c ⊴ₗ Q.toFunctor.map (G.toFunctor.map (e (F.toFunctor.obj (P.toFunctor.obj x)))) ≫
          μₗ Q.toFunctor c _ ≫ Q.toFunctor.map
            ((μₗ G.toFunctor c _ ≫ G.toFunctor.map (μₗ F.toFunctor c _)) ≫
              G.toFunctor.map (F.toFunctor.map (μₗ P.toFunctor c x)))
      simp only [Category.assoc, Functor.map_comp, μₗ_naturality_right_assoc]
      simp only [← Functor.map_comp]
      rw [μₗ_naturality_right_assoc]
      have key : μₗ E'.toFunctor c _ ≫ E'.toFunctor.map (μₗ E.toFunctor c _) ≫
          E'.toFunctor.map (E.toFunctor.map (μₗ F.toFunctor c (P.toFunctor.obj x))) ≫
            E'.toFunctor.map (E.toFunctor.map (F.toFunctor.map (μₗ P.toFunctor c x))) ≫ e _ =
          c ⊴ₗ e _ ≫ μₗ F.toFunctor c (P.toFunctor.obj x) ≫
            F.toFunctor.map (μₗ P.toFunctor c x) := by
        rw [hn, reassoc_of% hn, reassoc_of% hε]
      have key' := congrArg (fun g ↦ Q.toFunctor.map (G.toFunctor.map g)) key
      simp only [Functor.map_comp] at key' ⊢
      rw [key'])
    fun x d ↦ by
      let e (y : N) : E'.toFunctor.obj (E.toFunctor.obj y) ⟶ y := ε.hom.toNatTrans.app y
      have hn {y y' : N} (f : y ⟶ y') :
          E'.toFunctor.map (E.toFunctor.map f) ≫ e y' = e y ≫ f :=
        ε.hom.toNatTrans.naturality f
      have hε (y : N) : μᵣ E'.toFunctor (E.toFunctor.obj y) d ≫
          E'.toFunctor.map (μᵣ E.toFunctor y d) ≫ e (y ⊙ᵣ d) = e y ⊵ᵣ d :=
        (Category.assoc _ _ _).symm.trans ((ε.hom.right_comm y d).trans (Category.comp_id _))
      change (((μᵣ Q.toFunctor _ d ≫ Q.toFunctor.map
              (μᵣ G.toFunctor _ d ≫ G.toFunctor.map (μᵣ E'.toFunctor _ d))) ≫
            Q.toFunctor.map (G.toFunctor.map (E'.toFunctor.map
              (μᵣ E.toFunctor _ d ≫ E.toFunctor.map
                (μᵣ F.toFunctor _ d ≫ F.toFunctor.map (μᵣ P.toFunctor x d))))))) ≫
          Q.toFunctor.map (G.toFunctor.map (e (F.toFunctor.obj (P.toFunctor.obj (x ⊙ᵣ d))))) =
        Q.toFunctor.map (G.toFunctor.map (e (F.toFunctor.obj (P.toFunctor.obj x)))) ⊵ᵣ d ≫
          μᵣ Q.toFunctor _ d ≫ Q.toFunctor.map
            ((μᵣ G.toFunctor _ d ≫ G.toFunctor.map (μᵣ F.toFunctor _ d)) ≫
              G.toFunctor.map (F.toFunctor.map (μᵣ P.toFunctor x d)))
      simp only [Category.assoc, Functor.map_comp, μᵣ_naturality_left_assoc]
      simp only [← Functor.map_comp]
      rw [μᵣ_naturality_left_assoc]
      have key : μᵣ E'.toFunctor _ d ≫ E'.toFunctor.map (μᵣ E.toFunctor _ d) ≫
          E'.toFunctor.map (E.toFunctor.map (μᵣ F.toFunctor (P.toFunctor.obj x) d)) ≫
            E'.toFunctor.map (E.toFunctor.map (F.toFunctor.map (μᵣ P.toFunctor x d))) ≫ e _ =
          e _ ⊵ᵣ d ≫ μᵣ F.toFunctor (P.toFunctor.obj x) d ≫
            F.toFunctor.map (μᵣ P.toFunctor x d) := by
        rw [hn, reassoc_of% hn, reassoc_of% hε]
      have key' := congrArg (fun g ↦ Q.toFunctor.map (G.toFunctor.map g)) key
      simp only [Functor.map_comp] at key' ⊢
      rw [key']

end Cancel

namespace TensorCatBimodule

variable {k : Type u} [Field k] {S T : Canon.TensorCat.{u, u, u + 1} k}
  (M N R : Canon.TensorCatBimodule S T)

/-- Coding respects composition of cocontinuous bimodule functors, up to isomorphism. -/
def codeMapComp (F : BimHom k S.carrier T.carrier M.carrier N.carrier)
    (G : BimHom k S.carrier T.carrier N.carrier R.carrier) :
    ((codeMap M N).obj F).comp ((codeMap N R).obj G) ≅ (codeMap M R).obj (F.comp G) :=
  ObjectProperty.isoMk _ <| conjugateCompIso (decode M) (encode N) (decode N) (encode R)
    (encodeDecodeIso N)
    ((BimoduleFunctor.restrict (TensorCat.decode S) (TensorCat.decode T)
      ((TensorCat.isCocontinuousLinear_decode S).isRightExactLinear k)
      ((TensorCat.isCocontinuousLinear_decode T).isRightExactLinear k)).obj F.obj)
    ((BimoduleFunctor.restrict (TensorCat.decode S) (TensorCat.decode T)
      ((TensorCat.isCocontinuousLinear_decode S).isRightExactLinear k)
      ((TensorCat.isCocontinuousLinear_decode T).isRightExactLinear k)).obj G.obj)

theorem codeMapComp_hom_app (F : BimHom k S.carrier T.carrier M.carrier N.carrier)
    (G : BimHom k S.carrier T.carrier N.carrier R.carrier) (X : (code M).Obj) :
    (codeMapComp M N R F G).hom.hom.toNatTrans.app X = (encode R).toFunctor.map
      (G.obj.toFunctor.map ((encodeDecodeIso N).hom.toNatTrans.app
        (F.obj.toFunctor.obj ((decode M).toFunctor.obj X)))) :=
  rfl

/-- The isomorphisms for composites are natural in both functors. -/
theorem codeMapComp_naturality {F F' : BimHom k S.carrier T.carrier M.carrier N.carrier}
    {G G' : BimHom k S.carrier T.carrier N.carrier R.carrier} (η : F ⟶ F') (θ : G ⟶ G')
    (ζ : F.comp G ⟶ F'.comp G')
    (hζ : ∀ m : M.carrier, ζ.hom.toNatTrans.app m =
      G.obj.toFunctor.map (η.hom.toNatTrans.app m) ≫
        θ.hom.toNatTrans.app (F'.obj.toFunctor.obj m))
    (X : (code M).Obj) :
    (codeMapComp M N R F G).hom.hom.toNatTrans.app X ≫
        ((codeMap M R).map ζ).hom.toNatTrans.app X =
      (((codeMap N R).map θ).hom.toNatTrans.app (((codeMap M N).obj F).obj.toFunctor.obj X) ≫
          ((codeMap N R).obj G').obj.toFunctor.map
            (((codeMap M N).map η).hom.toNatTrans.app X)) ≫
        (codeMapComp M N R F' G').hom.hom.toNatTrans.app X := by
  rw [codeMapComp_hom_app, codeMapComp_hom_app]
  change _ ≫ (encode R).toFunctor.map (ζ.hom.toNatTrans.app ((decode M).toFunctor.obj X)) =
    ((encode R).toFunctor.map (θ.hom.toNatTrans.app _) ≫
      (encode R).toFunctor.map (G'.obj.toFunctor.map ((decode N).toFunctor.map
        ((encode N).toFunctor.map (η.hom.toNatTrans.app _))))) ≫ _
  have hn : (decode N).toFunctor.map ((encode N).toFunctor.map
        (η.hom.toNatTrans.app ((decode M).toFunctor.obj X))) ≫
          (encodeDecodeIso N).hom.toNatTrans.app _ =
      (encodeDecodeIso N).hom.toNatTrans.app _ ≫
        η.hom.toNatTrans.app ((decode M).toFunctor.obj X) :=
    (encodeDecodeIso N).hom.toNatTrans.naturality _
  have key : G.obj.toFunctor.map ((encodeDecodeIso N).hom.toNatTrans.app _) ≫
        G.obj.toFunctor.map (η.hom.toNatTrans.app ((decode M).toFunctor.obj X)) ≫
          θ.hom.toNatTrans.app _ =
      (θ.hom.toNatTrans.app _ ≫ G'.obj.toFunctor.map ((decode N).toFunctor.map
        ((encode N).toFunctor.map (η.hom.toNatTrans.app ((decode M).toFunctor.obj X))))) ≫
          G'.obj.toFunctor.map ((encodeDecodeIso N).hom.toNatTrans.app _) :=
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((G.obj.toFunctor.map_comp _ _).symm.trans
        (congrArg G.obj.toFunctor.map hn.symm))).trans
          (θ.hom.toNatTrans.naturality _))).trans
      ((congrArg (_ ≫ ·) (G'.obj.toFunctor.map_comp _ _)).trans (Category.assoc _ _ _).symm)
  rw [hζ]
  exact ((encode R).toFunctor.map_comp _ _).symm.trans
    ((congrArg (encode R).toFunctor.map key).trans (((encode R).toFunctor.map_comp _ _).trans
      (congrArg (· ≫ _) ((encode R).toFunctor.map_comp _ _))))

end TensorCatBimodule

end BraidedDualizability.TensModel

end
