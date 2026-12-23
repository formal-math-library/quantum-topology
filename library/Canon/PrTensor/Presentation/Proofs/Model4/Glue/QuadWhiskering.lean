import Canon.PrTensor.Presentation.Proofs.Model4.Glue.QuadPresentation

/-!
# Whiskering of presented bifunctors by presented functors

A presented bifunctor is composed with presented functors on both ends. Transformations of either
are whiskered componentwise, and the ways to bracket such composites agree up to transformations
presented by identities.

## Main results

* `BraidedDualizability.BrTensModel.QuadPresentation.IsPresented.precomp`,
  `BraidedDualizability.BrTensModel.QuadPresentation.IsPresented.precompMap`: whiskering before a
  presented bifunctor.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel.QuadPresentation

open Canon BraidedDualizability.TensModel

attribute [local instance] prodLeftAction prodRightAction

universe w v u u₁ u₁' u₂ u₂' u₃ u₃' u₄ u₅ u₆

variable {k : Type w} [CommRing k]
  {D : Type u₁} [Category.{v} D] [MonoidalCategory D]
  {D' : Type u₁'} [Category.{v} D'] [MonoidalCategory D']
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction D M]
  {M' : Type u₂'} [Category.{v} M'] [Preadditive M'] [Linear k M'] [MonoidalRightAction D' M']
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction D N]
  {N' : Type u₃'} [Category.{v} N'] [Preadditive N'] [Linear k N'] [MonoidalLeftAction D' N']
  {R : Type u} [Category.{v} R] [Preadditive R] [Linear k R]
  {R' : Type u} [Category.{v} R'] [Preadditive R'] [Linear k R']
  {C'' : Type u₄} [Category.{v} C''] [MonoidalCategory C'']
  {M'' : Type u₅} [Category.{v} M''] [Preadditive M''] [Linear k M'']
  [MonoidalRightAction C'' M'']
  {N'' : Type u₆} [Category.{v} N''] [Preadditive N''] [Linear k N'']
  [MonoidalLeftAction C'' N'']
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {B : BalancedFunctor k D M N R} {B' : BalancedFunctor k D' M' N' R'}
  {Φ : BalancedFunctor k C'' M'' N'' P}
  {D₁ : Type u₁} [Category.{v} D₁] [MonoidalCategory D₁]
  {D₁' : Type u₁'} [Category.{v} D₁'] [MonoidalCategory D₁']
  {X : Type u₂} [Category.{v} X] [Preadditive X] [Linear k X] [MonoidalRightAction D₁ X]
  {X' : Type u₂'} [Category.{v} X'] [Preadditive X'] [Linear k X'] [MonoidalRightAction D₁' X']
  {Y : Type u₃} [Category.{v} Y] [Preadditive Y] [Linear k Y] [MonoidalLeftAction D₁ Y]
  {Y' : Type u₃'} [Category.{v} Y'] [Preadditive Y'] [Linear k Y'] [MonoidalLeftAction D₁' Y']
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  {Q' : Type u} [Category.{v} Q'] [Preadditive Q'] [Linear k Q']
  {Ψ : BalancedFunctor k D₁ X Y Q} {Ψ' : BalancedFunctor k D₁' X' Y' Q'}

/-- Whiskering on the left by presented functors evaluates the components at their values. -/
theorem IsPresented.precomp {S T : QuadPresentation B B' Φ} {η : S.functor ⟶ T.functor}
    {a : ∀ m m', (S.fst.obj m).obj m' ⟶ (T.fst.obj m).obj m'}
    {b : ∀ n n', (S.snd.obj n).obj n' ⟶ (T.snd.obj n).obj n'}
    (h : IsPresented S T η a b) (F : PairPresentation Ψ B) (F' : PairPresentation Ψ' B') :
    IsPresented (S.precomp F F') (T.precomp F F')
      (Functor.whiskerLeft F.functor
        (Functor.whiskerRight η ((Functor.whiskeringLeft Q' R' P).obj F'.functor)))
      (fun x x' ↦ a (F.fst.obj x) (F'.fst.obj x'))
      fun y y' ↦ b (F.snd.obj y) (F'.snd.obj y') := fun x x' y y' ↦ by
  change (η.app _).app _ ≫ bimap T.functor (F.iso x y).hom (F'.iso x' y').hom ≫
      (T.iso _ _ _ _).hom =
    (bimap S.functor (F.iso x y).hom (F'.iso x' y').hom ≫ (S.iso _ _ _ _).hom) ≫ _
  simp only [bimap, Category.assoc]
  rw [← NatTrans.comp_app_assoc, ← η.naturality, NatTrans.comp_app_assoc]
  erw [← (η.app _).naturality_assoc, h]
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- Transformations of the presented functors before a presented bifunctor map the components by
its bifunctors of factors. -/
theorem IsPresented.precompMap (S : QuadPresentation B B' Φ) {F G : PairPresentation Ψ B}
    {F' G' : PairPresentation Ψ' B'} {η : F.functor ⟶ G.functor} {η' : F'.functor ⟶ G'.functor}
    {a : ∀ x, F.fst.obj x ⟶ G.fst.obj x} {b : ∀ y, F.snd.obj y ⟶ G.snd.obj y}
    {a' : ∀ x, F'.fst.obj x ⟶ G'.fst.obj x} {b' : ∀ y, F'.snd.obj y ⟶ G'.snd.obj y}
    (h : PairPresentation.IsPresented F G η a b)
    (h' : PairPresentation.IsPresented F' G' η' a' b') :
    IsPresented (S.precomp F F') (S.precomp G G')
      (Functor.whiskerRight η (S.functor ⋙ (Functor.whiskeringLeft Q' R' P).obj F'.functor) ≫
        Functor.whiskerLeft G.functor (Functor.whiskerLeft S.functor
          ((Functor.whiskeringLeft Q' R' P).map η')))
      (fun x x' ↦ bimap S.fst (a x) (a' x')) fun y y' ↦ bimap S.snd (b y) (b' y') :=
    fun x x' y y' ↦ by
  change bimap S.functor _ _ ≫ bimap S.functor (G.iso x y).hom (G'.iso x' y').hom ≫
      (S.iso _ _ _ _).hom =
    (bimap S.functor (F.iso x y).hom (F'.iso x' y').hom ≫ (S.iso _ _ _ _).hom) ≫ _
  rw [bimap_comp_assoc, h x y, h' x' y', ← bimap_comp_assoc]
  exact ((congrArg (_ ≫ ·) (S.iso_naturality _ _ _ _)).trans (Category.assoc _ _ _).symm)

section Post

variable {E : Type u₁} [Category.{v} E] [MonoidalCategory E]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalRightAction E L]
  {K : Type u₃} [Category.{v} K] [Preadditive K] [Linear k K] [MonoidalLeftAction E K]
  {O : Type u} [Category.{v} O] [Preadditive O] [Linear k O]
  {Θ : BalancedFunctor k E L K O}
  (S : QuadPresentation B B' Φ) (G : PairPresentation Φ Θ)
  (F : PairPresentation Ψ B) (F' : PairPresentation Ψ' B')

/-- Composition before and after commute, presented by identities. -/
theorem isPresented_precomp_postcomp :
    IsPresented ((S.precomp F F').postcomp G) ((S.postcomp G).precomp F F') (𝟙 _)
      (fun _ _ ↦ 𝟙 _) fun _ _ ↦ 𝟙 _ := fun x x' y y' ↦ by
  change 𝟙 _ ≫ bimap (S.postcomp G).functor _ _ ≫ G.functor.map _ ≫ (G.iso _ _).hom =
    (G.functor.map (bimap S.functor _ _ ≫ (S.iso _ _ _ _).hom) ≫ (G.iso _ _).hom) ≫ _
  erw [map_bimap]
  simp [postcomp, precomp]

variable {E₂ : Type u₁} [Category.{v} E₂] [MonoidalCategory E₂]
  {L₂ : Type u₂} [Category.{v} L₂] [Preadditive L₂] [Linear k L₂] [MonoidalRightAction E₂ L₂]
  {K₂ : Type u₃} [Category.{v} K₂] [Preadditive K₂] [Linear k K₂] [MonoidalLeftAction E₂ K₂]
  {O₂ : Type u} [Category.{v} O₂] [Preadditive O₂] [Linear k O₂]
  {Θ₂ : BalancedFunctor k E₂ L₂ K₂ O₂} (G₂ : PairPresentation Θ Θ₂)

/-- Following a bifunctor by two functors is following it by their composite. -/
theorem isPresented_postcomp_comp :
    IsPresented ((S.postcomp G).postcomp G₂) (S.postcomp (G.comp G₂)) (𝟙 _)
      (fun _ _ ↦ 𝟙 _) fun _ _ ↦ 𝟙 _ := fun m m' n n' ↦ by
  simp [postcomp, PairPresentation.comp]

/-- Following a bifunctor by a composite is following it by the two functors in turn. -/
theorem isPresented_comp_postcomp :
    IsPresented (S.postcomp (G.comp G₂)) ((S.postcomp G).postcomp G₂) (𝟙 _)
      (fun _ _ ↦ 𝟙 _) fun _ _ ↦ 𝟙 _ := fun m m' n n' ↦ by
  simp [postcomp, PairPresentation.comp]

/-- The identity after a bifunctor changes nothing. -/
theorem isPresented_postcomp_id (U : QuadPresentation B B' Θ) :
    IsPresented (U.postcomp (PairPresentation.id Θ)) U (𝟙 _)
      (fun _ _ ↦ 𝟙 _) fun _ _ ↦ 𝟙 _ := fun m m' n n' ↦ by
  simp [postcomp, PairPresentation.id]

/-- The identities before a bifunctor change nothing. -/
theorem isPresented_precomp_id :
    IsPresented (S.precomp (PairPresentation.id B) (PairPresentation.id B')) S (𝟙 _)
      (fun _ _ ↦ 𝟙 _) fun _ _ ↦ 𝟙 _ := fun m m' n n' ↦ by
  simp [precomp, PairPresentation.id, bimapIso]

variable {D₂ : Type u₁} [Category.{v} D₂] [MonoidalCategory D₂]
  {D₂' : Type u₁'} [Category.{v} D₂'] [MonoidalCategory D₂']
  {X₂ : Type u₂} [Category.{v} X₂] [Preadditive X₂] [Linear k X₂] [MonoidalRightAction D₂ X₂]
  {X₂' : Type u₂'} [Category.{v} X₂'] [Preadditive X₂'] [Linear k X₂']
  [MonoidalRightAction D₂' X₂']
  {Y₂ : Type u₃} [Category.{v} Y₂] [Preadditive Y₂] [Linear k Y₂] [MonoidalLeftAction D₂ Y₂]
  {Y₂' : Type u₃'} [Category.{v} Y₂'] [Preadditive Y₂'] [Linear k Y₂']
  [MonoidalLeftAction D₂' Y₂']
  {Q₂ : Type u} [Category.{v} Q₂] [Preadditive Q₂] [Linear k Q₂]
  {Q₂' : Type u} [Category.{v} Q₂'] [Preadditive Q₂'] [Linear k Q₂']
  {Ψ₂ : BalancedFunctor k D₂ X₂ Y₂ Q₂} {Ψ₂' : BalancedFunctor k D₂' X₂' Y₂' Q₂'}
  (H : PairPresentation Ψ₂ Ψ) (H' : PairPresentation Ψ₂' Ψ')

/-- Preceding a bifunctor by two pairs of functors is preceding it by their composites. -/
theorem isPresented_precomp_comp :
    IsPresented ((S.precomp F F').precomp H H') (S.precomp (H.comp F) (H'.comp F')) (𝟙 _)
      (fun _ _ ↦ 𝟙 _) fun _ _ ↦ 𝟙 _ := fun x x' y y' ↦ by
  simp [precomp, bimapIso, PairPresentation.comp, bimap_precomp, bimap_comp_assoc]

end Post

end BraidedDualizability.BrTensModel.QuadPresentation
