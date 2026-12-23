import Canon.PrTensor.Presentation.Proofs.Model.CellCollage
import Canon.PrTensor.Presentation.Proofs.Model.CodeComposition
import Canon.PrTensor.Presentation.Proofs.Model.LevelStringOps
import Canon.PrTensor.Presentation.Proofs.Model.UnitEquivalence

/-!
# Composites of morphisms of edge collages

Cocontinuous bimodule functors give morphisms of edge collages, and this respects composition up to
icons which are identities at the two vertices and are natural. Such icons extend
to the level diagrams of the collages.

## Main definitions

* `BraidedDualizability.TensModel.TensorCatBimodule.collageMapComp`: the comparison of composites.
* `BraidedDualizability.TensModel.LevelHom.ofCollageHomComp`: its extension to level diagrams.
-/

noncomputable section

open CategoryTheory Simplicial
open Canon

namespace BraidedDualizability.TensModel

universe u

namespace CollageHom

variable {k : Type u} [Field k] {P : Type} [Preorder P] {B B' : Collage k P}

/-- The cells of the icon of an equality of morphisms. -/
theorem eqToHom_component {F G : CollageHom B B'} (p : F = G) (i j : P) (h : i ≤ j) :
    (eqToHom p).app i j h = eqToHom (congrArg (fun K : CollageHom B B' ↦ K.app i j h) p) := by
  subst p
  rfl

end CollageHom

namespace TensorCatBimodule

variable {k : Type u} [Field k] {S T : Canon.TensorCat.{u, u, u + 1} k}
  (M N R : Canon.TensorCatBimodule S T)

/-- The morphism of edges of a composite is the composite of theirs, up to an icon. -/
def collageMapComp (F : BimHom k S.carrier T.carrier M.carrier N.carrier)
    (G : BimHom k S.carrier T.carrier N.carrier R.carrier) :
    ((collageMap M N).obj F).comp ((collageMap N R).obj G) ≅ (collageMap M R).obj (F.comp G) :=
  eqToIso (Collage.edgeMap_comp ((codeMap M N).obj F) ((codeMap N R).obj G)).symm ≪≫
    (Collage.edgeFunctor (TensorCat.code S) (TensorCat.code T) (code M) (code R)).mapIso
      (codeMapComp M N R F G)

variable {M N R}

theorem collageMapComp_app (F : BimHom k S.carrier T.carrier M.carrier N.carrier)
    (G : BimHom k S.carrier T.carrier N.carrier R.carrier) (i j : Fin (1 + 1))
    (h : i ≤ j) :
    (collageMapComp M N R F G).hom.app i j h =
      eqToHom (congrArg (fun K : CollageHom (collage M) (collage R) ↦ K.app i j h)
        (Collage.edgeMap_comp ((codeMap M N).obj F) ((codeMap N R).obj G)).symm) ≫
        (Collage.edgeIcon (codeMapComp M N R F G).hom).app i j h := by
  exact congrArg (· ≫ (Collage.edgeIcon (codeMapComp M N R F G).hom).app i j h)
    (CollageHom.eqToHom_component
      (Collage.edgeMap_comp ((codeMap M N).obj F) ((codeMap N R).obj G)).symm i j h)

/-- At the first end the comparison of composites is the identity. -/
theorem collageMapComp_source (F : BimHom k S.carrier T.carrier M.carrier N.carrier)
    (G : BimHom k S.carrier T.carrier N.carrier R.carrier) :
    (collageMapComp M N R F G).hom.app 0 0 le_rfl = 𝟙 _ := by
  rw [collageMapComp_app]
  exact Category.comp_id _

/-- At the second end the comparison of composites is the identity. -/
theorem collageMapComp_target (F : BimHom k S.carrier T.carrier M.carrier N.carrier)
    (G : BimHom k S.carrier T.carrier N.carrier R.carrier) :
    (collageMapComp M N R F G).hom.app 1 1 le_rfl = 𝟙 _ := by
  rw [collageMapComp_app]
  exact Category.comp_id _

/-- On the edge the comparison of composites is that of the codes. -/
theorem collageMapComp_edge (F : BimHom k S.carrier T.carrier M.carrier N.carrier)
    (G : BimHom k S.carrier T.carrier N.carrier R.carrier) :
    (collageMapComp M N R F G).hom.app 0 1 (Fin.zero_le _) =
      (codeMapComp M N R F G).hom.hom.toNatTrans := by
  rw [collageMapComp_app]
  exact Category.id_comp _

/-- The comparisons of composites are natural. -/
theorem collageMapComp_naturality
    {F F' : BimHom k S.carrier T.carrier M.carrier N.carrier}
    {G G' : BimHom k S.carrier T.carrier N.carrier R.carrier} (η : F ⟶ F') (θ : G ⟶ G')
    (ζ : F.comp G ⟶ F'.comp G')
    (hζ : ∀ m : M.carrier, ζ.hom.toNatTrans.app m =
      G.obj.toFunctor.map (η.hom.toNatTrans.app m) ≫
        θ.hom.toNatTrans.app (F'.obj.toFunctor.obj m)) :
    (collageMapComp M N R F G).hom ≫ (collageMap M R).map ζ =
      CollageHom.hcomp ((collageMap M N).map η) ((collageMap N R).map θ) ≫
        (collageMapComp M N R F' G').hom := by
  refine CollageHom.hom_ext fun i j h ↦ ?_
  change (collageMapComp M N R F G).hom.app i j h ≫ _ = _ ≫ _
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · erw [collageMapComp_source, collageMapComp_source]
    ext X
    exact (Category.comp_id _).trans
      ((Category.comp_id _).trans (Category.id_comp _)).symm
  · erw [collageMapComp_edge, collageMapComp_edge]
    ext X
    exact codeMapComp_naturality M N R η θ ζ hζ X
  · erw [collageMapComp_target, collageMapComp_target]
    ext X
    exact (Category.comp_id _).trans
      ((Category.comp_id _).trans (Category.id_comp _)).symm

end TensorCatBimodule

namespace LevelHom

open UnitVect

variable {k : Type u} [Field k] {P : Type} [Preorder P] {B₀ B₁ B₂ : Collage k P}
  {f : CollageHom B₀ B₁} {g : CollageHom B₁ B₂} {h : CollageHom B₀ B₂}

/-- An icon from a composite of morphisms of collages, on the extensions. -/
def ofCollageHomComp (a : f.comp g ≅ h) :
    (ofCollageHom f).comp (ofCollageHom g) ≅ ofCollageHom h :=
  eqToIso (ofCollageHom_comp f g).symm ≪≫ ofCollageHomFunctor.mapIso a

theorem eqToHom_app {L L' : LevelData k 1 P} {F G : LevelHom L L'} (p : F = G)
    (S : Fin 1 → Bool) :
    (eqToHom p).app S = eqToHom (congrArg (fun K : LevelHom L L' ↦ K.hom S) p) := by
  subst p
  rfl

/-- The components of an extended comparison of composites. -/
theorem ofCollageHomComp_app (a : f.comp g ≅ h) (S : Fin 1 → Bool) :
    (ofCollageHomComp a).hom.app S =
      eqToHom (congrArg (fun K : LevelHom (LevelData.ofCollage B₀) (LevelData.ofCollage B₂) ↦
        K.hom S) (ofCollageHom_comp f g).symm) ≫ colourIcon a.hom (S 0) :=
  congrArg (· ≫ colourIcon a.hom (S 0)) (eqToHom_app (ofCollageHom_comp f g).symm S)

/-- Over the colour, an extended comparison of composites is the comparison. -/
theorem colourCell_true (a : f.comp g ⟶ h)
    (p : (colourHom f true).comp (colourHom g true) = colourHom (f.comp g) true) {i j : P}
    (e : i ≤ j) (X : B₀.Cell i j e) :
    ((eqToHom p ≫ colourIcon a true).app i j e).app X = (a.app i j e).app X := by
  change ((eqToHom p).app i j e ≫ a.app i j e).app X = _
  rw [CollageHom.eqToHom_component]
  exact Category.id_comp _

/-- Over the other colour, an extended comparison of composites is the identity. -/
theorem colourCell_false (a : f.comp g ⟶ h)
    (p : (colourHom f false).comp (colourHom g false) = colourHom (f.comp g) false) {i j : P}
    (e : i ≤ j) (X : (trivialCollage k P).Cell i j e) :
    ((eqToHom p ≫ colourIcon a false).app i j e).app X = 𝟙 X := by
  change ((eqToHom p).app i j e ≫ 𝟙 _).app X = _
  rw [CollageHom.eqToHom_component]
  exact Category.id_comp _

/-- Compatible comparisons of composites of collages extend to compatible ones. -/
theorem ofCollageHomComp_naturality {f' : CollageHom B₀ B₁} {g' : CollageHom B₁ B₂}
    {h' : CollageHom B₀ B₂} (a : f.comp g ≅ h) (a' : f'.comp g' ≅ h') {η : f ⟶ f'} {θ : g ⟶ g'}
    {ζ : h ⟶ h'} (w : a.hom ≫ ζ = CollageHom.hcomp η θ ≫ a'.hom) :
    (ofCollageHomComp a).hom ≫ ofCollageHomFunctor.map ζ =
      LevelHom.hcomp (ofCollageHomFunctor.map η) (ofCollageHomFunctor.map θ) ≫
        (ofCollageHomComp a').hom := by
  refine LevelHom.hom_ext_cell fun S i j e X ↦ ?_
  change (((ofCollageHomComp a).hom.app S ≫ colourIcon ζ (S 0)).app i j e).app X =
    ((CollageHom.hcomp (colourIcon η (S 0)) (colourIcon θ (S 0)) ≫
      (ofCollageHomComp a').hom.app S).app i j e).app X
  rw [ofCollageHomComp_app, ofCollageHomComp_app]
  have key : ∀ (b : Bool) (p : (colourHom f b).comp (colourHom g b) = colourHom (f.comp g) b)
      (p' : (colourHom f' b).comp (colourHom g' b) = colourHom (f'.comp g') b)
      (X : (colourCollage B₀ b).Cell i j e),
      (((eqToHom p ≫ colourIcon a.hom b) ≫ colourIcon ζ b).app i j e).app X =
        ((CollageHom.hcomp (colourIcon η b) (colourIcon θ b) ≫
          eqToHom p' ≫ colourIcon a'.hom b).app i j e).app X := by
    intro b p p' X
    cases b
    · refine Eq.trans (congrArg (· ≫ 𝟙 X) (colourCell_false a.hom p e X)) ?_
      refine Eq.symm (Eq.trans (congrArg (((CollageHom.hcomp (colourIcon η false)
        (colourIcon θ false)).app i j e).app X ≫ ·) (colourCell_false a'.hom p' e X)) ?_)
      exact congrArg (· ≫ 𝟙 X) (Category.id_comp _)
    · refine Eq.trans (congrArg (· ≫ (ζ.app i j e).app X) (colourCell_true a.hom p e X)) ?_
      refine Eq.trans ?_ (congrArg (((CollageHom.hcomp η θ).app i j e).app X ≫ ·)
        (colourCell_true a'.hom p' e X)).symm
      exact congrArg (fun u : f.comp g ⟶ h' ↦ (u.app i j e).app X) w
  exact key (S 0) _ _ X

/-- An extended comparison has identity cells where the comparison has. -/
theorem heq_cellApp_ofCollageHomComp (a : f.comp g ≅ h) {i j : P} (e : i ≤ j)
    (w : ∀ X, HEq ((a.hom.app i j e).app X) (𝟙 (((f.comp g).app i j e).obj X)))
    (S : Fin 1 → Bool) (X : ((LevelData.ofCollage B₀).collage S).Cell i j e) :
    HEq (LevelHom.Icon.cellApp (ofCollageHomComp a).hom S e X)
      (𝟙 (((((ofCollageHom f).comp (ofCollageHom g)).hom S).app i j e).obj X)) := by
  unfold LevelHom.Icon.cellApp
  rw [ofCollageHomComp_app]
  have key : ∀ (b : Bool) (p : (colourHom f b).comp (colourHom g b) = colourHom (f.comp g) b)
      (X : (colourCollage B₀ b).Cell i j e),
      HEq (((eqToHom p ≫ colourIcon a.hom b).app i j e).app X)
        (𝟙 ((((colourHom f b).comp (colourHom g b)).app i j e).obj X)) := by
    intro b p X
    cases b
    · exact heq_of_eq (colourCell_false a.hom p e X)
    · exact (heq_of_eq (colourCell_true a.hom p e X)).trans (w X)
  exact key (S 0) _ X

end LevelHom

end BraidedDualizability.TensModel

end
