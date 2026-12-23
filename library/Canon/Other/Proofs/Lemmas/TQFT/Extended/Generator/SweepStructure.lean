import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.SweepWhisker
import Canon.Other.Proofs.TQFT.Extended.SymmetricMonoidal
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Zigzag

/-!
# Structure cells are sweeps

The squares, tensorators and coherence cells of disjoint union are sweeps, and so are the cells
built from them by composition, whiskering and tensor products.
-/

open CategoryTheory Bicategory

noncomputable section

namespace Canon

open SymmetricMonoidalBicategoryData

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X X' Y Y' Z Z' : BordismPoints ε}

namespace TwoCell

variable {f f' f'' : X ⟶ Y} {g g' : Y ⟶ Z}

instance isSweep_trans (e : f ≅ f') (e' : f' ≅ f'') [IsSweep e.hom] [IsSweep e'.hom] :
    IsSweep (e ≪≫ e').hom :=
  isSweep_comp e.hom e'.hom

instance isSweep_symm (e : f ≅ f') [IsSweep e.hom] : IsSweep e.symm.hom :=
  isSweep_inv e

instance isSweep_refl (f : X ⟶ Y) : IsSweep (Iso.refl f).hom := isSweep_id f

instance isSweep_eqToIso (h : f = f') : IsSweep (eqToIso h).hom := isSweep_eqToHom h

instance isSweep_shapeIso (h : MooreBordism.toSubmanifold f = MooreBordism.toSubmanifold f') :
    IsSweep (shapeIso h : f ≅ f').hom := isSweep_ofShapeEq h

instance isSweep_ofRelabelling (φ : MooreBordism.Relabelling f f')
    (hs : Set.EqOn φ.source.toFun _root_.id X.toSubmanifold.carrier)
    (ht : Set.EqOn φ.target.toFun _root_.id Y.toSubmanifold.carrier) :
    IsSweep (ofRelabelling φ hs ht).hom :=
  isSweep_ofDiffeo φ.toDiffeo (exists_fix φ hs ht)

instance isSweep_whiskerLeftIso (k : X ⟶ Y) (e : g ≅ g') [IsSweep e.hom] :
    IsSweep (whiskerLeftIso k e).hom :=
  isSweep_whiskerLeft k e.hom

instance isSweep_whiskerRightIso (e : f ≅ f') [IsSweep e.hom] (k : Y ⟶ Z) :
    IsSweep (whiskerRightIso e k).hom :=
  isSweep_whiskerRight e.hom k

instance isSweep_associator {W : BordismPoints ε} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) :
    IsSweep (α_ a b c).hom :=
  isSweep_eqToHom (MooreBordism.comp_assoc a b c)

instance isSweep_leftUnitor (a : X ⟶ Y) : IsSweep (λ_ a).hom :=
  isSweep_eqToHom (MooreBordism.id_comp a)

instance isSweep_rightUnitor (a : X ⟶ Y) : IsSweep (ρ_ a).hom :=
  isSweep_eqToHom (MooreBordism.comp_id a)

instance isSweep_trivialiseId (A : BordismPoints ε) (L : ℝ) (hL : 0 ≤ L) :
    IsSweep (BordismPoints.trivialiseId A L hL).hom := by
  exact isSweep_ofShapeEq _

instance isSweep_padFstIso (a : X ⟶ Y) (a' : X' ⟶ Y') :
    IsSweep (BordismPoints.padFstIso a a').hom :=
  isSweep_ofShapeEq _

instance isSweep_padSndIso (a : X ⟶ Y) (a' : X' ⟶ Y') :
    IsSweep (BordismPoints.padSndIso a a').hom :=
  isSweep_ofShapeEq _

instance isSweep_compDisjUnionIso (a : X ⟶ Y) (a' : X' ⟶ Y') (b : Y ⟶ Z) (b' : Y' ⟶ Z') :
    IsSweep (BordismPoints.compDisjUnionIso a a' b b').hom :=
  let p := BordismPoints.padFstIso a a'
  let p' := BordismPoints.padSndIso a a'
  let q := BordismPoints.padFstIso b b'
  let q' := BordismPoints.padSndIso b b'
  @isSweep_comp _ _ _ _ _ _ _ _ _
    (show IsSweep (BordismPoints.sumHom₂ (p.hom ▷ b ≫ _ ◁ q.hom) (p'.hom ▷ b' ≫ _ ◁ q'.hom)) from
      inferInstance)
    (show IsSweep (eqToHom (BordismPoints.disjUnion_comp_eq _ _ (BordismPoints.padFst b b')
        (BordismPoints.padSnd b b') (BordismPoints.length_pad a a')).symm ≫
      (BordismPoints.sumHom _ _ ◁ BordismPoints.sumHom₂ q.inv q'.inv ≫
      BordismPoints.sumHom₂ p.inv p'.inv ▷ BordismPoints.sumHom b b')) from inferInstance)

instance isSweep_squareIso {u : X ⟶ Y} {v : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (F : BordismPoints.SquareFrame u v a b) : IsSweep (BordismPoints.squareIso F).hom := by
  unfold BordismPoints.squareIso
  infer_instance

section Data

variable {A B C D A' B' C' : BordismPoints ε}

instance isSweep_tensorHom₂ {a a₁ : A ⟶ A'} {b b₁ : B ⟶ B'} (η : a ⟶ a₁) (θ : b ⟶ b₁) [IsSweep η]
    [IsSweep θ] : IsSweep (tensorHom₂ η θ) :=
  isSweep_sumHom₂ η θ

instance isSweep_tensorIso {a a₁ : A ⟶ A'} {b b₁ : B ⟶ B'} (η : a ≅ a₁) (θ : b ≅ b₁)
    [IsSweep η.hom] [IsSweep θ.hom] : IsSweep (tensorIso η θ).hom :=
  isSweep_sumHom₂ η.hom θ.hom

instance isSweep_tensorComp (a : A ⟶ B) (a' : A' ⟶ B') (b : B ⟶ C) (b' : B' ⟶ C') :
    IsSweep (tensorComp a a' b b').hom :=
  isSweep_inv (BordismPoints.compDisjUnionIso a a' b b')

instance isSweep_associatorNat (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') :
    IsSweep (associatorNat a b c).hom := by
  change IsSweep (BordismPoints.associatorSquare a b c).hom
  unfold BordismPoints.associatorSquare
  erw [BordismPoints.relabellingSquare_eq]
  exact isSweep_squareIso _

instance isSweep_leftUnitorNat (a : A ⟶ A') : IsSweep (leftUnitorNat a).hom := by
  change IsSweep (BordismPoints.leftUnitorSquare a).hom
  unfold BordismPoints.leftUnitorSquare
  erw [BordismPoints.relabellingSquare_eq]
  exact isSweep_squareIso _

instance isSweep_rightUnitorNat (a : A ⟶ A') : IsSweep (rightUnitorNat a).hom := by
  change IsSweep (BordismPoints.rightUnitorSquare a).hom
  unfold BordismPoints.rightUnitorSquare
  erw [BordismPoints.relabellingSquare_eq]
  exact isSweep_squareIso _

instance isSweep_braidingNat (a : A ⟶ A') (b : B ⟶ B') : IsSweep (braidingNat a b).hom := by
  change IsSweep (BordismPoints.braidingSquare a b).hom
  unfold BordismPoints.braidingSquare
  erw [BordismPoints.relabellingSquare_eq]
  exact isSweep_squareIso _

instance isSweep_associator_unit (A B C : BordismPoints ε) :
    IsSweep (associator A B C).unit.hom :=
  isSweep_of_isGraphCell (BordismPoints.associatorArcs A B C).unit.hom

instance isSweep_associator_counit (A B C : BordismPoints ε) :
    IsSweep (associator A B C).counit.hom :=
  isSweep_of_isGraphCell (BordismPoints.associatorArcs A B C).counit.hom

instance isSweep_leftUnitor_unit (A : BordismPoints ε) :
    IsSweep (SymmetricMonoidalBicategoryData.leftUnitor A).unit.hom :=
  isSweep_of_isGraphCell (BordismPoints.leftUnitorArcs A).unit.hom

instance isSweep_leftUnitor_counit (A : BordismPoints ε) :
    IsSweep (SymmetricMonoidalBicategoryData.leftUnitor A).counit.hom :=
  isSweep_of_isGraphCell (BordismPoints.leftUnitorArcs A).counit.hom

instance isSweep_rightUnitor_unit (A : BordismPoints ε) :
    IsSweep (SymmetricMonoidalBicategoryData.rightUnitor A).unit.hom :=
  isSweep_of_isGraphCell (BordismPoints.rightUnitorArcs A).unit.hom

instance isSweep_rightUnitor_counit (A : BordismPoints ε) :
    IsSweep (SymmetricMonoidalBicategoryData.rightUnitor A).counit.hom :=
  isSweep_of_isGraphCell (BordismPoints.rightUnitorArcs A).counit.hom

instance isSweep_pentagonator (A B C D : BordismPoints ε) :
    IsSweep (pentagonator A B C D).hom :=
  @isSweep_of_isGraphCell _ _ _ _ _ _ _
    (isGraphCell_graphIso (BordismPoints.endMap_pentagon A B C D))

instance isSweep_middleUnit (A B : BordismPoints ε) : IsSweep (middleUnit A B).hom :=
  @isSweep_of_isGraphCell _ _ _ _ _ _ _
    (isGraphCell_graphIso (BordismPoints.endMap_middleUnit A B))

instance isSweep_leftUnit (A B : BordismPoints ε) : IsSweep (leftUnit A B).hom :=
  @isSweep_of_isGraphCell _ _ _ _ _ _ _
    (isGraphCell_graphIso (BordismPoints.endMap_leftUnit A B))

instance isSweep_rightUnit (A B : BordismPoints ε) : IsSweep (rightUnit A B).hom :=
  @isSweep_of_isGraphCell _ _ _ _ _ _ _
    (isGraphCell_graphIso (BordismPoints.endMap_rightUnit A B))

instance isSweep_hexagonatorForward (A B C : BordismPoints ε) :
    IsSweep (hexagonatorForward A B C).hom :=
  @isSweep_of_isGraphCell _ _ _ _ _ _ _
    (isGraphCell_graphIso (BordismPoints.endMap_hexagonForward A B C))

instance isSweep_hexagonatorReverse (A B C : BordismPoints ε) :
    IsSweep (hexagonatorReverse A B C).hom :=
  @isSweep_of_isGraphCell _ _ _ _ _ _ _
    (isGraphCell_graphIso (BordismPoints.endMap_hexagonReverse A B C))

instance isSweep_syllepsis (A B : BordismPoints ε) : IsSweep (syllepsis A B).hom :=
  @isSweep_of_isGraphCell _ _ _ _ _ _ _
    (isGraphCell_graphIso (BordismPoints.endMap_syllepsis A B))

end Data

section Coherence

instance isSweep_coherence_refl (f : X ⟶ Y) :
    IsSweep (BicategoricalCoherence.refl f).iso.hom :=
  isSweep_id f

instance isSweep_coherence_whiskerLeft (f : X ⟶ Y) (g h : Y ⟶ Z) [BicategoricalCoherence g h]
    [IsSweep (⊗𝟙 : g ≅ h).hom] : IsSweep (BicategoricalCoherence.whiskerLeft f g h).iso.hom :=
  isSweep_whiskerLeft f _

instance isSweep_coherence_whiskerRight (f g : X ⟶ Y) (h : Y ⟶ Z) [BicategoricalCoherence f g]
    [IsSweep (⊗𝟙 : f ≅ g).hom] : IsSweep (BicategoricalCoherence.whiskerRight f g h).iso.hom :=
  isSweep_whiskerRight _ h

instance isSweep_coherence_tensorRight (f : X ⟶ Y) (g : Y ⟶ Y)
    [BicategoricalCoherence (𝟙 Y) g] [IsSweep (⊗𝟙 : 𝟙 Y ≅ g).hom] :
    IsSweep (BicategoricalCoherence.tensorRight f g).iso.hom := by
  simp only [BicategoricalCoherence.tensorRight_iso]
  infer_instance

instance isSweep_coherence_tensorRight' (f : X ⟶ Y) (g : Y ⟶ Y)
    [BicategoricalCoherence g (𝟙 Y)] [IsSweep (⊗𝟙 : g ≅ 𝟙 Y).hom] :
    IsSweep (BicategoricalCoherence.tensorRight' f g).iso.hom := by
  simp only [BicategoricalCoherence.tensorRight'_iso]
  infer_instance

instance isSweep_coherence_left (f g : X ⟶ Y) [BicategoricalCoherence f g]
    [IsSweep (⊗𝟙 : f ≅ g).hom] : IsSweep (BicategoricalCoherence.left f g).iso.hom := by
  simp only [BicategoricalCoherence.left_iso]
  infer_instance

instance isSweep_coherence_left' (f g : X ⟶ Y) [BicategoricalCoherence f g]
    [IsSweep (⊗𝟙 : f ≅ g).hom] : IsSweep (BicategoricalCoherence.left' f g).iso.hom := by
  simp only [BicategoricalCoherence.left'_iso]
  infer_instance

instance isSweep_coherence_right (f g : X ⟶ Y) [BicategoricalCoherence f g]
    [IsSweep (⊗𝟙 : f ≅ g).hom] : IsSweep (BicategoricalCoherence.right f g).iso.hom := by
  simp only [BicategoricalCoherence.right_iso]
  infer_instance

instance isSweep_coherence_right' (f g : X ⟶ Y) [BicategoricalCoherence f g]
    [IsSweep (⊗𝟙 : f ≅ g).hom] : IsSweep (BicategoricalCoherence.right' f g).iso.hom := by
  simp only [BicategoricalCoherence.right'_iso]
  infer_instance

instance isSweep_coherence_assoc {W : BordismPoints ε} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (i : W ⟶ Z) [BicategoricalCoherence (f ≫ g ≫ h) i]
    [IsSweep (⊗𝟙 : f ≫ g ≫ h ≅ i).hom] :
    IsSweep (BicategoricalCoherence.assoc f g h i).iso.hom := by
  simp only [BicategoricalCoherence.assoc_iso]
  infer_instance

instance isSweep_coherence_assoc' {W : BordismPoints ε} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (i : W ⟶ Z) [BicategoricalCoherence i (f ≫ g ≫ h)]
    [IsSweep (⊗𝟙 : i ≅ f ≫ g ≫ h).hom] :
    IsSweep (BicategoricalCoherence.assoc' f g h i).iso.hom := by
  simp only [BicategoricalCoherence.assoc'_iso]
  infer_instance

instance isSweep_bicategoricalComp {f g h i : X ⟶ Y} [BicategoricalCoherence g h]
    [IsSweep (⊗𝟙 : g ≅ h).hom] (η : f ⟶ g) (θ : h ⟶ i) [IsSweep η] [IsSweep θ] :
    IsSweep (η ⊗≫ θ) :=
  isSweep_comp η _

instance isSweep_bicategoricalIsoComp {f g h i : X ⟶ Y} [BicategoricalCoherence g h]
    [IsSweep (⊗𝟙 : g ≅ h).hom] (η : f ≅ g) (θ : h ≅ i) [IsSweep η.hom] [IsSweep θ.hom] :
    IsSweep (η ≪⊗≫ θ).hom :=
  isSweep_comp η.hom _

end Coherence

end TwoCell

end Canon
