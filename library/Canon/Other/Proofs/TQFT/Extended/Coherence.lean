import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory
import Canon.Other.Proofs.TQFT.Extended.StructureSquares

/-!
# Coherence of graph cells

Composites, inverses, whiskerings and coherence cells of graph cells are graph cells, so two
pastings of graph cells with the same boundary are equal.
-/

open CategoryTheory Bicategory CategoryTheory.Prod

noncomputable section

namespace Canon.BordismPoints

open MooreBordism TwoCell

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X Y Z W : BordismPoints ε}

section Isos

variable {f g h : X ⟶ Y}

/-- A composite of invertible graph cells is a graph cell. -/
instance isGraphCell_transHom (e : f ≅ g) (e' : g ≅ h) [IsGraphCell e.hom] [IsGraphCell e'.hom] :
    IsGraphCell (e ≪≫ e').hom :=
  isGraphCell_comp e.hom e'.hom

/-- The reverse of an invertible graph cell is a graph cell. -/
instance isGraphCell_symmHom (e : f ≅ g) [IsGraphCell e.hom] : IsGraphCell e.symm.hom :=
  isGraphCell_inv e

/-- The identity isomorphism of a marked bordism is a graph cell. -/
instance isGraphCell_refl (f : X ⟶ Y) [Marking f] : IsGraphCell (Iso.refl f).hom :=
  isGraphCell_id f

/-- Whiskering on the left keeps invertible graph cells. -/
instance isGraphCell_whiskerLeftIso (u : W ⟶ X) [Marking u] (e : f ≅ g) [IsGraphCell e.hom] :
    IsGraphCell (whiskerLeftIso u e).hom :=
  isGraphCell_whiskerLeft u e.hom

/-- Whiskering on the right keeps invertible graph cells. -/
instance isGraphCell_whiskerRightIso (e : f ≅ g) (v : Y ⟶ W) [Marking v] [IsGraphCell e.hom] :
    IsGraphCell (whiskerRightIso e v).hom :=
  isGraphCell_whiskerRight e.hom v

end Isos

section Coherence

variable {f g h i : X ⟶ Y}

/-- Composition through a coherence cell keeps graph cells. -/
instance isGraphCell_bicategoricalComp [BicategoricalCoherence g h]
    [IsGraphCell (BicategoricalCoherence.iso (f := g) (g := h)).hom] (η : f ⟶ g) (θ : h ⟶ i)
    [IsGraphCell η] [IsGraphCell θ] : IsGraphCell (η ⊗≫ θ) :=
  isGraphCell_comp η (BicategoricalCoherence.iso.hom ≫ θ)

/-- Composition of isomorphisms through a coherence cell keeps graph cells. -/
instance isGraphCell_bicategoricalIsoComp [BicategoricalCoherence g h]
    [IsGraphCell (BicategoricalCoherence.iso (f := g) (g := h)).hom] (e : f ≅ g) (e' : h ≅ i)
    [IsGraphCell e.hom] [IsGraphCell e'.hom] : IsGraphCell (e ≪⊗≫ e').hom :=
  isGraphCell_comp e.hom (BicategoricalCoherence.iso.hom ≫ e'.hom)

/-- The reflexive coherence cell of a marked bordism is a graph cell. -/
instance isGraphCell_coherenceRefl [Marking f] :
    IsGraphCell (BicategoricalCoherence.refl f).iso.hom :=
  isGraphCell_id f

variable [BicategoricalCoherence f g]
  [IsGraphCell (BicategoricalCoherence.iso (f := f) (g := g)).hom]

/-- A coherence cell whiskered on the left is a graph cell. -/
instance isGraphCell_coherenceWhiskerLeft (u : W ⟶ X) [Marking u] :
    IsGraphCell (BicategoricalCoherence.whiskerLeft u f g).iso.hom :=
  isGraphCell_whiskerLeft u _

/-- A coherence cell whiskered on the right is a graph cell. -/
instance isGraphCell_coherenceWhiskerRight (v : Y ⟶ W) [Marking v] :
    IsGraphCell (BicategoricalCoherence.whiskerRight f g v).iso.hom :=
  isGraphCell_whiskerRight _ v

/-- A coherence cell after a left unitor is a graph cell. -/
instance isGraphCell_coherenceLeft [Marking f] :
    IsGraphCell (BicategoricalCoherence.left f g).iso.hom :=
  isGraphCell_transHom _ _

/-- A coherence cell before a left unitor is a graph cell. -/
instance isGraphCell_coherenceLeft' [Marking g] :
    IsGraphCell (BicategoricalCoherence.left' f g).iso.hom :=
  isGraphCell_transHom _ _

/-- A coherence cell after a right unitor is a graph cell. -/
instance isGraphCell_coherenceRight [Marking f] :
    IsGraphCell (BicategoricalCoherence.right f g).iso.hom :=
  isGraphCell_transHom _ _

/-- A coherence cell before a right unitor is a graph cell. -/
instance isGraphCell_coherenceRight' [Marking g] :
    IsGraphCell (BicategoricalCoherence.right' f g).iso.hom :=
  isGraphCell_transHom _ _

end Coherence

section Coherence

/-- A coherence cell inserting a composite is a graph cell. -/
instance isGraphCell_coherenceTensorRight (f : X ⟶ Y) (g : Y ⟶ Y) [Marking f] [Marking g]
    [BicategoricalCoherence (𝟙 Y) g]
    [IsGraphCell (BicategoricalCoherence.iso (f := 𝟙 Y) (g := g)).hom] :
    IsGraphCell (BicategoricalCoherence.tensorRight f g).iso.hom :=
  isGraphCell_transHom _ _

/-- A coherence cell removing a composite is a graph cell. -/
instance isGraphCell_coherenceTensorRight' (f : X ⟶ Y) (g : Y ⟶ Y) [Marking f] [Marking g]
    [BicategoricalCoherence g (𝟙 Y)]
    [IsGraphCell (BicategoricalCoherence.iso (f := g) (g := 𝟙 Y)).hom] :
    IsGraphCell (BicategoricalCoherence.tensorRight' f g).iso.hom :=
  isGraphCell_transHom _ _

variable (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (i : X ⟶ W) [Marking f] [Marking g] [Marking h]

/-- A coherence cell after an associator is a graph cell. -/
instance isGraphCell_coherenceAssoc [BicategoricalCoherence (f ≫ g ≫ h) i]
    [IsGraphCell (BicategoricalCoherence.iso (f := f ≫ g ≫ h) (g := i)).hom] :
    IsGraphCell (BicategoricalCoherence.assoc f g h i).iso.hom :=
  isGraphCell_transHom _ _

/-- A coherence cell before an associator is a graph cell. -/
instance isGraphCell_coherenceAssoc' [BicategoricalCoherence i (f ≫ g ≫ h)]
    [IsGraphCell (BicategoricalCoherence.iso (f := i) (g := f ≫ g ≫ h)).hom] :
    IsGraphCell (BicategoricalCoherence.assoc' f g h i).iso.hom :=
  isGraphCell_transHom _ _

end Coherence

end Canon.BordismPoints
