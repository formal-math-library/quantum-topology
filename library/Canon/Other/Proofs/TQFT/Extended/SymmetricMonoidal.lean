import Canon.Other.Proofs.Lemmas.TQFT.Extended.MonoidalModification
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SquareCalculus
import Canon.Other.Proofs.Lemmas.TQFT.Extended.TensoratorCorresponds
import Canon.Other.Proofs.TQFT.Extended.Coherence

/-!
# The symmetric monoidal bordism bicategory

The bordism bicategory of points, 1-bordisms and 2-bordisms is symmetric monoidal under disjoint
union. The unit is the empty set of points, the associator, unitors and braiding are the arcs over
the bijections of points, their naturality cells are the squares of the relabellings of disjoint
unions of bordisms and the seven families of coherence cells are graph cells. The squares are
transformations and the cells are modifications; every 2-morphism in the equations (SM1)–(SM7) is
built from graph cells, so both sides are graph cells between the same marked bordisms and are
equal.

## Main definitions

* `Canon.BordismPoints.symmetricMonoidalBicategory.data`: unit, tensor product and cells.
* `Canon.BordismPoints.symmetricMonoidalBicategory`: these data with their laws.
-/

open Set CategoryTheory Bicategory CategoryTheory.Prod

noncomputable section

namespace Canon.BordismPoints

open MooreBordism TwoCell SymmetricMonoidalBicategoryData

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X X' X'' Y Y' Y'' Z W : BordismPoints ε}

/-- The unit, tensor product, structure arcs and cells of disjoint union. -/
instance (priority := low) symmetricMonoidalBicategory.data :
    SymmetricMonoidalBicategoryData (BordismPoints ε) where
  unit := BordismPoints.empty
  tensor := tensorFunctor
  associator := associatorArcs
  associatorNat := associatorSquare
  leftUnitor := leftUnitorArcs
  leftUnitorNat := leftUnitorSquare
  rightUnitor := rightUnitorArcs
  rightUnitorNat := rightUnitorSquare
  braiding := braidingArcs
  braidingNat := braidingSquare
  pentagonator a b c d := (graphIso (endMap_pentagon a b c d) :)
  middleUnit a b := (graphIso (endMap_middleUnit a b) :)
  leftUnit a b := (graphIso (endMap_leftUnit a b) :)
  rightUnit a b := (graphIso (endMap_rightUnit a b) :)
  hexagonatorForward a b c := (graphIso (endMap_hexagonForward a b c) :)
  hexagonatorReverse a b c := (graphIso (endMap_hexagonReverse a b c) :)
  syllepsis a b := (graphIso (endMap_syllepsis a b) :)

section Markings

/-- A tensor product of marked bordisms is marked. -/
instance markingTensorHom (f : X ⟶ X') (g : Y ⟶ Y') [Marking f] [Marking g] :
    Marking (tensorHom f g) :=
  markingDisjUnion _ _

/-- The associator is marked. -/
instance markingAssociator (a b c : BordismPoints ε) : Marking (associator a b c).hom :=
  markingArcs _

/-- The inverse associator is marked. -/
instance markingAssociatorInv (a b c : BordismPoints ε) : Marking (associator a b c).inv :=
  markingArcs _

/-- The left unitor is marked. -/
instance markingLeftUnitor (a : BordismPoints ε) : Marking (leftUnitor a).hom :=
  markingArcs _

/-- The right unitor is marked. -/
instance markingRightUnitor (a : BordismPoints ε) : Marking (rightUnitor a).hom :=
  markingArcs _

/-- The braiding is marked. -/
instance markingBraiding (a b : BordismPoints ε) :
    Marking (braiding (B := BordismPoints ε) a b) :=
  markingArcs _

end Markings

section Cells

/-- A tensor product of graph cells is a graph cell. -/
@[instance] theorem isGraphCell_tensorHom₂ {f f₁ : X ⟶ X'} {g g₁ : Y ⟶ Y'} (η : f ⟶ f₁) (θ : g ⟶ g₁)
    [IsGraphCell η] [IsGraphCell θ] : IsGraphCell (tensorHom₂ η θ) :=
  isGraphCell_disjUnion η θ

/-- A tensor product of invertible graph cells is a graph cell. -/
@[instance] theorem isGraphCell_tensorIso {f f₁ : X ⟶ X'} {g g₁ : Y ⟶ Y'} (η : f ≅ f₁) (θ : g ≅ g₁)
    [IsGraphCell η.hom] [IsGraphCell θ.hom] : IsGraphCell (tensorIso η θ).hom :=
  isGraphCell_disjUnion η.hom θ.hom

/-- The comparison of tensor products with identities is a graph cell. -/
@[instance] theorem isGraphCell_tensorId (a b : BordismPoints ε) : IsGraphCell (tensorId a b).hom :=
  isGraphCell_eqToHom_id_disjUnion a b

/-- The tensorator is a graph cell at marked bordisms. -/
@[instance] theorem isGraphCell_tensorComp (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'')
    [Marking f] [Marking g] [Marking f'] [Marking g'] :
    IsGraphCell (tensorComp f g f' g').hom :=
  isGraphCell_inv (compDisjUnionIso f g f' g')

/-- The unit of the associator is a graph cell. -/
@[instance] theorem isGraphCell_associatorUnit (a b c : BordismPoints ε) :
    IsGraphCell (associator a b c).unit.hom :=
  isGraphCell_arcsEquivalence_unit _

/-- The counit of the associator is a graph cell. -/
@[instance] theorem isGraphCell_associatorCounit (a b c : BordismPoints ε) :
    IsGraphCell (associator a b c).counit.hom :=
  isGraphCell_arcsEquivalence_counit _

/-- The pentagonator is a graph cell. -/
@[instance] theorem isGraphCell_pentagonator (a b c d : BordismPoints ε) :
    IsGraphCell (pentagonator a b c d).hom :=
  isGraphCell_graphIso _

/-- The middle unit cell is a graph cell. -/
@[instance] theorem isGraphCell_middleUnit (a b : BordismPoints ε) :
    IsGraphCell (middleUnit a b).hom :=
  isGraphCell_graphIso _

/-- The left unit cell is a graph cell. -/
@[instance] theorem isGraphCell_leftUnit (a b : BordismPoints ε) : IsGraphCell (leftUnit a b).hom :=
  isGraphCell_graphIso _

/-- The right unit cell is a graph cell. -/
@[instance] theorem isGraphCell_rightUnit (a b : BordismPoints ε) :
    IsGraphCell (rightUnit a b).hom :=
  isGraphCell_graphIso _

/-- The forward hexagonator is a graph cell. -/
@[instance] theorem isGraphCell_hexagonatorForward (a b c : BordismPoints ε) :
    IsGraphCell (hexagonatorForward a b c).hom :=
  isGraphCell_graphIso _

/-- The reverse hexagonator is a graph cell. -/
@[instance] theorem isGraphCell_hexagonatorReverse (a b c : BordismPoints ε) :
    IsGraphCell (hexagonatorReverse a b c).hom :=
  isGraphCell_graphIso _

/-- The syllepsis is a graph cell. -/
@[instance] theorem isGraphCell_syllepsis (a b : BordismPoints ε) :
    IsGraphCell (syllepsis (B := BordismPoints ε) a b).hom :=
  isGraphCell_graphIso _

/-- An associator square of marked bordisms is a graph cell. -/
@[instance] theorem isGraphCell_associatorNat {Z' : BordismPoints ε} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z')
    [Marking f] [Marking g] [Marking h] : IsGraphCell (associatorNat f g h).hom :=
  isGraphCell_associatorSquare f g h

/-- A left unitor square of a marked bordism is a graph cell. -/
@[instance] theorem isGraphCell_leftUnitorNat (f : X ⟶ X') [Marking f] :
    IsGraphCell (leftUnitorNat f).hom :=
  isGraphCell_leftUnitorSquare f

/-- A right unitor square of a marked bordism is a graph cell. -/
@[instance] theorem isGraphCell_rightUnitorNat (f : X ⟶ X') [Marking f] :
    IsGraphCell (rightUnitorNat f).hom :=
  isGraphCell_rightUnitorSquare f

/-- A braiding square of marked bordisms is a graph cell. -/
@[instance] theorem isGraphCell_braidingNat (f : X ⟶ X') (g : Y ⟶ Y') [Marking f] [Marking g] :
    IsGraphCell (braidingNat f g).hom :=
  isGraphCell_braidingSquare f g

end Cells

/-- The associator, the unitors and the braiding of disjoint union are transformations. -/
theorem isTransformation : IsTransformation (BordismPoints ε) where
  associatorNat_natural {a a' b b' c c' f f₁ g g₁ h h₁} η θ ζ :=
    IsSquareAlong.natural (F := associatorFrame f g h) (F₁ := associatorFrame f₁ g₁ h₁)
      (isSquareAlong_squareIso _) (isSquareAlong_squareIso _)
      (Corresponds.associator (Relabelling.associator f g h) (Relabelling.associator f₁ g₁ h₁)
        (fun _ _ => rfl) (fun _ _ => rfl) η θ ζ)
      (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  associatorNat_id a b c := by
    ext1
    show (associatorSquare (𝟙 a) (𝟙 b) (𝟙 c)).hom ≫
        (associatorArcs a b c).hom ◁ (sumHom₂ (𝟙 (𝟙 a))
          (eqToHom (MooreBordism.id_disjUnion_id b c)) ≫
          eqToHom (MooreBordism.id_disjUnion_id a (b.disjUnion c))) =
      (sumHom₂ (eqToHom (MooreBordism.id_disjUnion_id a b)) (𝟙 (𝟙 c)) ≫
          eqToHom (MooreBordism.id_disjUnion_id (a.disjUnion b) c)) ▷ (associatorArcs a b c).hom ≫
        (λ_ _).hom ≫ (ρ_ _).inv
    exact eq_of_isGraphCell _ _
  associatorNat_comp {a a' a'' b b' b'' c c' c''} f f' g g' h h' := by
    ext1
    exact IsSquareAlong.natural
      (F := (associatorFrame f g h).comp (associatorFrame f' g' h') fun _ _ => rfl)
      (F₁ := associatorFrame (f ≫ f') (g ≫ g') (h ≫ h'))
      (IsSquareAlong.comp (isSquareAlong_squareIso _) (isSquareAlong_squareIso _)
        (fun _ _ => rfl) fun _ _ => rfl)
      (isSquareAlong_squareIso _)
      (corresponds_sumComp₃ (Relabelling.associator f g h) (Relabelling.associator f' g' h')
        (Relabelling.associator (f ≫ f') (g ≫ g') (h ≫ h'))
        (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  leftUnitorNat_natural {a a' f f₁} η :=
    IsSquareAlong.natural (F := leftUnitorFrame f) (F₁ := leftUnitorFrame f₁)
      (isSquareAlong_squareIso _) (isSquareAlong_squareIso _)
      (Corresponds.leftUnitor (Relabelling.leftUnitor f) (Relabelling.leftUnitor f₁)
        (fun _ _ => rfl) (fun _ _ => rfl) η)
      (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  leftUnitorNat_id a := by
    ext1
    show (leftUnitorSquare (𝟙 a)).hom =
      eqToHom (MooreBordism.id_disjUnion_id BordismPoints.empty a) ▷ (leftUnitorArcs a).hom ≫
        (λ_ _).hom ≫ (ρ_ _).inv
    exact eq_of_isGraphCell _ _
  leftUnitorNat_comp {a a' a''} f f' := by
    ext1
    refine (IsSquareAlong.natural
      (F := (leftUnitorFrame f).comp (leftUnitorFrame f') fun _ _ => rfl)
      (F₁ := leftUnitorFrame (f ≫ f'))
      (IsSquareAlong.comp (isSquareAlong_squareIso _) (isSquareAlong_squareIso _)
        (fun _ _ => rfl) fun _ _ => rfl)
      (isSquareAlong_squareIso _)
      (corresponds_compTensorLeft (Relabelling.leftUnitor f) (Relabelling.leftUnitor f')
        (Relabelling.leftUnitor (f ≫ f')) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl).trans ?_
    rw [whiskerLeft_id, Category.comp_id]
    rfl
  rightUnitorNat_natural {a a' f f₁} η :=
    IsSquareAlong.natural (F := rightUnitorFrame f) (F₁ := rightUnitorFrame f₁)
      (isSquareAlong_squareIso _) (isSquareAlong_squareIso _)
      (Corresponds.rightUnitor (Relabelling.rightUnitor f) (Relabelling.rightUnitor f₁)
        (fun _ _ => rfl) (fun _ _ => rfl) η)
      (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  rightUnitorNat_id a := by
    ext1
    show (rightUnitorSquare (𝟙 a)).hom ≫ (rightUnitorArcs a).hom ◁
        eqToHom (MooreBordism.id_disjUnion_id a BordismPoints.empty) =
      (λ_ _).hom ≫ (ρ_ _).inv
    exact eq_of_isGraphCell _ _
  rightUnitorNat_comp {a a' a''} f f' := by
    ext1
    refine Eq.trans ?_ (IsSquareAlong.natural
      (F := (rightUnitorFrame f).comp (rightUnitorFrame f') fun _ _ => rfl)
      (F₁ := rightUnitorFrame (f ≫ f'))
      (IsSquareAlong.comp (isSquareAlong_squareIso _) (isSquareAlong_squareIso _)
        (fun _ _ => rfl) fun _ _ => rfl)
      (isSquareAlong_squareIso _)
      (corresponds_compTensorRight (Relabelling.rightUnitor f) (Relabelling.rightUnitor f')
        (Relabelling.rightUnitor (f ≫ f')) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl)
    rw [id_whiskerRight, Category.id_comp]
    rfl
  braidingNat_natural {a a' b b' f f₁ g g₁} η θ :=
    IsSquareAlong.natural (F := braidingFrame f g) (F₁ := braidingFrame f₁ g₁)
      (isSquareAlong_squareIso _) (isSquareAlong_squareIso _)
      (Corresponds.braiding (Relabelling.braiding f g) (Relabelling.braiding f₁ g₁)
        (fun _ _ => rfl) (fun _ _ => rfl) η θ)
      (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  braidingNat_id a b := by
    ext1
    show (braidingSquare (𝟙 a) (𝟙 b)).hom ≫
        braidingArcs a b ◁ eqToHom (MooreBordism.id_disjUnion_id b a) =
      eqToHom (MooreBordism.id_disjUnion_id a b) ▷ braidingArcs a b ≫ (λ_ _).hom ≫ (ρ_ _).inv
    exact eq_of_isGraphCell _ _
  braidingNat_comp {a a' a'' b b' b''} f f' g g' := by
    ext1
    exact IsSquareAlong.natural
      (F := (braidingFrame f g).comp (braidingFrame f' g') fun _ _ => rfl)
      (F₁ := braidingFrame (f ≫ f') (g ≫ g'))
      (IsSquareAlong.comp (isSquareAlong_squareIso _) (isSquareAlong_squareIso _)
        (fun _ _ => rfl) fun _ _ => rfl)
      (isSquareAlong_squareIso _)
      (corresponds_compDisjUnionIso_braiding (Relabelling.braiding f g)
        (Relabelling.braiding f' g') (Relabelling.braiding (f ≫ f') (g ≫ g'))
        (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

/-- The seven families of coherence cells of disjoint union are modifications. -/
theorem isModification : IsModification (BordismPoints ε) where
  pentagonator_natural f g h k := pentagonatorCell_natural f g h k
  middleUnit_natural f g := middleUnitCell_natural f g
  leftUnit_natural f g := leftUnitCell_natural f g
  rightUnit_natural f g := rightUnitCell_natural f g
  hexagonatorForward_natural f g h := hexagonatorForwardCell_natural f g h
  hexagonatorReverse_natural f g h := hexagonatorReverseCell_natural f g h
  syllepsis_natural f g := syllepsisCell_natural f g

set_option synthInstance.maxSize 2048 in
/-- The pentagonators satisfy the associahedron equation. -/
lemma sm1 (a b c d e : BordismPoints ε) : SM1 a b c d e := by
  unfold SM1
  exact eq_of_isGraphCell _ _

set_option synthInstance.maxSize 2048 in
/-- The unit cells and the pentagonator agree, with the empty object second. -/
lemma sm2i (a c d : BordismPoints ε) : SM2i a c d := by
  unfold SM2i
  exact eq_of_isGraphCell _ _

set_option synthInstance.maxSize 2048 in
/-- The unit cells and the pentagonator agree, with the empty object third. -/
lemma sm2ii (a b d : BordismPoints ε) : SM2ii a b d := by
  unfold SM2ii
  exact eq_of_isGraphCell _ _

set_option synthInstance.maxHeartbeats 200000 in
-- long instance searches
set_option synthInstance.maxSize 2048 in
/-- The hexagonators agree on moving one object past three. -/
lemma sm3i (a b c d : BordismPoints ε) : SM3i a b c d := by
  unfold SM3i
  exact eq_of_isGraphCell _ _

set_option synthInstance.maxHeartbeats 200000 in
-- long instance searches
set_option synthInstance.maxSize 2048 in
/-- The hexagonators agree on moving three objects past one. -/
lemma sm3ii (a b c d : BordismPoints ε) : SM3ii a b c d := by
  unfold SM3ii
  exact eq_of_isGraphCell _ _

set_option synthInstance.maxHeartbeats 400000 in
-- long instance searches
set_option synthInstance.maxSize 4096 in
/-- The hexagonators agree on moving two objects past two. -/
lemma sm4 (a b c d : BordismPoints ε) : SM4 a b c d := by
  unfold SM4
  exact eq_of_isGraphCell _ _

set_option synthInstance.maxSize 2048 in
/-- The two fillings of the hexagon of three braidings agree. -/
lemma sm5 (a b c : BordismPoints ε) : SM5 a b c := by
  unfold SM5
  exact eq_of_isGraphCell _ _

set_option synthInstance.maxSize 2048 in
/-- The first hexagonator is the second on inverse composites. -/
lemma sm6i (a b c : BordismPoints ε) : SM6i a b c := by
  unfold SM6i
  ext1
  exact eq_of_isGraphCell _ _

set_option synthInstance.maxSize 2048 in
/-- The second hexagonator is the first on inverse composites. -/
lemma sm6ii (a b c : BordismPoints ε) : SM6ii a b c := by
  unfold SM6ii
  ext1
  exact eq_of_isGraphCell _ _

set_option synthInstance.maxSize 2048 in
/-- The two syllepses agree inside a braiding. -/
lemma sm7 (a b : BordismPoints ε) : SM7 a b := by
  unfold SM7
  exact eq_of_isGraphCell _ _

/-- The bordism bicategory is a symmetric monoidal bicategory under disjoint union. For `ε = ℤˣ`
it is the oriented one in dimension two, for a one-point `ε` the unoriented one.



-/
instance symmetricMonoidalBicategory : SymmetricMonoidalBicategory (BordismPoints ε) where
  isTransformation := isTransformation
  isModification := isModification
  sm1 := sm1
  sm2i := sm2i
  sm2ii := sm2ii
  sm3i := sm3i
  sm3ii := sm3ii
  sm4 := sm4
  sm5 := sm5
  sm6i := sm6i
  sm6ii := sm6ii
  sm7 := sm7

end Canon.BordismPoints
