import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureSquareLagrangian
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SquareNatural
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureCylinderEquivalence
import Canon.Other.Proofs.TQFT.CornerBordism.SymmetricMonoidal

/-!
# Disjoint union as a symmetric monoidal product with signatures

The data of the symmetric monoidal structure of the componentwise signature bordism bicategory.
The tensor product is disjoint union, the unit the empty one-manifold, and the constraints are
those of bordisms with corners with their only Lagrangians and with signature zero.

## Main definitions

* `Canon.SignatureBordismBicategory.symmetricMonoidalBicategoryData`.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.SignatureBordismBicategory

open Bicategory CategoryTheory.Prod SignatureBordism SignatureCornerBordism

/-- The object of the empty one-manifold. -/
abbrev emptyObj : SignatureBordismBicategory := ⟨ClosedOrientedManifold.empty 1⟩

/-- The object of a disjoint union. -/
abbrev sumObj (A B : SignatureBordismBicategory) : SignatureBordismBicategory :=
  ⟨A.manifold.disjointUnion B.manifold⟩

/-- The object of the bicategory of bordisms with corners under an object. -/
abbrev underlying (A : SignatureBordismBicategory) : BordismBicategory 1 := ⟨A.manifold⟩

/-- The diffeomorphism `(A ⊔ B) ⊔ C → A ⊔ (B ⊔ C)`. -/
abbrev associatorDiffeomorph (A B C : SignatureBordismBicategory) :
    (sumObj (sumObj A B) C).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (sumObj A (sumObj B C)).manifold.carrier :=
  BordismBicategory.associatorDiffeomorph (underlying A) (underlying B) (underlying C)

/-- The diffeomorphism `∅ ⊔ A → A`. -/
abbrev leftUnitorDiffeomorph (A : SignatureBordismBicategory) :
    (sumObj emptyObj A).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ A.manifold.carrier :=
  BordismBicategory.leftUnitorDiffeomorph (underlying A)

/-- The diffeomorphism `A → A ⊔ ∅`. -/
abbrev rightUnitorDiffeomorph (A : SignatureBordismBicategory) :
    A.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (sumObj A emptyObj).manifold.carrier :=
  BordismBicategory.rightUnitorDiffeomorph (underlying A)

/-- The diffeomorphism `A ⊔ B → B ⊔ A`. -/
abbrev exchangeDiffeomorph (A B : SignatureBordismBicategory) :
    (sumObj A B).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (sumObj B A).manifold.carrier :=
  BordismBicategory.exchangeDiffeomorph (underlying A) (underlying B)

theorem isOrientationPreserving_associatorDiffeomorph (A B C : SignatureBordismBicategory) :
    IsOrientationPreserving (sumObj (sumObj A B) C).manifold.orientation
      (sumObj A (sumObj B C)).manifold.orientation (associatorDiffeomorph A B C) :=
  BordismBicategory.isOrientationPreserving_associatorDiffeomorph (underlying A) (underlying B)
    (underlying C)

theorem isOrientationPreserving_leftUnitorDiffeomorph (A : SignatureBordismBicategory) :
    IsOrientationPreserving (sumObj emptyObj A).manifold.orientation A.manifold.orientation
      (leftUnitorDiffeomorph A) :=
  BordismBicategory.isOrientationPreserving_leftUnitorDiffeomorph (underlying A)

theorem isOrientationPreserving_rightUnitorDiffeomorph (A : SignatureBordismBicategory) :
    IsOrientationPreserving A.manifold.orientation (sumObj A emptyObj).manifold.orientation
      (rightUnitorDiffeomorph A) :=
  BordismBicategory.isOrientationPreserving_rightUnitorDiffeomorph (underlying A)

theorem isOrientationPreserving_exchangeDiffeomorph (A B : SignatureBordismBicategory) :
    IsOrientationPreserving (sumObj A B).manifold.orientation (sumObj B A).manifold.orientation
      (exchangeDiffeomorph A B) :=
  BordismBicategory.isOrientationPreserving_exchangeDiffeomorph (underlying A) (underlying B)

/-- Disjoint union is associative up to the cylinder of the canonical diffeomorphism. -/
def associatorEquivalence (A B C : SignatureBordismBicategory) :
    sumObj (sumObj A B) C ≌ sumObj A (sumObj B C) :=
  cylinderEquivalence (associatorDiffeomorph A B C)
    (isOrientationPreserving_associatorDiffeomorph A B C)

/-- The empty one-manifold is a unit on the left up to the cylinder of the canonical
diffeomorphism. -/
def leftUnitorEquivalence (A : SignatureBordismBicategory) : sumObj emptyObj A ≌ A :=
  cylinderEquivalence (leftUnitorDiffeomorph A) (isOrientationPreserving_leftUnitorDiffeomorph A)

/-- The empty one-manifold is a unit on the right up to the cylinder of the canonical
diffeomorphism. -/
def rightUnitorEquivalence (A : SignatureBordismBicategory) : A ≌ sumObj A emptyObj :=
  cylinderEquivalence (rightUnitorDiffeomorph A) (isOrientationPreserving_rightUnitorDiffeomorph A)

/-- The exchange of the two summands of a disjoint union, as a cylinder. -/
def exchange (A B : SignatureBordismBicategory) : sumObj A B ⟶ sumObj B A :=
  cylinderHom (exchangeDiffeomorph A B) (isOrientationPreserving_exchangeDiffeomorph A B)

instance : IsEmpty (𝟙 emptyObj : emptyObj ⟶ emptyObj).bordism.carrier :=
  inferInstanceAs (IsEmpty ((ClosedOrientedManifold.empty 1).carrier × Set.Icc (0 : ℝ) 1))

/-- A canonical 2-morphism is the class of a diffeomorphism, and its target has no interior
classes. -/
theorem exists_eq_of_isCanonical {a b : BordismBicategory 1} {f g : a ⟶ b}
    [BordismBicategory.CylinderProjection f] [BordismBicategory.CylinderProjection g] (η : f ⟶ g)
    [hη : BordismBicategory.IsCanonical η] :
    ∃ φ : Bordism.Iso f g, (∀ v : Bordism.interiorCohomology g, v = 0) ∧
      η = φ.toCategoryIso.hom := by
  obtain ⟨φ, -, hφ⟩ := hη.isOver
  obtain ⟨g₀, hg₀, ψ, -⟩ := BordismBicategory.CylinderProjection.isCylinder (f := g)
  refine ⟨φ, fun v ↦ ?_, hφ⟩
  have hv : ψ.symm.interiorMap v = 0 := eq_zero_of_mem_interiorCohomology_cylinder g₀ hg₀ _
  rw [← ψ.symm.symm_interiorMap_interiorMap v, hv, map_zero]

/-- Onto a surface without interior classes the class of a diffeomorphism lifts. -/
theorem exists_matchesLagrangians {X Y : ClosedOrientedManifold 1} {A B : SignatureBordism X Y}
    {e : A.bordism ≅ B.bordism}
    (h : ∃ φ : Bordism.Iso A.bordism B.bordism, (∀ v : B.bordism.interiorCohomology, v = 0) ∧
      e.hom = φ.toCategoryIso.hom) :
    ∃ φ, MatchesLagrangians A B φ ∧ φ.toCategoryIso = e := by
  obtain ⟨φ, hv, hφ⟩ := h
  exact ⟨φ, matchesLagrangians_of_eq_zero φ hv, CategoryTheory.Iso.ext hφ.symm⟩

/-- The pentagonator: both ways of rebracketing four summands are the cylinder of one
diffeomorphism. -/
def pentagonatorIso (a b c e : SignatureBordismBicategory) :
    tensor.map ((associatorEquivalence a b c).hom ×ₘ 𝟙 e) ≫
        (associatorEquivalence a (sumObj b c) e).hom ≫
        tensor.map (𝟙 a ×ₘ (associatorEquivalence b c e).hom) ≅
      (associatorEquivalence (sumObj a b) c e).hom ≫
        (associatorEquivalence a b (sumObj c e)).hom :=
  zeroIso (SymmetricMonoidalBicategoryData.pentagonator (B := BordismBicategory 1)
      a.underlying b.underlying c.underlying e.underlying)
    (exists_matchesLagrangians (exists_eq_of_isCanonical
      (SymmetricMonoidalBicategoryData.pentagonator (B := BordismBicategory 1)
        a.underlying b.underlying c.underlying e.underlying).hom))

/-- The middle unit 2-cell: removing an empty middle summand either way is the identity. -/
def middleUnitIso (a b : SignatureBordismBicategory) :
    tensor.map ((rightUnitorEquivalence a).hom ×ₘ 𝟙 b) ≫
        (associatorEquivalence a emptyObj b).hom ≫
        tensor.map (𝟙 a ×ₘ (leftUnitorEquivalence b).hom) ≅ 𝟙 (sumObj a b) :=
  zeroIso (SymmetricMonoidalBicategoryData.middleUnit (B := BordismBicategory 1)
      a.underlying b.underlying)
    (exists_matchesLagrangians (exists_eq_of_isCanonical
      (SymmetricMonoidalBicategoryData.middleUnit (B := BordismBicategory 1)
        a.underlying b.underlying).hom))

/-- The left unit 2-cell. -/
def leftUnitIso (a b : SignatureBordismBicategory) :
    tensor.map ((leftUnitorEquivalence a).hom ×ₘ 𝟙 b) ≅
      (associatorEquivalence emptyObj a b).hom ≫ (leftUnitorEquivalence (sumObj a b)).hom :=
  zeroIso (SymmetricMonoidalBicategoryData.leftUnit (B := BordismBicategory 1)
      a.underlying b.underlying)
    (exists_matchesLagrangians (exists_eq_of_isCanonical
      (SymmetricMonoidalBicategoryData.leftUnit (B := BordismBicategory 1)
        a.underlying b.underlying).hom))

/-- The right unit 2-cell. -/
def rightUnitIso (a b : SignatureBordismBicategory) :
    tensor.map (𝟙 a ×ₘ (rightUnitorEquivalence b).hom) ≅
      (rightUnitorEquivalence (sumObj a b)).hom ≫ (associatorEquivalence a b emptyObj).hom :=
  zeroIso (SymmetricMonoidalBicategoryData.rightUnit (B := BordismBicategory 1)
      a.underlying b.underlying)
    (exists_matchesLagrangians (exists_eq_of_isCanonical
      (SymmetricMonoidalBicategoryData.rightUnit (B := BordismBicategory 1)
        a.underlying b.underlying).hom))

/-- The hexagonator moving one summand past two. -/
def hexagonatorForwardIso (a b c : SignatureBordismBicategory) :
    (associatorEquivalence a b c).hom ≫ exchange a (sumObj b c) ≫
        (associatorEquivalence b c a).hom ≅
      tensor.map (exchange a b ×ₘ 𝟙 c) ≫ (associatorEquivalence b a c).hom ≫
        tensor.map (𝟙 b ×ₘ exchange a c) :=
  zeroIso (SymmetricMonoidalBicategoryData.hexagonatorForward (B := BordismBicategory 1)
      a.underlying b.underlying c.underlying)
    (exists_matchesLagrangians (exists_eq_of_isCanonical
      (SymmetricMonoidalBicategoryData.hexagonatorForward (B := BordismBicategory 1)
        a.underlying b.underlying c.underlying).hom))

/-- The hexagonator moving two summands past one. -/
def hexagonatorReverseIso (a b c : SignatureBordismBicategory) :
    (associatorEquivalence a b c).inv ≫ exchange (sumObj a b) c ≫
        (associatorEquivalence c a b).inv ≅
      tensor.map (𝟙 a ×ₘ exchange b c) ≫ (associatorEquivalence a c b).inv ≫
        tensor.map (exchange a c ×ₘ 𝟙 b) :=
  zeroIso (SymmetricMonoidalBicategoryData.hexagonatorReverse (B := BordismBicategory 1)
      a.underlying b.underlying c.underlying)
    (exists_matchesLagrangians (exists_eq_of_isCanonical
      (SymmetricMonoidalBicategoryData.hexagonatorReverse (B := BordismBicategory 1)
        a.underlying b.underlying c.underlying).hom))

/-- The syllepsis: exchanging twice is the identity. -/
def syllepsisIso (a b : SignatureBordismBicategory) :
    𝟙 (sumObj a b) ≅ exchange a b ≫ exchange b a :=
  zeroIso (SymmetricMonoidalBicategoryData.syllepsis (B := BordismBicategory 1)
      a.underlying b.underlying)
    (exists_matchesLagrangians (exists_eq_of_isCanonical
      (SymmetricMonoidalBicategoryData.syllepsis (B := BordismBicategory 1)
        a.underlying b.underlying).hom))

/-- The square of the associator at three surfaces: the reassociation of their disjoint unions,
with signature zero.

-/
def associatorSquare {a a' b b' c c' : SignatureBordismBicategory} (f : a ⟶ a') (g : b ⟶ b')
    (h : c ⟶ c') :
    BicatSquare (associatorEquivalence a b c).hom (associatorEquivalence a' b' c').hom
      (tensor.map ((tensor.map (f ×ₘ g)) ×ₘ h)) (tensor.map (f ×ₘ (tensor.map (g ×ₘ h)))) :=
  zeroIso (BordismBicategory.associatorSquare (a := a.underlying) (a' := a'.underlying)
      (b := b.underlying) (b' := b'.underlying) (c := c.underlying) (c' := c'.underlying)
      f.bordism g.bordism h.bordism)
    ⟨_, (matchesLagrangians_squareDiffeo (carriesLagrangian_sumAssoc f g h
    (isOrientationPreserving_associatorDiffeomorph a b c)
    (isOrientationPreserving_associatorDiffeomorph a' b' c'))),
      (Bordism.Iso.squareIso_eq _).symm⟩

/-- The square of the left unitor at a surface: an empty summand on the left is dropped.

-/
def leftUnitorSquare {a a' : SignatureBordismBicategory} (f : a ⟶ a') :
    BicatSquare (leftUnitorEquivalence a).hom (leftUnitorEquivalence a').hom
      (tensor.map (𝟙 emptyObj ×ₘ f)) f :=
  zeroIso (BordismBicategory.leftUnitorSquare (a := a.underlying) (a' := a'.underlying) f.bordism)
    ⟨_, (matchesLagrangians_squareDiffeo (carriesLagrangian_sumEmptyLeft f
    (𝟙 emptyObj) (isOrientationPreserving_leftUnitorDiffeomorph a)
    (isOrientationPreserving_leftUnitorDiffeomorph a'))),
      (Bordism.Iso.squareIso_eq _).symm⟩

/-- The square of the right unitor at a surface: an empty summand on the right is added.

-/
def rightUnitorSquare {a a' : SignatureBordismBicategory} (f : a ⟶ a') :
    BicatSquare (rightUnitorEquivalence a).hom (rightUnitorEquivalence a').hom f
      (tensor.map (f ×ₘ 𝟙 emptyObj)) :=
  zeroIso (BordismBicategory.rightUnitorSquare (a := a.underlying) (a' := a'.underlying) f.bordism)
    ⟨_, (matchesLagrangians_squareDiffeo (carriesLagrangian_sumEmpty f
    (𝟙 emptyObj) (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))
    (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))).invertSquare),
      (Bordism.Iso.squareIso_eq _).symm⟩

/-- The square of the exchange at two surfaces: the exchange of their disjoint union.

-/
def exchangeSquare {a a' b b' : SignatureBordismBicategory} (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare (exchange a b) (exchange a' b') (tensor.map (f ×ₘ g)) (tensor.map (g ×ₘ f)) :=
  zeroIso (BordismBicategory.exchangeSquare (a := a.underlying) (a' := a'.underlying)
      (b := b.underlying) (b' := b'.underlying) f.bordism g.bordism)
    ⟨_, (matchesLagrangians_squareDiffeo (carriesLagrangian_sumComm f g
    (isOrientationPreserving_exchangeDiffeomorph a b)
    (isOrientationPreserving_exchangeDiffeomorph a' b'))),
      (Bordism.Iso.squareIso_eq _).symm⟩

/-- Disjoint union makes the componentwise signature bordism bicategory carry the data of a
symmetric monoidal bicategory: the unit is the empty one-manifold, the associator, unitors and
braiding are the cylinders of the canonical diffeomorphisms, and their 2-cells have signature zero.
The laws are proved in `symmetricMonoidalBicategory`, whose data these are. The right unitor goes
from `A` to `A ⊔ ∅`. -/
instance (priority := low) symmetricMonoidalBicategoryData :
    SymmetricMonoidalBicategoryData SignatureBordismBicategory where
  unit := emptyObj
  tensor := tensor
  associator := associatorEquivalence
  associatorNat := associatorSquare
  leftUnitor := leftUnitorEquivalence
  leftUnitorNat := leftUnitorSquare
  rightUnitor := rightUnitorEquivalence
  rightUnitorNat := rightUnitorSquare
  braiding := exchange
  braidingNat := exchangeSquare
  pentagonator := pentagonatorIso
  middleUnit := middleUnitIso
  leftUnit := leftUnitIso
  rightUnit := rightUnitIso
  hexagonatorForward := hexagonatorForwardIso
  hexagonatorReverse := hexagonatorReverseIso
  syllepsis := syllepsisIso

end Canon.SignatureBordismBicategory

end
