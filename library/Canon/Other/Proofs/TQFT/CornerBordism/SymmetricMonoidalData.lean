import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Data
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Projection
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SumUnitor
import Canon.Other.Proofs.TQFT.BordismCategory
import Canon.Other.Proofs.TQFT.CornerBordism.Cylinders
import Canon.Other.Proofs.TQFT.CornerBordism.Square
import Canon.Other.Proofs.TQFT.CornerBordism.Tensor

/-!
# Disjoint union as a symmetric monoidal product on bordisms with corners

The data of the symmetric monoidal bicategory of bordisms with corners. The tensor product is
disjoint union, the unit the empty manifold, and the associator, the unitors and the braiding are
the cylinders of the canonical diffeomorphisms of disjoint unions.

## Main definitions

* `Canon.BordismBicategory.symmetricMonoidalBicategoryData`.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.BordismBicategory

open Bicategory CategoryTheory.Prod

variable {d : ℕ}

/-- The object of the empty manifold. -/
abbrev emptyObj (d : ℕ) : BordismBicategory d := ⟨ClosedOrientedManifold.empty d⟩

/-- The object of a disjoint union. -/
abbrev sumObj (A B : BordismBicategory d) : BordismBicategory d :=
  ⟨A.manifold.disjointUnion B.manifold⟩

variable {A A' A'' B B' B'' C : BordismBicategory d}

/-- The diffeomorphism `(A ⊔ B) ⊔ C → A ⊔ (B ⊔ C)`. -/
abbrev associatorDiffeomorph (A B C : BordismBicategory d) :
    (sumObj (sumObj A B) C).manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯
      (sumObj A (sumObj B C)).manifold.carrier :=
  Diffeomorph.sumAssoc (𝓡 d) A.manifold.carrier ∞ B.manifold.carrier C.manifold.carrier

theorem isOrientationPreserving_associatorDiffeomorph (A B C : BordismBicategory d) :
    IsOrientationPreserving (sumObj (sumObj A B) C).manifold.orientation
      (sumObj A (sumObj B C)).manifold.orientation (associatorDiffeomorph A B C) :=
  isOrientationPreserving_sumAssoc _ _ _ (n := ∞) (by simp)

/-- The diffeomorphism `∅ ⊔ A → A`. -/
abbrev leftUnitorDiffeomorph (A : BordismBicategory d) :
    (sumObj (emptyObj d) A).manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ A.manifold.carrier :=
  (Diffeomorph.sumComm (𝓡 d) (ClosedOrientedManifold.empty d).carrier ∞ _).trans
    (Diffeomorph.sumEmpty (𝓡 d) A.manifold.carrier ∞)

theorem isOrientationPreserving_leftUnitorDiffeomorph (A : BordismBicategory d) :
    IsOrientationPreserving (sumObj (emptyObj d) A).manifold.orientation A.manifold.orientation
      (leftUnitorDiffeomorph A) :=
  IsOrientationPreserving.trans_diffeomorph
    (X := (ClosedOrientedManifold.empty d).disjointUnion A.manifold)
    (Y := A.manifold.disjointUnion (ClosedOrientedManifold.empty d)) (Z := A.manifold)
    (isOrientationPreserving_sumComm _ _ (n := ∞))
    (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))

/-- The diffeomorphism `A → A ⊔ ∅`. -/
abbrev rightUnitorDiffeomorph (A : BordismBicategory d) :
    A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ (sumObj A (emptyObj d)).manifold.carrier :=
  (Diffeomorph.sumEmpty (𝓡 d) A.manifold.carrier ∞).symm

theorem isOrientationPreserving_rightUnitorDiffeomorph (A : BordismBicategory d) :
    IsOrientationPreserving A.manifold.orientation (sumObj A (emptyObj d)).manifold.orientation
      (rightUnitorDiffeomorph A) :=
  IsOrientationPreserving.symm_diffeomorph
    (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))

/-- The diffeomorphism `A ⊔ B → B ⊔ A`. -/
abbrev exchangeDiffeomorph (A B : BordismBicategory d) :
    (sumObj A B).manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ (sumObj B A).manifold.carrier :=
  Diffeomorph.sumComm (𝓡 d) A.manifold.carrier ∞ B.manifold.carrier

theorem isOrientationPreserving_exchangeDiffeomorph (A B : BordismBicategory d) :
    IsOrientationPreserving (sumObj A B).manifold.orientation (sumObj B A).manifold.orientation
      (exchangeDiffeomorph A B) :=
  isOrientationPreserving_sumComm _ _ (n := ∞)

theorem isOrientationPreserving_sumCongr
    {φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ A'.manifold.carrier}
    (hφ : IsOrientationPreserving A.manifold.orientation A'.manifold.orientation φ)
    {ψ : B.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B'.manifold.carrier}
    (hψ : IsOrientationPreserving B.manifold.orientation B'.manifold.orientation ψ) :
    IsOrientationPreserving (sumObj A B).manifold.orientation (sumObj A' B').manifold.orientation
      (φ.sumCongr ψ) :=
  hφ.sumMap hψ (φ.mdifferentiable (by simp)) (ψ.mdifferentiable (by simp))

/-- Two cylinders compose to the cylinder of any diffeomorphism with the composite values. -/
def cylinderPathIso (φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ A'.manifold.carrier)
    (hφ : IsOrientationPreserving A.manifold.orientation A'.manifold.orientation φ)
    (ψ : A'.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ A''.manifold.carrier)
    (hψ : IsOrientationPreserving A'.manifold.orientation A''.manifold.orientation ψ)
    (ξ : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ A''.manifold.carrier)
    (hξ : IsOrientationPreserving A.manifold.orientation A''.manifold.orientation ξ)
    (h : ∀ x, ψ (φ x) = ξ x) : cylinderHom φ hφ ≫ cylinderHom ψ hψ ≅ cylinderHom ξ hξ :=
  Bordism.Iso.targetShiftIso (W := Bordism.cylinder φ hφ) (hψ := hψ) (V := Bordism.cylinder ξ hξ)
    ⟨Diffeomorph.refl (collarModel d) (A.manifold.carrier × Set.Icc (0 : ℝ) 1) ∞,
      isOrientationPreserving_id _, fun _ ↦ .rfl, fun _ ↦ Filter.Eventually.of_forall fun p ↦
        congrArg (fun x ↦ Manifold.cylinderCollarTop A.manifold.carrier (x, p.2))
          (φ.symm_apply_eq.2
            (ψ.symm_apply_eq.2 ((h _).trans (ξ.apply_symm_apply p.1)).symm))⟩

/-- A diffeomorphism out of a disjoint union of bordisms, as a 2-morphism out of their product. -/
abbrev promoteSum {f : A ⟶ A'} {g : B ⟶ B'} {W : sumObj A B ⟶ sumObj A' B'}
    (θ : Bordism.Iso (Bordism.sum f g) W) : tensor.map (f ×ₘ g) ≅ W :=
  θ.toCategoryIso

/-- A diffeomorphism of bordisms over two diffeomorphisms of their ends, as a square whose sides
are the cylinders of these. -/
abbrev promoteSquare {α : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B.manifold.carrier}
    {hα : IsOrientationPreserving A.manifold.orientation B.manifold.orientation α}
    {β : A'.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B'.manifold.carrier}
    {hβ : IsOrientationPreserving A'.manifold.orientation B'.manifold.orientation β}
    {f : A ⟶ A'} {g : B ⟶ B'}
    (Φ : Bordism.Iso (Bordism.postcomp f β hβ) (Bordism.precomp α hα g)) :
    BicatSquare (cylinderHom α hα) (cylinderHom β hβ) f g :=
  Bordism.Iso.squareIso Φ

/-- The disjoint union of two cylinders is the cylinder of the disjoint union, as 1-morphisms.
-/
abbrev cylinderSumIso (φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ A'.manifold.carrier)
    (hφ : IsOrientationPreserving A.manifold.orientation A'.manifold.orientation φ)
    (ψ : B.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B'.manifold.carrier)
    (hψ : IsOrientationPreserving B.manifold.orientation B'.manifold.orientation ψ) :
    tensor.map (cylinderHom φ hφ ×ₘ cylinderHom ψ hψ) ≅
      cylinderHom (A := sumObj A B) (B := sumObj A' B') (φ.sumCongr ψ)
        (isOrientationPreserving_sumCongr hφ hψ) :=
  promoteSum (Bordism.Iso.cylinderSum φ hφ ψ hψ _).symm

/-- Disjoint union is associative up to the cylinder of the canonical diffeomorphism. -/
def associatorEquivalence (A B C : BordismBicategory d) :
    sumObj (sumObj A B) C ≌ sumObj A (sumObj B C) :=
  cylinderEquivalence (associatorDiffeomorph A B C)
    (isOrientationPreserving_associatorDiffeomorph A B C)

/-- The empty manifold is a unit on the left up to the cylinder of the canonical diffeomorphism. -/
def leftUnitorEquivalence (A : BordismBicategory d) : sumObj (emptyObj d) A ≌ A :=
  cylinderEquivalence (leftUnitorDiffeomorph A) (isOrientationPreserving_leftUnitorDiffeomorph A)

/-- The empty manifold is a unit on the right up to the cylinder of the canonical diffeomorphism. -/
def rightUnitorEquivalence (A : BordismBicategory d) : A ≌ sumObj A (emptyObj d) :=
  cylinderEquivalence (rightUnitorDiffeomorph A) (isOrientationPreserving_rightUnitorDiffeomorph A)

/-- The exchange of the two summands of a disjoint union, as a cylinder. -/
def exchange (A B : BordismBicategory d) : sumObj A B ⟶ sumObj B A :=
  cylinderHom (exchangeDiffeomorph A B) (isOrientationPreserving_exchangeDiffeomorph A B)

/-- The pentagonator: both ways of rebracketing four summands are the cylinder of one
diffeomorphism. -/
def pentagonatorIso (a b c e : BordismBicategory d) :
    tensor.map ((associatorEquivalence a b c).hom ×ₘ 𝟙 e) ≫
        (associatorEquivalence a (sumObj b c) e).hom ≫
        tensor.map (𝟙 a ×ₘ (associatorEquivalence b c e).hom) ≅
      (associatorEquivalence (sumObj a b) c e).hom ≫
        (associatorEquivalence a b (sumObj c e)).hom :=
  let hα := isOrientationPreserving_associatorDiffeomorph (d := d)
  whiskerRightIso (cylinderSumIso _ (hα a b c)
      (Diffeomorph.refl (𝓡 d) e.manifold.carrier ∞) (isOrientationPreserving_id _)) _ ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (cylinderSumIso
      (Diffeomorph.refl (𝓡 d) a.manifold.carrier ∞) (isOrientationPreserving_id _) _ (hα b c e))) ≪≫
    whiskerLeftIso _ (cylinderPathIso _ (hα a (sumObj b c) e) _
      (isOrientationPreserving_sumCongr (isOrientationPreserving_id _) (hα b c e))
      _ _ fun _ ↦ rfl) ≪≫
    cylinderPathIso _ (isOrientationPreserving_sumCongr (hα a b c) (isOrientationPreserving_id _)) _
      (IsOrientationPreserving.trans_diffeomorph (hα a (sumObj b c) e)
        (isOrientationPreserving_sumCongr (isOrientationPreserving_id _) (hα b c e)))
      ((associatorDiffeomorph (sumObj a b) c e).trans (associatorDiffeomorph a b (sumObj c e)))
      (IsOrientationPreserving.trans_diffeomorph (hα (sumObj a b) c e) (hα a b (sumObj c e)))
      (fun x ↦ by rcases x with ((x | x) | x) | x <;> rfl) ≪≫
    (cylinderPathIso _ (hα (sumObj a b) c e) _ (hα a b (sumObj c e)) _ _ fun _ ↦ rfl).symm

/-- The middle unit 2-cell: removing an empty middle summand either way is the identity. -/
def middleUnitIso (a b : BordismBicategory d) :
    tensor.map ((rightUnitorEquivalence a).hom ×ₘ 𝟙 b) ≫
        (associatorEquivalence a (emptyObj d) b).hom ≫
        tensor.map (𝟙 a ×ₘ (leftUnitorEquivalence b).hom) ≅ 𝟙 (sumObj a b) :=
  let hr := isOrientationPreserving_rightUnitorDiffeomorph a
  let hl := isOrientationPreserving_leftUnitorDiffeomorph b
  whiskerRightIso (cylinderSumIso _ hr
      (Diffeomorph.refl (𝓡 d) b.manifold.carrier ∞) (isOrientationPreserving_id _)) _ ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (cylinderSumIso
      (Diffeomorph.refl (𝓡 d) a.manifold.carrier ∞) (isOrientationPreserving_id _) _ hl)) ≪≫
    whiskerLeftIso _ (cylinderPathIso _
      (isOrientationPreserving_associatorDiffeomorph a (emptyObj d) b) _
      (isOrientationPreserving_sumCongr (isOrientationPreserving_id _) hl) _ _ fun _ ↦ rfl) ≪≫
    cylinderPathIso _ (isOrientationPreserving_sumCongr hr (isOrientationPreserving_id _)) _
      (IsOrientationPreserving.trans_diffeomorph
        (isOrientationPreserving_associatorDiffeomorph a (emptyObj d) b)
        (isOrientationPreserving_sumCongr (isOrientationPreserving_id _) hl))
      (Diffeomorph.refl (𝓡 d) _ ∞) (isOrientationPreserving_id _)
      (fun x ↦ by rcases x with x | x <;> rfl)

/-- The left unit 2-cell. -/
def leftUnitIso (a b : BordismBicategory d) :
    tensor.map ((leftUnitorEquivalence a).hom ×ₘ 𝟙 b) ≅
      (associatorEquivalence (emptyObj d) a b).hom ≫ (leftUnitorEquivalence (sumObj a b)).hom :=
  cylinderSumIso _ (isOrientationPreserving_leftUnitorDiffeomorph a)
      (Diffeomorph.refl (𝓡 d) b.manifold.carrier ∞) (isOrientationPreserving_id _) ≪≫
    (cylinderPathIso _ (isOrientationPreserving_associatorDiffeomorph (emptyObj d) a b)
      _ (isOrientationPreserving_leftUnitorDiffeomorph (sumObj a b)) _
      (isOrientationPreserving_sumCongr (isOrientationPreserving_leftUnitorDiffeomorph a)
        (isOrientationPreserving_id _))
      (fun x ↦ by
        rcases x with (x | x) | x
        · exact isEmptyElim (α := (ClosedOrientedManifold.empty d).carrier) x
        · rfl
        · rfl)).symm

/-- The right unit 2-cell. -/
def rightUnitIso (a b : BordismBicategory d) :
    tensor.map (𝟙 a ×ₘ (rightUnitorEquivalence b).hom) ≅
      (rightUnitorEquivalence (sumObj a b)).hom ≫ (associatorEquivalence a b (emptyObj d)).hom :=
  cylinderSumIso
      (Diffeomorph.refl (𝓡 d) a.manifold.carrier ∞) (isOrientationPreserving_id _) _
      (isOrientationPreserving_rightUnitorDiffeomorph b) ≪≫
    (cylinderPathIso _ (isOrientationPreserving_rightUnitorDiffeomorph (sumObj a b))
      _ (isOrientationPreserving_associatorDiffeomorph a b (emptyObj d)) _
      (isOrientationPreserving_sumCongr (isOrientationPreserving_id _)
        (isOrientationPreserving_rightUnitorDiffeomorph b))
      (fun x ↦ by rcases x with x | x <;> rfl)).symm

/-- The hexagonator moving one summand past two. -/
def hexagonatorForwardIso (a b c : BordismBicategory d) :
    (associatorEquivalence a b c).hom ≫ exchange a (sumObj b c) ≫
        (associatorEquivalence b c a).hom ≅
      tensor.map (exchange a b ×ₘ 𝟙 c) ≫ (associatorEquivalence b a c).hom ≫
        tensor.map (𝟙 b ×ₘ exchange a c) :=
  let hα := isOrientationPreserving_associatorDiffeomorph (d := d)
  let hβ := isOrientationPreserving_exchangeDiffeomorph (d := d)
  let hξ := IsOrientationPreserving.trans_diffeomorph (hα a b c)
    (IsOrientationPreserving.trans_diffeomorph (hβ a (sumObj b c)) (hα b c a))
  whiskerLeftIso _ (cylinderPathIso _ (hβ a (sumObj b c)) _ (hα b c a) _ _ fun _ ↦ rfl) ≪≫
    cylinderPathIso _ (hα a b c) _
      (IsOrientationPreserving.trans_diffeomorph (hβ a (sumObj b c)) (hα b c a))
      _ hξ (fun _ ↦ rfl) ≪≫
    (whiskerRightIso (cylinderSumIso _ (hβ a b)
      (Diffeomorph.refl (𝓡 d) c.manifold.carrier ∞) (isOrientationPreserving_id _)) _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (cylinderSumIso
      (Diffeomorph.refl (𝓡 d) b.manifold.carrier ∞) (isOrientationPreserving_id _) _ (hβ a c))) ≪≫
      whiskerLeftIso _ (cylinderPathIso _ (hα b a c) _
        (isOrientationPreserving_sumCongr (isOrientationPreserving_id _) (hβ a c))
        _ _ fun _ ↦ rfl) ≪≫
      cylinderPathIso _ (isOrientationPreserving_sumCongr (hβ a b) (isOrientationPreserving_id _)) _
        (IsOrientationPreserving.trans_diffeomorph (hα b a c)
          (isOrientationPreserving_sumCongr (isOrientationPreserving_id _) (hβ a c)))
        _ hξ (fun x ↦ by rcases x with (x | x) | x <;> rfl)).symm

/-- The hexagonator moving two summands past one. -/
def hexagonatorReverseIso (a b c : BordismBicategory d) :
    (associatorEquivalence a b c).inv ≫ exchange (sumObj a b) c ≫
        (associatorEquivalence c a b).inv ≅
      tensor.map (𝟙 a ×ₘ exchange b c) ≫ (associatorEquivalence a c b).inv ≫
        tensor.map (exchange a c ×ₘ 𝟙 b) :=
  let hα := fun p q r : BordismBicategory d ↦
    IsOrientationPreserving.symm_diffeomorph (isOrientationPreserving_associatorDiffeomorph p q r)
  let hβ := isOrientationPreserving_exchangeDiffeomorph (d := d)
  let hξ := IsOrientationPreserving.trans_diffeomorph (hα a b c)
    (IsOrientationPreserving.trans_diffeomorph (hβ (sumObj a b) c) (hα c a b))
  whiskerLeftIso _ (cylinderPathIso _ (hβ (sumObj a b) c) _ (hα c a b) _ _ fun _ ↦ rfl) ≪≫
    cylinderPathIso _ (hα a b c) _
      (IsOrientationPreserving.trans_diffeomorph (hβ (sumObj a b) c) (hα c a b))
      _ hξ (fun _ ↦ rfl) ≪≫
    (whiskerRightIso (cylinderSumIso
      (Diffeomorph.refl (𝓡 d) a.manifold.carrier ∞) (isOrientationPreserving_id _) _ (hβ b c)) _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (cylinderSumIso _ (hβ a c)
      (Diffeomorph.refl (𝓡 d) b.manifold.carrier ∞) (isOrientationPreserving_id _))) ≪≫
      whiskerLeftIso _ (cylinderPathIso _ (hα a c b) _
        (isOrientationPreserving_sumCongr (hβ a c) (isOrientationPreserving_id _))
        _ _ fun _ ↦ rfl) ≪≫
      cylinderPathIso _ (isOrientationPreserving_sumCongr (isOrientationPreserving_id _) (hβ b c)) _
        (IsOrientationPreserving.trans_diffeomorph (hα a c b)
          (isOrientationPreserving_sumCongr (hβ a c) (isOrientationPreserving_id _)))
        _ hξ (fun x ↦ by rcases x with x | x | x <;> rfl)).symm

/-- The syllepsis: exchanging twice is the identity. -/
def syllepsisIso (a b : BordismBicategory d) : 𝟙 (sumObj a b) ≅ exchange a b ≫ exchange b a :=
  (cylinderPathIso _ (isOrientationPreserving_exchangeDiffeomorph a b)
    _ (isOrientationPreserving_exchangeDiffeomorph b a)
    (Diffeomorph.refl (𝓡 d) (sumObj a b).manifold.carrier ∞) (isOrientationPreserving_id _)
    (fun x ↦ by rcases x with x | x <;> rfl)).symm

/-- The square of the associator at three bordisms: the reassociation of their disjoint unions.
-/
def associatorSquare {a a' b b' c c' : BordismBicategory d} (f : a ⟶ a') (g : b ⟶ b')
    (h : c ⟶ c') :
    BicatSquare (associatorEquivalence a b c).hom (associatorEquivalence a' b' c').hom
      (tensor.map ((tensor.map (f ×ₘ g)) ×ₘ h)) (tensor.map (f ×ₘ (tensor.map (g ×ₘ h)))) :=
  promoteSquare (Bordism.Iso.sumAssoc f g h
    (isOrientationPreserving_associatorDiffeomorph a b c)
    (isOrientationPreserving_associatorDiffeomorph a' b' c'))

/-- The square of the left unitor at a bordism: an empty summand on the left is dropped.
-/
def leftUnitorSquare {a a' : BordismBicategory d} (f : a ⟶ a') :
    BicatSquare (leftUnitorEquivalence a).hom (leftUnitorEquivalence a').hom
      (tensor.map (𝟙 (emptyObj d) ×ₘ f)) f :=
  promoteSquare (Bordism.Iso.sumEmptyLeft (Bord.emptyCylinder d) f
    (isOrientationPreserving_leftUnitorDiffeomorph a)
    (isOrientationPreserving_leftUnitorDiffeomorph a'))

/-- The square of the right unitor at a bordism: an empty summand on the right is added.
-/
def rightUnitorSquare {a a' : BordismBicategory d} (f : a ⟶ a') :
    BicatSquare (rightUnitorEquivalence a).hom (rightUnitorEquivalence a').hom f
      (tensor.map (f ×ₘ 𝟙 (emptyObj d))) :=
  promoteSquare
    (Bordism.Iso.invertSquare (Bordism.Iso.sumEmpty f (Bord.emptyCylinder d)
      (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))
      (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))))

/-- The square of the exchange at two bordisms: the exchange of their disjoint union.
-/
def exchangeSquare {a a' b b' : BordismBicategory d} (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare (exchange a b) (exchange a' b') (tensor.map (f ×ₘ g)) (tensor.map (g ×ₘ f)) :=
  promoteSquare (Bordism.Iso.sumComm f g
    (isOrientationPreserving_exchangeDiffeomorph a b)
    (isOrientationPreserving_exchangeDiffeomorph a' b'))

/-- Disjoint union makes the bicategory of bordisms carry the data of a symmetric monoidal
bicategory: the unit is the empty manifold, the associator, unitors and braiding are the cylinders
of the canonical diffeomorphisms, and their 2-cells come from the canonical diffeomorphisms of
bordisms. The laws are proved in `symmetricMonoidalBicategory`, whose data these are; the right
unitor goes from `A` to `A ⊔ ∅`. -/
@[implicit_reducible, instance low] def symmetricMonoidalBicategoryData :
    SymmetricMonoidalBicategoryData (BordismBicategory d) where
  unit := emptyObj d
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

end Canon.BordismBicategory

end
