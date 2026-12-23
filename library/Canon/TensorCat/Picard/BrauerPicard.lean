/-
The Brauer–Picard categorical group and its classifying simplicial set.
-/
import Canon.Lemmas.TensorCat.Picard.InverseUnits
import Canon.TensorCat.Picard.BimodClass
import Canon.TensorCat.BimoduleEquivalent
import Canon.TensorCat.TC.Adjunction
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The Brauer–Picard 2-group of a finite tensor category

* `TensorCat.FinBimodCat.IsInvertible M`: invertible bimodule categories.
* `TensorCat.BrauerPicardClasses k C`: invertible bimodule categories up to equivalence.
* `TensorCat.BrauerPicardPresentation k C P`: the monoidal category `P` is the categorical group
  of invertible bimodule categories.
* `TensorCat.brauerPicardSSet C`, `TensorCat.brauerPicardVertex C`: the classifying simplicial
  set of the Brauer–Picard 2-group and its base vertex.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}

/-- A bimodule category `M` over `C` on both sides is invertible when, for some bimodule category
`N`, both `M ⊠_C N` and `N ⊠_C M` are `C` as bimodule categories.

See more: egno-tensor-categories p.280
Convention: the inverse is any `N`, which is then equivalent to the opposite category of `M`; being equivalent to `C` is stated as `C` itself being the product, universal properties passing along equivalences. -/
def FinBimodCat.IsInvertible (M : FinBimodCat k C C) : Prop :=
  ∃ N : FinBimodCat k C C, Nonempty (Composite M N (regular C)) ∧
    Nonempty (Composite N M (regular C))

/-- The category `C` is an invertible bimodule category over itself. -/
theorem FinBimodCat.isInvertible_regular (C : FinTensorCat.{w, v, u} k) :
    (FinBimodCat.regular C).IsInvertible :=
  ⟨FinBimodCat.regular C, ⟨FinBimodCat.Composite.leftUnit _⟩,
    ⟨FinBimodCat.Composite.leftUnit _⟩⟩

open BimoduleCategory in
/-- The associativity isomorphism `(c ⊗ c') ⊙ m ≅ c ⊙ (c' ⊙ m)` of the unit laws
`(C ⊠ C) ⊠ M ≃ C ⊠ (C ⊠ M)`. -/
def BimodClass.leftUnitAssocIso (M : FinBimodCat k C C) :
    BimodClass.AssocIso (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
      (FinBimodCat.Composite.leftUnit M) (FinBimodCat.Composite.leftUnit M)
      (FinBimodCat.Composite.leftUnit M) where
  iso (a : C.carrier) (a' : C.carrier) m := αₗ a a' m
  iso_naturality {a₁ a₂} {a₃ a₄} {m m'} f g h := by
    have key : ∀ {b₁ b₂ b₃ b₄ : C.carrier} (f : b₁ ⟶ b₂) (g : b₃ ⟶ b₄),
        (f ▷ b₃ ≫ b₂ ◁ g) ⊵ₗ m ≫ (b₂ ⊗ b₄) ⊴ₗ h ≫ (αₗ b₂ b₄ m').hom =
          (αₗ b₁ b₃ m).hom ≫ f ⊵ₗ (b₃ ⊙ₗ m) ≫ b₂ ⊴ₗ (g ⊵ₗ m ≫ b₄ ⊴ₗ h) := by
      intro b₁ b₂ b₃ b₄ f g
      rw [← Category.assoc, ← MonoidalCategory.tensorHom_def, ← MonoidalLeftAction.actionHom_def,
        MonoidalLeftAction.actionAssocIso_hom_naturality, MonoidalLeftAction.actionHom_def f,
        MonoidalLeftAction.actionHom_def g]
    exact key f g
  iso_balancing_left (a : C.carrier) β (a' : C.carrier) m :=
    MonoidalLeftAction.associator_actionHom a β a' m
  iso_balancing_right (a : C.carrier) (a' : C.carrier) γ m := by
    change (α_ a a' γ).inv ⊵ₗ m ≫ (αₗ (a ⊗ a') γ m).hom ≫ (αₗ a a' (γ ⊙ₗ m)).hom =
      (αₗ a (a' ⊗ γ) m).hom ≫ a ⊴ₗ (αₗ a' γ m).hom
    rw [← MonoidalLeftAction.associator_actionHom,
      MonoidalLeftAction.inv_hom_actionHomLeft_assoc]
  iso_left (α : C.carrier) (a : C.carrier) (a' : C.carrier) m := by
    change (α_ α a a').hom ⊵ₗ m ≫ (αₗ α (a ⊗ a') m).hom ≫ α ⊴ₗ (αₗ a a' m).hom =
      (αₗ (α ⊗ a) a' m).hom ≫ (αₗ α a (a' ⊙ₗ m)).hom
    rw [MonoidalLeftAction.associator_actionHom]
  iso_right (a : C.carrier) (a' : C.carrier) m d := by
    change (middleAssocIso (a ⊗ a') m d).inv ≫ (αₗ a a' m).hom ⊵ᵣ d =
      (αₗ a a' (m ⊙ᵣ d)).hom ≫ a ⊴ₗ (middleAssocIso a' m d).inv ≫
        (middleAssocIso a (a' ⊙ₗ m) d).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, ← pentagon_left]
    simp [← MonoidalLeftAction.actionHomRight_comp_assoc]

section

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

variable (k C) in
/-- The Brauer–Picard categorical 2-group `BrPic(C)`, untruncated: the full part on the one
object `C` of the Brauer–Picard 3-groupoid. Its 1-morphisms are all invertible bimodule categories
over `C`, composed by `⊠_C`; its 2-morphisms are all equivalences between them and its 3-morphisms
all isomorphisms of those. The group of classes is `BrauerPicardClasses`, the categorical group
`BrauerPicardPresentation`.

See more: egno-tensor-categories p.282
See more: gjs-cyclic-extensions-fusion p.5
Convention: the untruncated 3-groupoid on `C` of both passages, objects not identified; products are given by universal properties; `C` is any finite tensor category, unit not asked simple; no exactness is asked, as invertible bimodule categories are always exact (semisimple over fusion ones). -/
def brauerPicardClass : BimodClass k C where
  Obj := { M : FinBimodCat k C C // M.IsInvertible }
  toBimod := Subtype.val
  unit := ⟨FinBimodCat.regular C, FinBimodCat.isInvertible_regular C⟩
  unit_isEquivalent :=
    ⟨𝟙 (FinBimodCat.regular C), inferInstanceAs (𝟭 C.carrier).IsEquivalence⟩
  IsHom F := F.toFunctor.IsEquivalence
  isEquivalence_of_isHom h := h
  isHom_id M := inferInstanceAs (𝟭 M.1.carrier).IsEquivalence
  isHom_comp {_ _ _ F F'} hF hF' := @Functor.isEquivalence_trans _ _ _ _ _ _ F.toFunctor
    F'.toFunctor hF hF'
  isHom_of_iso e h := @Functor.isEquivalence_of_iso _ _ _ _ _ _ (FinBimodCat.toFunctorIso e) h
  isHom_inverse {_ _ F _} _ η₁ η₂ := Functor.IsEquivalence.mk' F.toFunctor
    (FinBimodCat.toFunctorIso η₂).symm (FinBimodCat.toFunctorIso η₁)
  IsComposite _ := True
  exists_isComposite M N :=
    let c := EquivClassCat.prod ⟨M.1⟩ ⟨N.1⟩
    ⟨⟨_, EquivClassCat.exists_inverse_composite c M.2 N.2⟩, c, trivial⟩
  exists_inverse_obj M := by
    obtain ⟨N, ⟨c⟩, ⟨c'⟩⟩ := M.2
    exact ⟨⟨N, M.1, ⟨c'⟩, ⟨c⟩⟩, c, c', trivial, trivial⟩
  exists_leftUnit M := ⟨FinBimodCat.Composite.leftUnit M.1, trivial⟩
  exists_rightUnit M := ⟨FinBimodCat.Composite.rightUnit M.1, trivial⟩
  isComposite_postcomp _ _ := trivial
  isHom_of_isInduced {_ _ _ _ _ _ c c' F G H} _ _ hF hG h := by
    obtain ⟨K, hK, hKe⟩ := c.exists_isInduced_isEquivalence c' F G hF hG
    obtain ⟨e⟩ := FinBimodCat.Composite.IsInduced.iso_of_iso hK h (Iso.refl F) (Iso.refl G)
    exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ (FinBimodCat.toFunctorIso e) hKe
  isHom_of_isAssociator _ _ _ _ h := h.isEquivalence

variable (k C) in
/-- The underlying set of the Brauer–Picard group `BrPic(C)`, the automorphisms of `C` in the
Brauer–Picard groupoid: the invertible bimodule categories up to equivalence. Its multiplication,
the relative tensor product, is `BrauerPicardClasses.group` of
`Canon.TensorCat.Picard.BrauerPicardGroup`.

See more: egno-tensor-categories p.282
Convention: stated for every finite tensor category, with no exactness asked, as on this page; over a fusion category every invertible bimodule category is exact. -/
def BrauerPicardClasses :=
  Quot fun M N : (brauerPicardClass k C).Obj => M.1.IsEquivalent N.1

/-- The class of an invertible bimodule category. -/
def BrauerPicardClasses.mk (M : (brauerPicardClass k C).Obj) : BrauerPicardClasses k C :=
  Quot.mk _ M

variable (k C) in
/-- A presentation of the monoidal category `P` as the Brauer–Picard categorical group of `C`: the
part at `C` of the 2-groupoid to which the Brauer–Picard 3-groupoid is truncated. Objects name
invertible bimodule categories, every one up to equivalence; a morphism is an isomorphism class of
bimodule equivalences; the tensor product is `⊠_C`, with its associativity equivalences. The
isomorphisms of equivalences themselves are in the untruncated `brauerPicardClass`.

See more: egno-tensor-categories p.282
See more: bbcw-symmetry-fractionalization-defects p.164
Convention: truncated to a 2-groupoid, at `C`: isomorphic equivalences are one morphism (in full: `brauerPicardClass`); for any finite tensor category, fusion being the semisimple case; products by universal properties, so given up to monoidal equivalence; unitors unique up to a unique isomorphism of units. -/
abbrev BrauerPicardPresentation (P : Type*) [Category P] [MonoidalCategory P] :=
  (brauerPicardClass k C).GroupPresentation P

variable (C) in
/-- The classifying simplicial set of the 2-group `BrPic(C)`, the nerve of that monoidal
2-groupoid: an `n`-simplex has an invertible bimodule category on each pair of vertices `i ≤ j`,
a presentation of it as a composite on each triple, an associativity isomorphism on each
quadruple, and the pentagon holds on each quintuple.

See more: egno-tensor-categories p.282
Convention: the nerve is the one of pseudofunctors that need not be strictly unital, so it has many vertices, all joined by edges; it has the homotopy type of the classifying space. -/
def brauerPicardSSet : SSet :=
  (brauerPicardClass k C).sSet

variable (C) in
/-- The base vertex of the classifying simplicial set: the unit `C` with the tensor product as
composite and the associator of `C`.

See more: egno-tensor-categories p.282
Convention: the base point is this vertex, at the unit object. -/
def brauerPicardVertex : (brauerPicardSSet C).obj (Opposite.op (SimplexCategory.mk 0)) where
  edge _ _ _ := (brauerPicardClass k C).unit
  triangle _ _ := FinBimodCat.Composite.leftUnit _
  triangle_isComposite _ _ := trivial
  exists_unit _ := ⟨𝟙 (FinBimodCat.regular C), inferInstanceAs (𝟭 C.carrier).IsEquivalence,
    show (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)).IsInduced
        (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)) (𝟙 (FinBimodCat.regular C))
        (𝟙 (FinBimodCat.regular C)) (𝟙 (FinBimodCat.regular C)) from
      isInducedFunctor_id (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)).functor⟩
  tetrahedron _ _ _ := BimodClass.leftUnitAssocIso (FinBimodCat.regular C)
  pentagon _ _ _ _ (a : C.carrier) (b : C.carrier) (c : C.carrier) (d : C.carrier) :=
    (MonoidalCategory.pentagon a b c d).symm

end

end TensorCat

end
