/-
Tests for invertible bimodule categories and the Brauer–Picard classifying simplicial set.
-/
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.BrauerPicard
import Canon.Lemmas.FurtherTheory.InvertibleExact
import Canon.Lemmas.FusionFieldTheory.Converse.VectInvertibleBimod
import Canon.Lemmas.TensorCat.CommModules.Cells
import Canon.Lemmas.TensorCat.InducedPostcomp
import Canon.Lemmas.TensorCat.ModuleCategoryInstances
import Canon.Lemmas.TensorCat.Picard.InvertibleBimodule
import Canon.Lemmas.TensorCat.Picard.InvertibleSemisimple
import Canon.Lemmas.TensorCat.Picard.Nerve.Homotopy
import Canon.Lemmas.TensorCat.Picard.Nerve.Kan
import Canon.Lemmas.TensorCat.Picard.Nerve.SphereClasses
import Canon.Lemmas.TensorCat.Picard.Nerve.SphereTwist
import Canon.Lemmas.TensorCat.Picard.PresentationUnique
import Canon.Lemmas.TensorCat.Picard.ScalarAutomorphisms
import Canon.Lemmas.TensorCat.Picard.UnitAutomorphisms
import Canon.Lemmas.TensorCat.Picard.Presentation
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.ZeroBimodule
import Canon.Published5.PicardTwoGroup
import Canon.TensorCat.Picard.BrauerPicard
import Canon.TensorCat.RelativeDeligne.Sanity
import Canon.TensorCat.TC.Composite.Sanity
import Canon.TensorCat.TC.Vect
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the Brauer–Picard 2-group

* `C` is invertible and the zero bimodule category is not. Over the lines of `ℤ/3` an invertible
  bimodule category is not equivalent to the regular one.
* Over the vector spaces two copies of them are not invertible, and up to equivalence only the
  regular bimodule category is.
* Every finite tensor category has a presentation; in any presentation a composite of the
  categories named by `X` and `Y` is the category named by `X ⊗ Y`.
* The zero functor from `C` to itself is not allowed: only equivalences are.
* An equivalence class that a presentation names is invertible, and every invertible bimodule
  category is named.
* A presentation is the truncation of the 3-groupoid: isomorphic equivalences are one morphism,
  and what is forgotten of each is its automorphisms, the units of the field. Its objects up to
  isomorphism are the Brauer–Picard classes, not all of one class over the lines of `ℤ/3`, and the
  automorphisms of its unit are the invertible objects of the centre.
* Over a fusion category every object of the class is semisimple and an exact module category,
  and two presentations are monoidally equivalent. The classes of objects form the group of
  braided autoequivalences of the centre.
* The nerve is a Kan complex, any two vertices are joined by an edge, and its homotopy groups at
  the base vertex are `BrPic(C)`, the invertible objects of `Z(C)`, the units of the field and
  then nothing.
* Over `Vect ℂ` the third homotopy group at the base vertex is not trivial, so the nerve is not
  that of the group of classes.
* A simplex of dimension three is not determined by its faces: the isomorphisms of equivalences
  are remembered, so the nerve is not truncated.
* The category of types is not presented: it has more morphisms than there are bimodule functors.
* The vertex has edge `C`; every edge of the nerve is an invertible bimodule category.
* The objects of the class are exactly the exact invertible bimodule categories, and its arrows
  and its products determine each other: neither can be cut down alone.
* With the tensor product as composite the pentagon allows only the associator of `C`: a scaled
  one is rejected, and the base vertex is the only vertex with its edge and composite.
* Changing the associator by a coboundary gives a second edge over the base vertex with the
  same end points.
* For a braided fusion category the nerve of the Picard 2-group lies in this nerve.
-/

noncomputable section

namespace TensorCat.BrauerPicardSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] (C : FinTensorCat.{w, v, u} k)

/-- The category itself is invertible. -/
theorem regular_isInvertible : (FinBimodCat.regular C).IsInvertible :=
  FinBimodCat.isInvertible_regular C

/-- A bimodule category all of whose objects vanish is not invertible. -/
theorem not_isInvertible_of_isZero (hC : ¬ IsZero (𝟙_ C.carrier)) (M : FinBimodCat k C C)
    (hM : ∀ m : M.carrier, IsZero m) : ¬ M.IsInvertible := by
  rintro ⟨N, ⟨c⟩, -⟩
  exact hC (RelativeDeligneSanity.isZero_of_forall_isZero_left c.isRelativeDeligneProduct hM _)

/-- The zero bimodule category over finite-dimensional vector spaces is not invertible. -/
theorem not_isInvertible_zero (k : Type w) [Field k] :
    ¬ (FinBimodCat.zero (FinTensorCat.vect k) (FinTensorCat.vect k)).IsInvertible :=
  not_isInvertible_of_isZero _ (FinBimodCat.not_isZero_tensorUnit_vect k) _
    FinBimodCat.zero_isZero

/-- Multiplication by an element of a commutative algebra `A`, on the identity functor of the
bimodule category of `A`-modules over the vector spaces. -/
def multiplication (k : Type w) [Field k] (A : Type w) [CommRing A] [Algebra k A]
    [Module.Finite k A] (a : A) :
    𝟙 (CommModules.commBimod k k k A) ⟶ 𝟙 (CommModules.commBimod k k k A) :=
  let η (m : FGModuleCat.{w} A) : m ⟶ m :=
    ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.lsmul A m a))
  have h (m : FGModuleCat.{w} A) (c : FGModuleCat.{w} k) :
      𝟙 _ ≫ η (CommModules.actObj k m c) = CommModules.actHom k (η m) (𝟙 c) ≫ 𝟙 _ :=
    (Category.id_comp _).trans ((CommModules.actObj_hom_ext k fun _ _ => rfl).trans
      (Category.comp_id _).symm)
  ⟨⟨η, fun (m : FGModuleCat.{w} A) (n : FGModuleCat.{w} A) (f : m ⟶ n) =>
      show f ≫ η n = η m ≫ f from
        FGModuleCat.hom_ext (LinearMap.ext fun x => (f.hom.hom.map_smul a x).symm)⟩,
    fun (c : FGModuleCat.{w} k) (m : FGModuleCat.{w} A) => h m c,
    fun (m : FGModuleCat.{w} A) (c : FGModuleCat.{w} k) => h m c⟩

/-- Two copies of the vector spaces are not invertible over the vector spaces: their identity
functor has endomorphisms that are not scalars. -/
theorem not_isInvertible_two : ¬ (CommModules.commBimod ℂ ℂ ℂ (ℂ × ℂ)).IsInvertible := by
  intro h
  have : Simple (𝟙_ (CommModules.commAlg ℂ ℂ).carrier) :=
    inferInstanceAs (Simple (𝟙_ (FGModuleCat.{0} ℂ)))
  obtain ⟨a, ha⟩ := h.exists_eq_smul_id (multiplication ℂ (ℂ × ℂ) (1, 0))
  let m : FGModuleCat.{0} (ℂ × ℂ) := FGModuleCat.of (ℂ × ℂ) (ℂ × ℂ)
  have h' : ((1, 0) : ℂ × ℂ) • ((1, 1) : ℂ × ℂ) = a • ((1, 1) : ℂ × ℂ) :=
    congrArg (fun f : m ⟶ m => f.hom.hom (1, 1)) (ha m)
  simpa using (congrArg Prod.fst h').trans (congrArg Prod.snd h').symm

/-- Invertible does not mean regular: the lines of `ℤ/3` have another invertible bimodule
category, induced by inversion of the group. -/
theorem exists_isInvertible_not_regular :
    ∃ M : FinBimodCat ℂ InversionExample.lines InversionExample.lines,
      M.IsInvertible ∧ ¬ M.IsEquivalent (FinBimodCat.regular InversionExample.lines) :=
  InversionExample.exists_isInvertible_not_isEquivalent_regular

/-- The categorical group `BrPic(C)` exists for every finite tensor category. -/
theorem exists_presentation {k : Type u} [Field k] (C : FinTensorCat.{u, u, u + 1} k) :
    ∃ (P : Type (u + 2)) (_ : Category.{u + 2} P) (_ : MonoidalCategory P),
      IsCategoricalGroup P ∧ Nonempty (BrauerPicardPresentation k C P) :=
  exists_brauerPicardPresentation C

/-- One Brauer–Picard class means equivalent bimodule categories. -/
theorem classes_mk_eq_mk_iff {k : Type u} [Field k] {C : FinTensorCat.{u, u, u + 1} k}
    (M N : (brauerPicardClass k C).Obj) :
    BrauerPicardClasses.mk M = BrauerPicardClasses.mk N ↔ M.1.IsEquivalent N.1 := by
  let f : BrauerPicardClasses k C → Skeleton (EquivClassCat C C) :=
    Quot.lift (fun L => toSkeleton ⟨L.1⟩) fun L L' ⟨F, hF⟩ => _root_.Quotient.sound
      ⟨asIso (EquivClassCat.homMk (M := ⟨L.1⟩) (N := ⟨L'.1⟩) F hF)⟩
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  obtain ⟨e⟩ := _root_.Quotient.exact (congrArg f h)
  exact ⟨EquivClassCat.rep e.hom, EquivClassCat.Class.rep_isEquivalence e.hom⟩

/-- Over an algebraically closed field the vector spaces have one Brauer–Picard class. -/
theorem subsingleton_classes_vect (k : Type w) [Field k] [IsAlgClosed k] :
    Subsingleton (BrauerPicardClasses k (FinTensorCat.vect k)) := by
  have key (M : (brauerPicardClass k (FinTensorCat.vect k)).Obj) : BrauerPicardClasses.mk M =
      BrauerPicardClasses.mk ⟨FinBimodCat.regular _, FinBimodCat.isInvertible_regular _⟩ := by
    obtain ⟨N, ⟨c⟩, -⟩ := M.2
    have : IsSemisimple M.1.carrier := M.2.isSemisimple fgModuleCat_isFusion
    obtain ⟨e⟩ := FusionFieldTheory.nonempty_equivalence_regular_of_composite c
      (Bicategory.Equivalence.id _)
    exact (Quot.sound ⟨e.hom, FinBimodCat.isEquivalence_of_equivalence e⟩).symm
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind with | _ M => ?_
  induction b using Quot.ind with | _ N => ?_
  exact (key M).trans (key N).symm

/-- The lines of `ℤ/3` have two Brauer–Picard classes. -/
theorem classes_exists_ne :
    ∃ x y : BrauerPicardClasses ℂ InversionExample.lines, x ≠ y := by
  obtain ⟨M, hM, hne⟩ := InversionExample.exists_isInvertible_not_isEquivalent_regular
  exact ⟨BrauerPicardClasses.mk ⟨M, hM⟩, BrauerPicardClasses.mk (brauerPicardClass ℂ _).unit,
    fun h => hne ((classes_mk_eq_mk_iff ⟨M, hM⟩ (brauerPicardClass ℂ _).unit).1 h)⟩

/-- In a presentation `X ⊗ Y` names the relative tensor product: every composite of the categories
named by `X` and `Y` is equivalent to the category named by `X ⊗ Y`. -/
theorem exists_isEquivalence_of_composite {k : Type} [Field k] (C : FinTensorCat.{0, 0, 1} k)
    {P : Type 2} [Category.{2} P] [MonoidalCategory P] (d : BrauerPicardPresentation k C P)
    (X Y : P) {M : FinBimodCat k C C}
    (c : FinBimodCat.Composite ((brauerPicardClass k C).toBimod (d.obj X))
      ((brauerPicardClass k C).toBimod (d.obj Y)) M) :
    ∃ F : (brauerPicardClass k C).toBimod (d.obj (X ⊗ Y)) ⟶ M, F.toFunctor.IsEquivalence := by
  obtain ⟨H, -, hH⟩ := (d.tensor X Y).exists_isInduced_isEquivalence c (𝟙 _) (𝟙 _)
    ((brauerPicardClass k C).isHom_id (d.obj X)) ((brauerPicardClass k C).isHom_id (d.obj Y))
  exact ⟨H, hH⟩

variable {k : Type w} [Field k] (C : FinTensorCat.{w, w, w + 1} k)

/-- The unit object of a presented category names `C` itself. -/
theorem exists_isEquivalence_regular_of_unit {P : Type*} [Category P] [MonoidalCategory P]
    (d : BrauerPicardPresentation k C P) :
    ∃ F : (brauerPicardClass k C).toBimod (d.obj (𝟙_ P)) ⟶ FinBimodCat.regular C,
      F.toFunctor.IsEquivalence := by
  obtain ⟨F, hF⟩ := d.exists_unit
  exact ⟨F, hF.2⟩

/-- The objects named by a presentation of the Brauer–Picard categorical group are invertible. -/
theorem isInvertible_obj {P : Type*} [Category P] [MonoidalCategory P]
    (d : BrauerPicardPresentation k C P) (X : P) :
    ((brauerPicardClass k C).toBimod (d.obj X)).IsInvertible :=
  (d.obj X).2

/-- The objects of the class are invertible bimodule categories. -/
theorem isInvertible_toBimod (M : (brauerPicardClass k C).Obj) :
    ((brauerPicardClass k C).toBimod M).IsInvertible :=
  M.2

/-- Every invertible bimodule category is named by a presentation, up to equivalence. -/
theorem exists_obj_of_isInvertible {P : Type*} [Category P] [MonoidalCategory P]
    (d : BrauerPicardPresentation k C P) (M : FinBimodCat k C C) (hM : M.IsInvertible) :
    ∃ (X : P) (F : (brauerPicardClass k C).toBimod (d.obj X) ⟶ M),
      F.toFunctor.IsEquivalence := by
  obtain ⟨X, F, -, h⟩ := d.exists_obj ⟨M, hM⟩
  exact ⟨X, F, h⟩

/-- Every equivalence between named objects is named by a morphism. -/
theorem exists_map_of_isEquivalence {P : Type*} [Category P] [MonoidalCategory P]
    (d : BrauerPicardPresentation k C P) {X Y : P}
    (F : (brauerPicardClass k C).toBimod (d.obj X) ⟶ (brauerPicardClass k C).toBimod (d.obj Y))
    (hF : F.toFunctor.IsEquivalence) : ∃ f : X ⟶ Y, Nonempty (d.map f ≅ F) :=
  d.map_surjective F ⟨hF, hF⟩

/-- The zero functor from `C` to itself, through the zero bimodule category, is not allowed: the
2-morphisms of the Brauer–Picard 3-groupoid are equivalences. -/
theorem not_isHom_zeroFunctor :
    ¬ (brauerPicardClass ℚ (FinTensorCat.vect ℚ)).IsHom
      (M := (brauerPicardClass ℚ (FinTensorCat.vect ℚ)).unit)
      (N := (brauerPicardClass ℚ (FinTensorCat.vect ℚ)).unit)
      (FinBimodCat.toZero (FinBimodCat.regular (FinTensorCat.vect ℚ)) ≫
        FinBimodCat.ofZero (FinBimodCat.regular (FinTensorCat.vect ℚ))) := by
  intro h
  have h' : (FinBimodCat.toZero (FinBimodCat.regular (FinTensorCat.vect ℚ)) ≫
      FinBimodCat.ofZero (FinBimodCat.regular (FinTensorCat.vect ℚ))).toFunctor.IsEquivalence := h
  let F := (FinBimodCat.toZero (FinBimodCat.regular (FinTensorCat.vect ℚ)) ≫
      FinBimodCat.ofZero (FinBimodCat.regular (FinTensorCat.vect ℚ))).toFunctor
  let e := @Functor.asEquivalence _ _ _ _ F h'
  let z := FinBimodCat.zeroObject (FinBimodCat.regular (FinTensorCat.vect ℚ))
  let I : (FinBimodCat.regular (FinTensorCat.vect ℚ)).carrier := 𝟙_ (FinTensorCat.vect ℚ).carrier
  exact FinBimodCat.not_isZero_tensorUnit_vect ℚ ((FinBimodCat.isZero_zeroObject _).of_iso
    (show I ≅ z from e.unitIso.app I ≪≫ (e.unitIso.app z).symm))

/-- A monoidal category with more morphisms than there are bimodule functors is not presented:
its morphisms name classes of bimodule functors injectively. -/
theorem not_nonempty_presentation_type {k : Type} [Field k] (C : FinTensorCat.{0, 0, 1} k) :
    ¬ Nonempty (BrauerPicardPresentation k C (Type 2)) := by
  rintro ⟨d⟩
  let T := Σ (M : FinBimodCat k C C) (N : FinBimodCat k C C), (M ⟶ N)
  let A : Type 2 := Set T
  let g : Set T → T := fun a => ⟨_, _, d.map (↾fun _ : PUnit.{3} => a : PUnit.{3} ⟶ A)⟩
  refine Function.cantor_injective g fun s t h => ?_
  have h₁ := eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2
  exact congrArg (fun q : PUnit.{3} ⟶ A => q PUnit.unit) (d.map_injective ⟨eqToIso h₁⟩)

/-- The edge of the base vertex is `C`. -/
theorem vertex_edge (i j : Fin 1) (h : i ≤ j) :
    (brauerPicardClass k C).toBimod ((brauerPicardVertex C).edge i j h) = FinBimodCat.regular C :=
  rfl

/-- The product of the base vertex sends two objects to their tensor product, balanced by the
associator, and its associativity isomorphism is the associator. -/
theorem vertex_product_associator {i j l o : Fin 1} (p : i ≤ j) (q : j ≤ l) (r : l ≤ o)
    (a b x : C.carrier) :
    (((brauerPicardVertex C).triangle p q).functor.functor.obj a).obj x = a ⊗ x ∧
      (((brauerPicardVertex C).triangle p q).functor.balancing a b x).hom = (α_ a b x).hom ∧
      (((brauerPicardVertex C).tetrahedron p q r).iso a b x).hom = (α_ a b x).hom :=
  ⟨rfl, rfl, rfl⟩

/-- Every edge of a simplex is an invertible bimodule category. -/
theorem isInvertible_edge (n : ℕ)
    (x : (brauerPicardSSet C).obj (Opposite.op (SimplexCategory.mk n))) {i j : Fin (n + 1)}
    (h : i ≤ j) : ((brauerPicardClass k C).toBimod (x.edge i j h)).IsInvertible :=
  (x.edge i j h).2

/-- There are simplices in every dimension. -/
theorem sSet_nonempty (n : ℕ) :
    Nonempty ((brauerPicardSSet C).obj (Opposite.op (SimplexCategory.mk n))) :=
  ⟨(brauerPicardSSet C).map (Quiver.Hom.op (SimplexCategory.const (SimplexCategory.mk n) (SimplexCategory.mk 0) 0))
    (brauerPicardVertex C)⟩

/-- The associator of `C` times a scalar, as an isomorphism. -/
def scaledAssociator (c : kˣ) (a b x : C.carrier) : (a ⊗ b) ⊗ x ≅ a ⊗ (b ⊗ x) where
  hom := (c : k) • (α_ a b x).hom
  inv := ((c⁻¹ : kˣ) : k) • (α_ a b x).inv
  hom_inv_id := by simp [Linear.comp_smul, Linear.smul_comp, smul_smul]
  inv_hom_id := by simp [Linear.comp_smul, Linear.smul_comp, smul_smul]

/-- The associator of `C` times a scalar, as an associativity isomorphism of the unit laws. -/
def scaledAssocIso (c : kˣ) :
    BimodClass.AssocIso (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)) where
  iso a b x := scaledAssociator C c a b x
  iso_naturality {a₁ a₂} {b₁ b₂} {c₁ c₂} f g h := by
    have key : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : C.carrier} (f : a₁ ⟶ a₂) (g : b₁ ⟶ b₂) (h : c₁ ⟶ c₂),
        (f ▷ b₁ ≫ a₂ ◁ g) ▷ c₁ ≫ (a₂ ⊗ b₂) ◁ h ≫ ((c : k) • (α_ a₂ b₂ c₂).hom) =
          ((c : k) • (α_ a₁ b₁ c₁).hom) ≫ f ▷ (b₁ ⊗ c₁) ≫ a₂ ◁ (g ▷ c₁ ≫ b₂ ◁ h) := by
      intro a₁ a₂ b₁ b₂ c₁ c₂ f g h
      simp [Linear.comp_smul, Linear.smul_comp]
    exact key f g h
  iso_balancing_left (a : C.carrier) (β : C.carrier) (b : C.carrier) (x : C.carrier) := by
    change (α_ a β b).hom ▷ x ≫ ((c : k) • (α_ a (β ⊗ b) x).hom) ≫ a ◁ (α_ β b x).hom =
      ((c : k) • (α_ (a ⊗ β) b x).hom) ≫ (α_ a β (b ⊗ x)).hom
    simp [Linear.comp_smul, Linear.smul_comp]
  iso_balancing_right (a : C.carrier) (b : C.carrier) (γ : C.carrier) (x : C.carrier) := by
    change (α_ a b γ).inv ▷ x ≫ (α_ (a ⊗ b) γ x).hom ≫ ((c : k) • (α_ a b (γ ⊗ x)).hom) =
      ((c : k) • (α_ a (b ⊗ γ) x).hom) ≫ a ◁ (α_ b γ x).hom
    simp [Linear.comp_smul, Linear.smul_comp]
  iso_left (α : C.carrier) (a : C.carrier) (b : C.carrier) (x : C.carrier) := by
    change (α_ α a b).hom ▷ x ≫ (α_ α (a ⊗ b) x).hom ≫ α ◁ ((c : k) • (α_ a b x).hom) =
      ((c : k) • (α_ (α ⊗ a) b x).hom) ≫ (α_ α a (b ⊗ x)).hom
    simp [Linear.comp_smul, Linear.smul_comp]
  iso_right (a : C.carrier) (b : C.carrier) (x : C.carrier) (d : C.carrier) := by
    change (α_ (a ⊗ b) x d).inv ≫ ((c : k) • (α_ a b x).hom) ▷ d =
      ((c : k) • (α_ a b (x ⊗ d)).hom) ≫ a ◁ (α_ b x d).inv ≫ (α_ a (b ⊗ x) d).inv
    simp [Linear.comp_smul, Linear.smul_comp]

/-- A cochain on triangles, nontrivial on the degenerate triangle `0 0 1`. -/
def cochain (c : kˣ) (i j l : Fin 2) : kˣ :=
  if i = 0 ∧ j = 0 ∧ l = 1 then c else 1

/-- The 1-simplex with edge `C` and the associator changed by a coboundary. -/
def twistedEdge (c : kˣ) : (brauerPicardSSet C).obj (Opposite.op (SimplexCategory.mk 1)) where
  edge _ _ _ := (brauerPicardClass k C).unit
  triangle _ _ := FinBimodCat.Composite.leftUnit _
  triangle_isComposite _ _ := trivial
  exists_unit _ := (brauerPicardVertex C).exists_unit 0
  tetrahedron {i j l m} _ _ _ := scaledAssocIso C
    (cochain c j l m * cochain c i j m / (cochain c i l m * cochain c i j l))
  pentagon {i j l m n} _ _ _ _ (a : C.carrier) (b : C.carrier) (x : C.carrier)
      (d : C.carrier) := by
    have key : ∀ c₁ c₂ c₃ c₄ c₅ : kˣ, c₁ * c₂ = c₃ * c₄ * c₅ →
        ((c₁ : k) • (α_ (a ⊗ b) x d).hom) ≫ ((c₂ : k) • (α_ a b (x ⊗ d)).hom) =
          ((c₃ : k) • (α_ a b x).hom) ▷ d ≫ ((c₄ : k) • (α_ a (b ⊗ x) d).hom) ≫
            a ◁ ((c₅ : k) • (α_ b x d).hom) := by
      intro c₁ c₂ c₃ c₄ c₅ h
      have h' : (c₁ : k) * c₂ = c₃ * c₄ * c₅ := by exact_mod_cast congrArg Units.val h
      simp [Linear.comp_smul, Linear.smul_comp, smul_smul, MonoidalCategory.pentagon]
      congr 1
      rw [mul_comm (c₂ : k), h']
      ac_rfl
    refine key _ _ _ _ _ ?_
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
    ac_rfl

/-- Changing the associator of the edge `C` by a coboundary changes the edge. -/
theorem twistedEdge_two_ne_one :
    twistedEdge (FinTensorCat.vect ℚ) (Units.mk0 (2 : ℚ) two_ne_zero) ≠
      twistedEdge (FinTensorCat.vect ℚ) 1 := by
  intro h
  let V := FinTensorCat.vect ℚ
  injection h with _ _ ht
  have ht' := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ht
    (0 : Fin 2)) (0 : Fin 2)) (0 : Fin 2)) (1 : Fin 2)) le_rfl) le_rfl) (Fin.zero_le _)
  let I : V.carrier := 𝟙_ V.carrier
  have he := congrArg (fun t => (BimodClass.AssocIso.iso t I I I).hom) ht'
  have he' : (2 : ℚ) • (α_ I I I).hom = (α_ I I I).hom := by
    simp [scaledAssocIso, scaledAssociator, cochain] at he
    exact he
  have h0 : (α_ I I I).hom = 0 := by
    have : ((2 : ℚ) - 1) • (α_ I I I).hom = 0 := by rw [sub_smul, he', one_smul, sub_self]
    norm_num at this
    exact this
  have hz : IsZero ((I ⊗ I) ⊗ I) := (IsZero.iff_id_eq_zero _).2 (by
    rw [← (α_ I I I).hom_inv_id, h0, zero_comp])
  exact @Simple.not_isZero _ _ _ _ (fgModuleCat_simple_field (k := ℚ))
    (hz.of_iso ((λ_ I).symm ≪≫ (λ_ (I ⊗ I)).symm ≪≫ (α_ I I I).symm))

/-- There are two different edges over the base vertex. -/
theorem sSet_one_not_subsingleton :
    ¬ Subsingleton ((brauerPicardSSet (FinTensorCat.vect ℚ)).obj
      (Opposite.op (SimplexCategory.mk 1))) :=
  fun hs => twistedEdge_two_ne_one (hs.elim _ _)

/-- Changing the associator by a coboundary leaves the end points alone. -/
theorem twistedEdge_pullback (c : kˣ) (f : Fin 1 →o Fin 2) :
    BimodClass.Simplex.pullback _ (twistedEdge C c) f =
      BimodClass.Simplex.pullback _ (twistedEdge C 1) f := by
  simp only [BimodClass.Simplex.pullback, twistedEdge]
  congr 1
  funext i j l o p q r
  simp [cochain, Subsingleton.elim i 0, Subsingleton.elim j 0, Subsingleton.elim l 0,
    Subsingleton.elim o 0]

/-- An edge is not determined by its two end points: the nerve remembers the composites and
their associators. -/
theorem exists_ne_edge_same_faces :
    ∃ e e' : (brauerPicardSSet (FinTensorCat.vect ℚ)).obj
        (Opposite.op (SimplexCategory.mk 1)),
      (brauerPicardSSet (FinTensorCat.vect ℚ)).δ 0 e =
          (brauerPicardSSet (FinTensorCat.vect ℚ)).δ 0 e' ∧
        (brauerPicardSSet (FinTensorCat.vect ℚ)).δ 1 e =
          (brauerPicardSSet (FinTensorCat.vect ℚ)).δ 1 e' ∧
        e ≠ e' := by
  refine ⟨twistedEdge _ (Units.mk0 (2 : ℚ) two_ne_zero), twistedEdge _ 1, ?_, ?_,
    twistedEdge_two_ne_one⟩ <;>
  exact twistedEdge_pullback _ _ _

/-- One at the tetrahedron `0 1 2 3`, nought elsewhere. -/
def topCellIndicator (i j l m : Fin 4) : ℕ :=
  if i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 3 then 1 else 0

/-- On five ordered vertices out of four the alternating sum of the indicator vanishes. -/
theorem topCellIndicator_cocycle :
    ∀ i j l m n : Fin 4, i ≤ j → j ≤ l → l ≤ m → m ≤ n →
      topCellIndicator i l m n + topCellIndicator i j l n =
        topCellIndicator i j l m + topCellIndicator i j m n + topCellIndicator j l m n := by
  decide

/-- The simplex of dimension three with all edges `C` whose top isomorphism is the associator
times `c`. -/
def twistedTetrahedron (c : kˣ) :
    (brauerPicardSSet C).obj (Opposite.op (SimplexCategory.mk 3)) where
  edge _ _ _ := (brauerPicardClass k C).unit
  triangle _ _ := FinBimodCat.Composite.leftUnit _
  triangle_isComposite _ _ := trivial
  exists_unit _ := (brauerPicardVertex C).exists_unit 0
  tetrahedron {i j l m} _ _ _ := scaledAssocIso C (c ^ topCellIndicator i j l m)
  pentagon {i j l m n} p q r s (a : C.carrier) (b : C.carrier) (x : C.carrier)
      (d : C.carrier) := by
    have key : ∀ c₁ c₂ c₃ c₄ c₅ : kˣ, c₁ * c₂ = c₃ * c₄ * c₅ →
        ((c₁ : k) • (α_ (a ⊗ b) x d).hom) ≫ ((c₂ : k) • (α_ a b (x ⊗ d)).hom) =
          ((c₃ : k) • (α_ a b x).hom) ▷ d ≫ ((c₄ : k) • (α_ a (b ⊗ x) d).hom) ≫
            a ◁ ((c₅ : k) • (α_ b x d).hom) := by
      intro c₁ c₂ c₃ c₄ c₅ h
      have h' : (c₁ : k) * c₂ = c₃ * c₄ * c₅ := by exact_mod_cast congrArg Units.val h
      simp [Linear.comp_smul, Linear.smul_comp, smul_smul, MonoidalCategory.pentagon]
      congr 1
      rw [mul_comm (c₂ : k), h']
      ac_rfl
    refine key _ _ _ _ _ ?_
    rw [← pow_add, ← pow_add, ← pow_add]
    exact congrArg (c ^ ·) (topCellIndicator_cocycle i j l m n p q r s)

/-- The face of the twisted simplex along a map that misses a vertex does not see the scalar. -/
theorem twistedTetrahedron_pullback (c : kˣ) (r : Fin 4) (f : Fin 3 →o Fin 4)
    (hf : ∀ i, f i ≠ r) :
    BimodClass.Simplex.pullback _ (twistedTetrahedron C c) f =
      BimodClass.Simplex.pullback _ (twistedTetrahedron C 1) f := by
  simp only [BimodClass.Simplex.pullback, twistedTetrahedron]
  congr 1
  funext i j l o p q s
  have h0 : topCellIndicator (f i) (f j) (f l) (f o) = 0 := by
    rw [topCellIndicator, if_neg]
    rintro ⟨h₀, h₁, h₂, h₃⟩
    fin_cases r
    exacts [hf i h₀, hf j h₁, hf l h₂, hf o h₃]
  rw [h0, pow_zero, one_pow]

/-- A simplex of dimension three is not determined by its faces: two can differ by the scalar on
their top isomorphism alone, which is `π₃ = k^×`. -/
theorem exists_ne_three_simplex_same_faces :
    ∃ x y : (brauerPicardSSet (FinTensorCat.vect ℚ)).obj
        (Opposite.op (SimplexCategory.mk 3)),
      (∀ r : Fin 4, (brauerPicardSSet (FinTensorCat.vect ℚ)).δ r x =
          (brauerPicardSSet (FinTensorCat.vect ℚ)).δ r y) ∧ x ≠ y := by
  refine ⟨twistedTetrahedron _ (Units.mk0 (2 : ℚ) two_ne_zero), twistedTetrahedron _ 1,
    fun r => twistedTetrahedron_pullback _ _ r _ fun i => Fin.succAbove_ne r i, fun h => ?_⟩
  let V := FinTensorCat.vect ℚ
  injection h with _ _ ht
  have ht' := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ht
    (0 : Fin 4)) (1 : Fin 4)) (2 : Fin 4)) (3 : Fin 4)) (by decide)) (by decide)) (by decide)
  let I : V.carrier := 𝟙_ V.carrier
  have he := congrArg (fun t => (BimodClass.AssocIso.iso t I I I).hom) ht'
  have he' : (2 : ℚ) • (α_ I I I).hom = (α_ I I I).hom := by
    simp [scaledAssocIso, scaledAssociator, topCellIndicator] at he
    exact he
  have h0 : (α_ I I I).hom = 0 := by
    have : ((2 : ℚ) - 1) • (α_ I I I).hom = 0 := by rw [sub_smul, he', one_smul, sub_self]
    norm_num at this
    exact this
  have hz : IsZero ((I ⊗ I) ⊗ I) := (IsZero.iff_id_eq_zero _).2 (by
    rw [← (α_ I I I).hom_inv_id, h0, zero_comp])
  exact @Simple.not_isZero _ _ _ _ (fgModuleCat_simple_field (k := ℚ))
    (hz.of_iso ((λ_ I).symm ≪≫ (λ_ (I ⊗ I)).symm ≪≫ (α_ I I I).symm))

section Rigidity

variable {k : Type w} [Field k] (C : FinTensorCat.{w, w, w + 1} k)

/-- Every object of the class is an exact module category, over every finite tensor category. -/
theorem isExact_toBimod (M : (brauerPicardClass k C).Obj) :
    IsExactModuleCategory k C.carrier ((brauerPicardClass k C).toBimod M).carrier :=
  FurtherTheory.isExactModuleCategory_of_isInvertible M.2

/-- The objects are precisely the exact invertible bimodule categories. -/
theorem exists_obj_iff_exact_invertible (M : FinBimodCat k C C) :
    (∃ X, (brauerPicardClass k C).toBimod X = M) ↔
      IsExactModuleCategory k C.carrier M.carrier ∧ M.IsInvertible :=
  ⟨fun ⟨X, hX⟩ => hX ▸ ⟨isExact_toBimod C X, X.2⟩, fun h => ⟨⟨M, h.2⟩, rfl⟩⟩

/-- Every equivalence of invertible bimodule categories and every product of two of them is
allowed: no cell of the Brauer–Picard 3-groupoid on `C` is left out. -/
theorem isHom_and_isComposite {M N P : (brauerPicardClass k C).Obj}
    (F : (brauerPicardClass k C).toBimod M ⟶ (brauerPicardClass k C).toBimod N)
    (hF : F.toFunctor.IsEquivalence)
    (c : FinBimodCat.Composite ((brauerPicardClass k C).toBimod M)
      ((brauerPicardClass k C).toBimod N) ((brauerPicardClass k C).toBimod P)) :
    (brauerPicardClass k C).IsHom F ∧ (brauerPicardClass k C).IsComposite c :=
  ⟨hF, trivial⟩

/-- Associativity isomorphisms of four copies of the tensor product of `C`. -/
abbrev TensorAssocIso :=
  BimodClass.AssocIso (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
    (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
    (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
    (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))

variable {C} in
/-- The morphism `(a ⊗ b) ⊗ c ⟶ a ⊗ (b ⊗ c)` of an associativity isomorphism of that kind. -/
def TensorAssocIso.app (t : TensorAssocIso C) (a b c : C.carrier) :
    (a ⊗ b) ⊗ c ⟶ a ⊗ (b ⊗ c) :=
  (t.iso a b c).hom

/-- The pentagon for such an associativity isomorphism. -/
def IsPentagonal (t : TensorAssocIso C) : Prop :=
  ∀ a b c d : C.carrier, TensorAssocIso.app t (a ⊗ b) c d ≫ TensorAssocIso.app t a b (c ⊗ d) =
    TensorAssocIso.app t a b c ▷ d ≫ TensorAssocIso.app t a (b ⊗ c) d ≫
      a ◁ TensorAssocIso.app t b c d

/-- With the tensor product as composite, the pentagon leaves only the associator of `C`: any
other associativity isomorphism, even a scalar multiple, is no vertex. -/
theorem eq_leftUnitAssocIso_of_isPentagonal [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    (t : TensorAssocIso C) (ht : IsPentagonal C t) :
    t = BimodClass.leftUnitAssocIso (FinBimodCat.regular C) := by
  obtain ⟨β, hβ⟩ := BimodClass.AssocIso.exists_eq_smul (FinBimodCat.isInvertible_regular C)
    (BimodClass.leftUnitAssocIso (FinBimodCat.regular C)) t
  have hβ' : ∀ a b c : C.carrier, TensorAssocIso.app t a b c = (β : k) • (α_ a b c).hom :=
    fun a b c => hβ a b c
  let I := 𝟙_ C.carrier
  have h := ht I I I I
  simp only [hβ'] at h
  simp only [Linear.comp_smul, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, smul_smul, MonoidalCategory.pentagon] at h
  have hne : (α_ (I ⊗ I) I I).hom ≫ (α_ I I (I ⊗ I)).hom ≠ 0 := by
    intro h0
    have hz : IsZero (((I ⊗ I) ⊗ I) ⊗ I) := (IsZero.iff_id_eq_zero _).2 (by
      rw [← ((α_ (I ⊗ I) I I) ≪≫ (α_ I I (I ⊗ I))).hom_inv_id, Iso.trans_hom, h0, zero_comp])
    exact Simple.not_isZero I (hz.of_iso (ρ_ _ ≪≫ ρ_ _ ≪≫ ρ_ _).symm)
  have hβ1 : (β : k) = 1 := by
    have h' := smul_left_injective k hne h
    have := β.ne_zero
    field_simp at h'
    linear_combination -h'
  exact BimodClass.AssocIso.ext_of_hom fun a b c => by rw [hβ a b c, hβ1, one_smul]

/-- Scaling the associator of the vertex is detected: it satisfies the pentagon only for the
scalar one. -/
theorem scaledAssocIso_isPentagonal_iff [IsAlgClosed k] [Simple (𝟙_ C.carrier)] (c : kˣ) :
    IsPentagonal C (scaledAssocIso C c) ↔ c = 1 := by
  constructor
  · intro h
    have e := congrArg (fun t => TensorAssocIso.app t (𝟙_ C.carrier) (𝟙_ C.carrier)
      (𝟙_ C.carrier)) (eq_leftUnitAssocIso_of_isPentagonal C _ h)
    change (c : k) • (α_ _ _ _).hom = (α_ (𝟙_ C.carrier) (𝟙_ C.carrier) (𝟙_ C.carrier)).hom at e
    refine Units.ext (smul_left_injective k ?_ (e.trans (one_smul k _).symm))
    intro h0
    have hz : IsZero ((𝟙_ C.carrier ⊗ 𝟙_ C.carrier) ⊗ 𝟙_ C.carrier) :=
      (IsZero.iff_id_eq_zero _).2 (by rw [← (α_ _ _ _).hom_inv_id, h0, zero_comp])
    exact Simple.not_isZero (𝟙_ C.carrier) (hz.of_iso (ρ_ _ ≪≫ ρ_ _).symm)
  · rintro rfl a b x d
    simp [TensorAssocIso.app, scaledAssocIso, scaledAssociator]

/-- A vertex with edge `C` and the tensor product as composite is the base vertex. -/
theorem eq_vertex_of_triangle [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    (v : (brauerPicardSSet C).obj (Opposite.op (SimplexCategory.mk 0)))
    (he : v.edge = (brauerPicardVertex C).edge)
    (hc : HEq (@BimodClass.Simplex.triangle _ _ _ _ _ _ v)
      (@BimodClass.Simplex.triangle _ _ _ _ _ _ (brauerPicardVertex C))) :
    v = brauerPicardVertex C := by
  obtain ⟨e, c, hcc, t, hu, hp⟩ := v
  subst he
  obtain rfl := eq_of_heq hc
  suffices H : @t = fun {_ _ _ _} _ _ _ => BimodClass.leftUnitAssocIso (FinBimodCat.regular C) by
    subst H; rfl
  funext i j l m p q r
  obtain rfl := Subsingleton.elim (α := Fin 1) i 0
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  obtain rfl := Subsingleton.elim (α := Fin 1) l 0
  obtain rfl := Subsingleton.elim (α := Fin 1) m 0
  exact eq_leftUnitAssocIso_of_isPentagonal C _ fun a b x d => hp p q r (le_refl (0 : Fin 1)) a b x d

/-- Every vertex, whatever its composite, is joined to the base vertex. So a change of the
composite of the vertex changes the base point only within its component. -/
theorem exists_edge_to_vertex [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    (v : (brauerPicardSSet C).obj (Opposite.op (SimplexCategory.mk 0))) :
    ∃ e, (brauerPicardSSet C).δ 1 e = brauerPicardVertex C ∧ (brauerPicardSSet C).δ 0 e = v :=
  BimodClass.exists_δ_eq (brauerPicardPresentation C) _ v

/-- A 2-subgroup with all products has all equivalences between its objects: the arrows of the
class cannot be cut down alone. -/
theorem isHom_of_forall_isComposite (S : BimodClass k C)
    (h : ∀ {M N P : S.Obj} (c : FinBimodCat.Composite (S.toBimod M) (S.toBimod N) (S.toBimod P)),
      S.IsComposite c)
    {M N : S.Obj} (F : S.toBimod M ⟶ S.toBimod N) (hF : F.toFunctor.IsEquivalence) :
    S.IsHom F := by
  obtain ⟨c, hc⟩ := S.exists_rightUnit M
  exact S.isHom_of_isInduced hc (h (c.postcomp F hF)) (S.isHom_id M) (S.isHom_id S.unit)
    (c.isInduced_postcomp F hF)

/-- A 2-subgroup with all invertible bimodule categories and all their equivalences has every
product, up to the identity functors: the products of the class cannot be cut down alone. -/
theorem exists_isComposite_isInduced (S : BimodClass k C)
    (hHom : ∀ {M N : S.Obj} (F : S.toBimod M ⟶ S.toBimod N),
      F.toFunctor.IsEquivalence → S.IsHom F)
    {M N P : S.Obj} (c : FinBimodCat.Composite (S.toBimod M) (S.toBimod N) (S.toBimod P)) :
    ∃ c₁, S.IsComposite c₁ ∧
      c₁.IsInduced c (𝟙 (S.toBimod M)) (𝟙 (S.toBimod N)) (𝟙 (S.toBimod P)) := by
  obtain ⟨P', c₀, hc₀⟩ := S.exists_isComposite M N
  have hM := S.isEquivalence_of_isHom (S.isHom_id M)
  have hN := S.isEquivalence_of_isHom (S.isHom_id N)
  obtain ⟨H, hH, hHe⟩ := c₀.exists_isInduced_isEquivalence c (𝟙 _) (𝟙 _) hM hN
  obtain ⟨J, -, ⟨ε⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence H hHe
  refine ⟨c₀.postcomp H hHe, S.isComposite_postcomp (hHom H hHe) hc₀, ?_⟩
  obtain ⟨K, hK, -⟩ :=
    (c₀.postcomp H hHe).exists_isInduced_isEquivalence c (𝟙 _) (𝟙 _) hM hN
  have h : c₀.IsInduced c (𝟙 _ ≫ 𝟙 _) (𝟙 _ ≫ 𝟙 _) (H ≫ K) :=
    IsInducedFunctor.comp (c₀.isInduced_postcomp H hHe) hK
  obtain ⟨i⟩ := h.iso_of_iso hH
    (Bicategory.leftUnitor _) (Bicategory.leftUnitor _)
  let j : K ≅ 𝟙 _ := (Bicategory.leftUnitor K).symm ≪≫ Bicategory.whiskerRightIso ε.symm K ≪≫
    Bicategory.associator J H K ≪≫ Bicategory.whiskerLeftIso J i ≪≫ ε
  exact IsInducedFunctor.of_iso j hK

end Rigidity

section Truncation

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {P : Type*} [Category P]
  [MonoidalCategory P]

/-- Two morphisms of the categorical group name isomorphic equivalences only if they are equal. -/
theorem nonempty_map_iso_iff (d : BrauerPicardPresentation k C P) {X Y : P} (f g : X ⟶ Y) :
    Nonempty (d.map f ≅ d.map g) ↔ f = g :=
  ⟨d.map_injective, fun h => h ▸ ⟨Iso.refl _⟩⟩

/-- The automorphism of a bimodule functor given by a unit of the field. -/
def scalarAutomorphism {M N : FinBimodCat k C C} (F : M ⟶ N) (a : kˣ) : F ≅ F where
  hom := (a : k) • 𝟙 F
  inv := ((a⁻¹ : kˣ) : k) • 𝟙 F
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.mul_inv, one_smul, Category.id_comp]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.inv_mul, one_smul, Category.id_comp]

/-- What the truncation forgets: in the 3-groupoid the equivalence named by a morphism has one
automorphism for each unit of the field, in the categorical group it is one morphism. -/
theorem bijective_scalarAutomorphism [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    (d : BrauerPicardPresentation k C P) {X Y : P} (f : X ⟶ Y) :
    Function.Bijective (scalarAutomorphism (d.map f)) := by
  have hF := (d.map_isEquiv f).2
  have hX : ((brauerPicardClass k C).toBimod (d.obj X)).IsInvertible := (d.obj X).2
  obtain ⟨hFa, -, -⟩ := (d.map f).isRightExactLinear
  obtain ⟨m, hm⟩ := hX.exists_not_isZero
  have hFm : 𝟙 ((d.map f).toFunctor.obj m) ≠ 0 := fun h => hm ((IsZero.iff_id_eq_zero m).2
    ((d.map f).toFunctor.map_injective (by
      rw [CategoryTheory.Functor.map_id, Functor.map_zero, h])))
  refine ⟨fun a b h => Units.ext (smul_left_injective k hFm ?_), fun η => ?_⟩
  · exact congrArg (fun t : d.map f ≅ d.map f => t.hom.1.app m) h
  · obtain ⟨a, ha⟩ := hX.exists_eq_smul_of_isEquivalence hF η.hom
    have ha0 : a ≠ 0 := fun h => hFm (by
      have e := ha m
      rw [h, zero_smul] at e
      have e' := NatTrans.congr_app (congrArg Subtype.val η.hom_inv_id) m
      change η.hom.1.app m ≫ η.inv.1.app m = 𝟙 ((d.map f).toFunctor.obj m) at e'
      rw [e, zero_comp] at e'
      exact e'.symm)
    exact ⟨Units.mk0 a ha0, Iso.ext (Subtype.ext (NatTrans.ext (funext fun x => (ha x).symm)))⟩

/-- The classes of objects of the categorical group are those of invertible bimodule categories,
and the automorphisms of its unit are the classes of invertible objects of the centre of `C`. -/
theorem exists_equiv_classes_and_centre (d : BrauerPicardPresentation k C P) :
    (∃ e : Skeleton P ≃ BrauerPicardClasses k C,
      ∀ X, e (toSkeleton X) = BrauerPicardClasses.mk (d.obj X)) ∧
    Nonempty ((Skeleton (DrinfeldCenter C.carrier))ˣ ≃* Aut (𝟙_ P)) := by
  refine ⟨?_, ⟨d.exists_isCentreIdentification.choose⟩⟩
  let f : Skeleton P → BrauerPicardClasses k C :=
    _root_.Quotient.lift (fun X => BrauerPicardClasses.mk (d.obj X)) fun X Y ⟨e⟩ =>
      Quot.sound ⟨d.map e.hom, (d.map_isEquiv e.hom).2⟩
  refine ⟨Equiv.ofBijective f ⟨fun a b h => ?_, fun x => ?_⟩, fun X => rfl⟩
  · obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = a := _root_.Quotient.exists_rep a
    obtain ⟨Y, rfl⟩ : ∃ Y, toSkeleton Y = b := _root_.Quotient.exists_rep b
    obtain ⟨F, hF⟩ := (classes_mk_eq_mk_iff _ _).1 h
    obtain ⟨g, -⟩ := d.map_surjective F ⟨hF, hF⟩
    have := d.isCategoricalGroup.toIsGroupoid
    have := IsGroupoid.all_isIso g
    exact _root_.Quotient.sound ⟨asIso g⟩
  · induction x using Quot.ind with | _ M => ?_
    obtain ⟨X, F, -, hF⟩ := d.exists_obj M
    exact ⟨toSkeleton X, Quot.sound ⟨F, hF⟩⟩

/-- Over the lines of `ℤ/3` the categorical group has an object that is not the unit. -/
theorem exists_isEmpty_iso_unit {P : Type*} [Category P] [MonoidalCategory P]
    (d : BrauerPicardPresentation ℂ InversionExample.lines P) :
    ∃ X : P, IsEmpty (X ≅ 𝟙_ P) := by
  obtain ⟨⟨e, -⟩, -⟩ := exists_equiv_classes_and_centre d
  obtain ⟨x, y, hxy⟩ := classes_exists_ne
  by_contra! h
  have key : ∀ a : Skeleton P, a = toSkeleton (𝟙_ P) := fun a => by
    obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = a := _root_.Quotient.exists_rep a
    exact _root_.Quotient.sound (h X)
  exact hxy (e.symm.injective ((key _).trans (key _).symm))

end Truncation

section Fusion

variable {k : Type w} [Field k]

/-- Over a fusion category every invertible bimodule category is semisimple and an exact module
category. -/
theorem isSemisimple_and_isExact {C : FinTensorCat.{w, w, w + 1} k} (hC : IsFusion k C.carrier)
    (M : (brauerPicardClass k C).Obj) :
    IsSemisimple ((brauerPicardClass k C).toBimod M).carrier ∧
      IsExactModuleCategory k C.carrier ((brauerPicardClass k C).toBimod M).carrier :=
  ⟨M.2.isSemisimple hC, M.2.isExactModuleCategory hC⟩

/-- Theorem 1.1 of Etingof, Nikshych and Ostrik: the classes of objects form the group of braided
autoequivalences `α` of the centre of `C`. The one of `M` has `α z ⊙ₗ m ≅ m ⊙ᵣ z` for central `z`,
as monoidal functors of `z` with values in the bimodule endofunctors of `M`. -/
theorem exists_mulEquiv_braidedAut [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
    [IsFusion k C.carrier] {P : Type*} [Category P] [MonoidalCategory P]
    (d : BrauerPicardPresentation k C P) :
    ∃ e : Skeleton P ≃* Skeleton (BraidedAutGroupoid k (DrinfeldCenter C.carrier)),
      ∀ (X : P) (α : BraidedAutGroupoid k (DrinfeldCenter C.carrier)),
        e (toSkeleton X) = toSkeleton α ↔
          ∃ φ : FurtherTheory.CentreAutoequivalence.Turning
            ((brauerPicardClass k C).toBimod (d.obj X)) α.of.obj.toFunctor,
            NatTrans.IsMonoidal φ.hom :=
  FurtherTheory.CentreAutoequivalence.exists_mulEquiv_braidedAut d

/-- The categorical group is determined up to monoidal equivalence by being presented. -/
theorem exists_equivalence_of_presentations (C : FinTensorCat.{w, w, w + 1} k)
    {P P' : Type (w + 2)} [Category.{w + 2} P] [MonoidalCategory P] [Category.{w + 2} P']
    [MonoidalCategory P'] (d : BrauerPicardPresentation k C P)
    (d' : BrauerPicardPresentation k C P') :
    ∃ e : P ≌ P', Nonempty e.functor.Monoidal :=
  exists_brauerPicard_monoidalEquivalence d d'

/-- The nerve is a Kan complex with any two vertices joined, so the choice of base vertex does
not matter, and it has the homotopy groups of `BBrPic(C)`. -/
theorem kan_connected_and_homotopy [IsAlgClosed k] (C : FinTensorCat.{w, w, w + 1} k)
    (hC : IsFusion k C.carrier) :
    SSet.KanComplex (brauerPicardSSet C) ∧
    (∀ v : (brauerPicardSSet C).obj (Opposite.op (SimplexCategory.mk 0)),
      ∃ e, (brauerPicardSSet C).δ 1 e = brauerPicardVertex C ∧
        (brauerPicardSSet C).δ 0 e = v) ∧
    ∃ (P : Type (w + 2)) (_ : Category.{w + 2} P) (_ : MonoidalCategory P),
      Nonempty (BrauerPicardPresentation k C P) ∧
      (∃ φ : Skeleton P ≃ HomotopyGroup.Pi 1 (SSet.toTop.obj (brauerPicardSSet C))
          (SSet.realizationPoint (brauerPicardVertex C)), ∀ a b, φ (a * b) = φ a * φ b) ∧
      Nonempty (HomotopyGroup.Pi 2 (SSet.toTop.obj (brauerPicardSSet C))
          (SSet.realizationPoint (brauerPicardVertex C)) ≃*
        (Skeleton (DrinfeldCenter C.carrier))ˣ) ∧
      Nonempty (HomotopyGroup.Pi 3 (SSet.toTop.obj (brauerPicardSSet C))
          (SSet.realizationPoint (brauerPicardVertex C)) ≃* kˣ) ∧
      ∀ n, 4 ≤ n → Subsingleton (HomotopyGroup.Pi n (SSet.toTop.obj (brauerPicardSSet C))
          (SSet.realizationPoint (brauerPicardVertex C))) := by
  have : Simple (𝟙_ C.carrier) := hC.simple_unit
  have hK := kanComplex_brauerPicardSSet C
  have : SSet.KanComplex (brauerPicardClass k C).sSet := hK
  let d := brauerPicardPresentation C
  have : IsCategoricalGroup (EquivClassCat.invertible C).FullSubcategory := d.isCategoricalGroup
  obtain ⟨θ, -⟩ := d.exists_isCentreIdentification
  exact ⟨hK, fun v => BimodClass.exists_δ_eq d _ v,
    (EquivClassCat.invertible C).FullSubcategory, inferInstance, inferInstance, ⟨d⟩,
    BimodClass.exists_pi_one_equiv _ d,
    (BimodClass.nonempty_pi_two_mulEquiv _ d).map fun e => e.trans θ.symm,
    BimodClass.nonempty_pi_three_mulEquiv _,
    fun _ hn => BimodClass.subsingleton_pi_of_four_le _ hn⟩

/-- Over `Vect ℂ` the nerve has a non-trivial third homotopy group at the base vertex: it
remembers the scalars in the associativity isomorphisms, which the nerve of the group of classes
forgets. -/
theorem pi_three_vertex_vect_nontrivial :
    Nontrivial (HomotopyGroup.Pi 3 (SSet.toTop.obj (brauerPicardSSet (FinTensorCat.vect ℂ)))
      (SSet.realizationPoint (brauerPicardVertex (FinTensorCat.vect ℂ)))) := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨e⟩, -⟩ :=
    kan_connected_and_homotopy (FinTensorCat.vect ℂ) fgModuleCat_isFusion
  have hne : (1 : ℂˣ) ≠ -1 := fun h => absurd (congrArg (fun u : ℂˣ => (u : ℂ).re) h) (by norm_num)
  exact ⟨e.symm 1, e.symm (-1), fun h => hne (e.symm.injective h)⟩

end Fusion

/-- The nerve of the Picard 2-group of a braided fusion category is a part of this one: its
simplices are those of module categories, made bimodule categories through the braiding. -/
theorem exists_mono_picardNerve {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    (C : FinTensorCat.{w, w, w + 1} k) [BraidedCategory C.carrier] [IsFusion k C.carrier] :
    ∃ i : Published5.picardNerve C ⟶ brauerPicardSSet C, Mono i ∧
      ∀ (n : SimplexCategoryᵒᵖ) (x : (Published5.picardNerve C).obj n)
        (a b : Fin (n.unop.len + 1)) (h : a ≤ b),
        ((i.app n x).edge a b h).1 = (x.edge a b h).1.toBimod := by
  refine ⟨⟨fun n => ↾fun x => ⟨fun a b h => ⟨(x.edge a b h).1.toBimod,
    FurtherTheory.PicardClosure.isInvertible_toBimod_of_fusion (x.edge a b h).2⟩, x.triangle,
    fun _ _ => trivial, x.tetrahedron, x.exists_unit, x.pentagon⟩, fun _ _ _ => rfl⟩, ?_,
    fun _ _ _ _ _ => rfl⟩
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun n => (mono_iff_injective _).2 ?_
  rintro ⟨e, t, h₁, a, h₂, h₃⟩ ⟨e', t', h₁', a', h₂', h₃'⟩ h
  obtain ⟨he, ht, ha⟩ := BimodClass.Simplex.mk.inj h
  have hinj (M N : { M : SemisimpleModuleCat k C // M.IsInvertible })
      (h : M.1.toBimod = N.1.toBimod) : M = N := by
    obtain ⟨⟨_⟩, _⟩ := M
    obtain ⟨⟨_⟩, _⟩ := N
    cases h
    rfl
  obtain rfl : e = e' := funext fun i => funext fun j => funext fun p =>
    hinj _ _ (congrArg Subtype.val (congrFun (congrFun (congrFun he i) j) p))
  obtain rfl : @t = @t' := eq_of_heq ht
  obtain rfl : @a = @a' := eq_of_heq ha
  rfl

end TensorCat.BrauerPicardSanity

end
