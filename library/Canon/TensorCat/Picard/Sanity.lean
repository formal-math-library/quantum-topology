/-
Tests for the Picard categorical group and its classifying simplicial set.
-/
import Canon.TensorCat.Picard
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.ClassesComparison
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.GroupoidComparison
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.PicardNerve
import Canon.Lemmas.TensorCat.Picard.InversionExample
import Canon.Lemmas.TensorCat.Picard.InvertibleBimodule
import Canon.Lemmas.TensorCat.Picard.PresentationUnique
import Canon.Lemmas.TensorCat.Picard.InvertibleTwoSided
import Canon.Lemmas.TensorCat.Picard.ModuleDirectSum
import Canon.Lemmas.TensorCat.Picard.ScalarAutomorphisms
import Canon.Lemmas.TensorCat.VecG.SingleBraiding
import Canon.Lemmas.TensorCat.ZeroBimodule
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Tactic.NormNum
import Canon.TensorCat.Picard.BrauerPicardGroup.Sanity
import Canon.TensorCat.Picard.ModuleCat.Sanity
import Canon.TensorCat.RelativeDeligne.Sanity
import Canon.TensorCat.BimoduleEquivalent.Sanity

/-!
# Tests for the Picard 2-group

* Not every bimodule functor is allowed in the Picard 2-group: module functors are.
* Equality of classes is equivalence, and for the lines of `ℤ/3` there are two classes.
* The Picard group has the class of `C`; the vertex has edge `C` and the product `C ⊠_C C = C`.
* A presentation names invertible module categories only, and all of them up to equivalence, and
  its tensor product names the product of module categories. The monoidal categories with a
  presentation are those monoidally equivalent to the Picard categorical group; the category of
  types, with too many morphisms, is not one.
* Every product of `C` with itself is the tensor product followed by tensoring with an object; at
  the base vertex this is the unit object. The pentagon then leaves only the associator of `C`, and
  every vertex is joined to the base vertex.
* The identity of `C` carries the product of the base vertex to the multiplication of the regular
  bimodule category.
* Over the lines of `ℤ/3` the product of the base vertex adds degrees, and its balancing moves the
  line of degree one past itself by the inverse of its braiding.
* Changing the associator by a coboundary gives a second edge over the base vertex.
* The zero functor of `C` is a module functor but is not allowed: only equivalences are.
* Over any braided semisimple category the classes form a group under the product of module
  categories: the subgroup of the Brauer–Picard group that consists of the invertible bimodule
  categories of module categories. An inverse on one side is one on both, and the exact module
  categories are the semisimple ones.
* Over any braided fusion category this group is the fundamental group of the nerve of the
  invertible module categories.
* For non-degenerate `C` this nerve is the classifying simplicial set, and the balancing of its
  vertex is the inverse braiding; all presentations are monoidally equivalent to each other and to
  the braided autoequivalences, which fixes the associativity.
* For non-degenerate `C` an invertible module category has an inverse on both sides and is an
  invertible bimodule category; the nerve is a connected Kan complex with `π₂ = Inv(C)`,
  `π₃ = k^×` and no higher homotopy, and in a presentation the automorphisms of the unit are the
  invertible objects of `C`.
* Over the lines of `ℤ/3` the third homotopy group at the base vertex is not trivial, so the nerve
  is not that of the group of classes.
* Over the lines of `ℤ/3` another invertible module category gives a second loop in the nerve and
  a second component of a presentation, and a presentation has only module functors as
  automorphisms of its unit object.
* Over the lines of `ℤ/3` the class has an object other than `C`, and an equivalence and a product
  of bimodule categories not allowed in it; for non-degenerate `C` the sum `C ⊕ C` is no object of
  the class, nor is its bimodule category that of an object.
-/

noncomputable section

namespace TensorCat.PicardSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Classes

variable {k : Type w} [Field k] (C : FinTensorCat.{w, v, u} k) [BraidedCategory C.carrier]
  [IsSemisimple C.carrier]

/-- The class of `C` in the Picard group. -/
def unitClass : PicardClasses k C :=
  Quot.mk _ ⟨SemisimpleModuleCat.self C, SemisimpleModuleCat.isInvertible_self⟩

/-- Equivalent invertible module categories have the same class. -/
theorem class_eq (M N : { M : SemisimpleModuleCat k C // M.IsInvertible })
    (h : M.1.IsEquivalent N.1) :
    (Quot.mk _ M : PicardClasses k C) = Quot.mk _ N :=
  Quot.sound h

/-- Each class is that of an invertible module category. -/
theorem exists_rep (x : PicardClasses k C) :
    ∃ M : { M : SemisimpleModuleCat k C // M.IsInvertible }, Quot.mk _ M = x :=
  Quot.exists_rep x

/-- Equal classes are equivalent module categories. -/
theorem isEquivalent_of_class_eq (M N : { M : SemisimpleModuleCat k C // M.IsInvertible })
    (h : (Quot.mk _ M : PicardClasses k C) = Quot.mk _ N) : M.1.IsEquivalent N.1 :=
  (Equivalence.quot_mk_eq_iff (r := fun M N : { M : SemisimpleModuleCat k C // M.IsInvertible } =>
    M.1.IsEquivalent N.1) ⟨fun M => SemisimpleModuleCatSanity.isEquivalent_refl M.1,
      SemisimpleModuleCatSanity.isEquivalent_symm,
      SemisimpleModuleCatSanity.isEquivalent_trans⟩ M N).1 h

/-- **Real example.**  The lines of `ℤ/3` with a non-degenerate braiding have more than one
Picard class: inversion of the group is a braided autoequivalence. -/
theorem exists_classes_ne :
    ∃ (C : FinTensorCat.{0, 0, 1} ℂ) (_ : BraidedCategory C.carrier) (_ : IsSemisimple C.carrier)
      (x y : PicardClasses ℂ C), x ≠ y :=
  InversionExample.exists_picardClasses_ne

end Classes

section Class

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] (C : FinTensorCat.{w, w, w + 1} k)
  [BraidedCategory C.carrier] [IsFusion k C.carrier] (hC : HasTrivialMugerCenter C.carrier)

/-- The objects named by a presentation are invertible. -/
theorem isInvertible_obj {P : Type*} [Category P] [MonoidalCategory P]
    (d : PicardPresentation k C hC P) (X : P) : (d.obj X).1.IsInvertible :=
  (d.obj X).2

/-- Every invertible module category is named, up to an equivalence of module categories. -/
theorem exists_obj_of_isInvertible {P : Type*} [Category P] [MonoidalCategory P]
    (d : PicardPresentation k C hC P) (M : SemisimpleModuleCat k C) (hM : M.IsInvertible) :
    ∃ X : P, (d.obj X).1.IsEquivalent M := by
  obtain ⟨X, F, h, h'⟩ := d.exists_obj ⟨M, hM⟩
  exact ⟨X, F, h.1, h'⟩

/-- A morphism of a presentation names an equivalence of module categories. -/
theorem isEquivalent_of_hom {P : Type*} [Category P] [MonoidalCategory P]
    (d : PicardPresentation k C hC P) {X Y : P} (f : X ⟶ Y) :
    (d.obj X).1.IsEquivalent (d.obj Y).1 :=
  ⟨d.map f, (d.map_isEquiv f).1⟩

/-- The tensor product of a presentation names the product of module categories. -/
theorem nonempty_product {P : Type*} [Category P] [MonoidalCategory P]
    (d : PicardPresentation k C hC P) (X Y : P) :
    Nonempty (SemisimpleModuleCat.Product (d.obj X).1 (d.obj Y).1 (d.obj (X ⊗ Y)).1) :=
  ⟨⟨d.tensor X Y, d.tensor_isComposite X Y⟩⟩

/-- **Real example.**  A non-degenerate braided fusion category has a presentation of its Picard
categorical group. -/
theorem exists_presentation :
    ∃ (P : Type (w + 2)) (_ : Category.{w + 2} P) (_ : MonoidalCategory P),
      Nonempty (PicardPresentation k C hC P) :=
  exists_picardPresentation hC

/-- The monoidal categories with a presentation are those monoidally equivalent to the Picard
categorical group. -/
theorem nonempty_presentation_iff {P : Type*} [Category P] [MonoidalCategory P] :
    Nonempty (PicardPresentation k C hC P) ↔
      ∃ e : P ≌ FurtherTheory.PicardGroupoid k C, Nonempty e.functor.Monoidal :=
  FurtherTheory.nonempty_presentation_iff

/-- A monoidal category with more morphisms than there are bimodule functors is not presented:
its morphisms name classes of bimodule functors injectively. -/
theorem not_nonempty_presentation_type {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (C : FinTensorCat.{0, 0, 1} k) [BraidedCategory C.carrier] [IsFusion k C.carrier]
    (hC : HasTrivialMugerCenter C.carrier) :
    ¬ Nonempty (PicardPresentation k C hC (Type 2)) := by
  rintro ⟨d⟩
  let T := Σ (M : FinBimodCat k C C) (N : FinBimodCat k C C), (M ⟶ N)
  let A : Type 2 := Set T
  let g : Set T → T := fun a => ⟨_, _, d.map (↾fun _ : PUnit.{3} => a : PUnit.{3} ⟶ A)⟩
  refine Function.cantor_injective g fun s t h => ?_
  have h₁ := eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2
  exact congrArg (fun q : PUnit.{3} ⟶ A => q PUnit.unit) (d.map_injective ⟨eqToIso h₁⟩)

/-- The edge of the base vertex is `C`. -/
theorem vertex_edge (i j : Fin 1) (h : i ≤ j) :
    ((picardVertex C hC).edge i j h).1 = SemisimpleModuleCat.self C :=
  rfl

/-- The product of the base vertex sends two objects to their tensor product. -/
theorem vertex_triangle_obj {i j l : Fin 1} (p : i ≤ j) (q : j ≤ l) (a b : C.carrier) :
    (((picardVertex C hC).triangle p q).functor.functor.obj a).obj b = a ⊗ b :=
  rfl

/-- Every edge of a simplex is an invertible module category. -/
theorem isInvertible_edge (n : ℕ)
    (x : (picardSSet C hC).obj (Opposite.op (SimplexCategory.mk n))) {i j : Fin (n + 1)}
    (h : i ≤ j) : (x.edge i j h).1.IsInvertible :=
  (x.edge i j h).2

/-- There are simplices in every dimension. -/
theorem sSet_nonempty (n : ℕ) :
    Nonempty ((picardSSet C hC).obj (Opposite.op (SimplexCategory.mk n))) :=
  ⟨(picardSSet C hC).map (Quiver.Hom.op
    (SimplexCategory.const (SimplexCategory.mk n) (SimplexCategory.mk 0) 0)) (picardVertex C hC)⟩

/-- The associator of `C` times a scalar, as an isomorphism. -/
def scaledAssociator (c : kˣ) (a b x : C.carrier) : (a ⊗ b) ⊗ x ≅ a ⊗ (b ⊗ x) where
  hom := (c : k) • (α_ a b x).hom
  inv := ((c⁻¹ : kˣ) : k) • (α_ a b x).inv
  hom_inv_id := by simp [Linear.comp_smul, Linear.smul_comp, smul_smul]
  inv_hom_id := by simp [Linear.comp_smul, Linear.smul_comp, smul_smul]

open SemisimpleModuleCat in
/-- The associator of `C` times a scalar, as an associativity isomorphism of `C ⊠_C C = C`. -/
def scaledAssocIso (c : kˣ) :
    BimodClass.AssocIso (selfComposite (self C)) (selfComposite (self C))
      (selfComposite (self C)) (selfComposite (self C)) where
  iso a b x := scaledAssociator C c a b x
  iso_naturality {a₁ a₂} {b₁ b₂} {c₁ c₂} f g h := by
    have key : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : C.carrier} (f : a₁ ⟶ a₂) (g : b₁ ⟶ b₂) (h : c₁ ⟶ c₂),
        (f ▷ b₁ ≫ a₂ ◁ g) ▷ c₁ ≫ (a₂ ⊗ b₂) ◁ h ≫ ((c : k) • (α_ a₂ b₂ c₂).hom) =
          ((c : k) • (α_ a₁ b₁ c₁).hom) ≫ f ▷ (b₁ ⊗ c₁) ≫ a₂ ◁ (g ▷ c₁ ≫ b₂ ◁ h) := by
      intro a₁ a₂ b₁ b₂ c₁ c₂ f g h
      simp [Linear.comp_smul, Linear.smul_comp]
    exact key f g h
  iso_balancing_left (m : C.carrier) (b : C.carrier) (n : C.carrier) (x : C.carrier) := by
    change ((β_ m b).inv ▷ n ≫ (α_ m b n).hom) ▷ x ≫ ((c : k) • (α_ m (b ⊗ n) x).hom) ≫
        m ◁ (α_ b n x).hom =
      ((c : k) • (α_ (b ⊗ m) n x).hom) ≫ (β_ m b).inv ▷ (n ⊗ x) ≫ (α_ m b (n ⊗ x)).hom
    simp [Linear.comp_smul, Linear.smul_comp]
  iso_balancing_right (m : C.carrier) (n : C.carrier) (g : C.carrier) (x : C.carrier) := by
    change (((α_ m g n).inv ≫ (β_ m g).hom ▷ n) ≫ (α_ g m n).hom) ▷ x ≫
        ((β_ (m ⊗ n) g).inv ▷ x ≫ (α_ (m ⊗ n) g x).hom) ≫
          ((c : k) • (α_ m n (g ⊗ x)).hom) =
      ((c : k) • (α_ m (g ⊗ n) x).hom) ≫ m ◁ ((β_ n g).inv ▷ x ≫ (α_ n g x).hom)
    simp [Linear.comp_smul, Linear.smul_comp, BraidedCategory.braiding_tensor_left_inv]
  iso_left (a : C.carrier) (m : C.carrier) (n : C.carrier) (x : C.carrier) := by
    change (α_ a m n).hom ▷ x ≫ (α_ a (m ⊗ n) x).hom ≫ a ◁ ((c : k) • (α_ m n x).hom) =
      ((c : k) • (α_ (a ⊗ m) n x).hom) ≫ (α_ a m (n ⊗ x)).hom
    simp [Linear.comp_smul, Linear.smul_comp]
  iso_right (m : C.carrier) (n : C.carrier) (x : C.carrier) (d : C.carrier) := by
    change (((α_ (m ⊗ n) d x).inv ≫ (β_ (m ⊗ n) d).hom ▷ x) ≫ (α_ d (m ⊗ n) x).hom) ≫
        d ◁ ((c : k) • (α_ m n x).hom) =
      ((c : k) • (α_ m n (d ⊗ x)).hom) ≫
        m ◁ (((α_ n d x).inv ≫ (β_ n d).hom ▷ x) ≫ (α_ d n x).hom) ≫
          (((α_ m d (n ⊗ x)).inv ≫ (β_ m d).hom ▷ (n ⊗ x)) ≫ (α_ d m (n ⊗ x)).hom)
    simp [Linear.comp_smul, Linear.smul_comp, BraidedCategory.braiding_tensor_left_hom]

/-- A cochain on triangles, nontrivial on the degenerate triangle `0 0 1`. -/
def cochain (c : kˣ) (i j l : Fin 2) : kˣ :=
  if i = 0 ∧ j = 0 ∧ l = 1 then c else 1

/-- The 1-simplex with edge `C` and the associator changed by a coboundary. -/
def twistedEdge (c : kˣ) : (picardSSet C hC).obj (Opposite.op (SimplexCategory.mk 1)) where
  edge _ _ _ := (picardClass k C hC).unit
  triangle _ _ := SemisimpleModuleCat.selfComposite (SemisimpleModuleCat.self C)
  triangle_isComposite _ _ :=
    SemisimpleModuleCat.isModuleComposite_selfComposite (SemisimpleModuleCat.self C)
  exists_unit _ := (picardVertex C hC).exists_unit 0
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

/-- There are two different edges over the base vertex. -/
theorem sSet_one_not_subsingleton :
    ¬ Subsingleton ((picardSSet C hC).obj (Opposite.op (SimplexCategory.mk 1))) := by
  intro hs
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  have h := hs.elim (twistedEdge C hC (Units.mk0 (2 : k) two_ne_zero)) (twistedEdge C hC 1)
  injection h with _ _ ht
  have ht' := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ht
    (0 : Fin 2)) (0 : Fin 2)) (0 : Fin 2)) (1 : Fin 2)) le_rfl) le_rfl) (Fin.zero_le _)
  let I : C.carrier := 𝟙_ C.carrier
  have he := congrArg (fun t => (BimodClass.AssocIso.iso t I I I).hom) ht'
  have he' : (2 : k) • (α_ I I I).hom = (α_ I I I).hom := by
    simp [scaledAssocIso, scaledAssociator, cochain] at he
    exact he
  have h0 : (α_ I I I).hom = 0 := by
    have : ((2 : k) - 1) • (α_ I I I).hom = 0 := by rw [sub_smul, he', one_smul, sub_self]
    norm_num at this
    exact this
  have hz : IsZero ((I ⊗ I) ⊗ I) := (IsZero.iff_id_eq_zero _).2
    (by rw [← (α_ I I I).hom_inv_id, h0, zero_comp])
  exact Simple.not_isZero I (hz.of_iso ((ρ_ _).symm ≪≫ (ρ_ _).symm))

/-- The zero functor from `C` to itself is a module functor but is not allowed in the Picard
2-group: its morphisms are equivalences. -/
theorem exists_isModuleFunctor_not_isHom :
    ∃ F : (picardClass k C hC).toBimod (picardClass k C hC).unit ⟶
        (picardClass k C hC).toBimod (picardClass k C hC).unit,
      SemisimpleModuleCat.IsModuleFunctor F ∧ ¬ (picardClass k C hC).IsHom F := by
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  let M := (SemisimpleModuleCat.self C).toBimod
  refine ⟨(FinBimodCat.toZero M ≫ FinBimodCat.ofZero M : M ⟶ M), fun m x => ?_, fun h => ?_⟩
  · refine IsZero.eq_of_src ?_ _ _
    exact FinBimodCat.isZero_zeroObject M
  · let F := (FinBimodCat.toZero M ≫ FinBimodCat.ofZero M : M ⟶ M).toFunctor
    let e := @Functor.asEquivalence _ _ _ _ F h.2
    let z := FinBimodCat.zeroObject M
    exact Simple.not_isZero (𝟙_ C.carrier) ((FinBimodCat.isZero_zeroObject M).of_iso
      (show (𝟙_ C.carrier : M.carrier) ≅ z from
        e.unitIso.app (𝟙_ C.carrier : M.carrier) ≪≫ (e.unitIso.app z).symm))

/-- The nerve at its vertex has the Picard group as fundamental group. -/
theorem exists_classes_equiv_pi_one :
    PathConnectedSpace (SSet.toTop.obj (picardSSet C hC)) ∧
      ∃ φ : PicardClasses k C ≃ HomotopyGroup.Pi 1 (SSet.toTop.obj (picardSSet C hC))
          (SSet.realizationPoint (picardVertex C hC)),
        ∀ M N Q : { M : SemisimpleModuleCat k C // M.IsInvertible },
          Nonempty (SemisimpleModuleCat.Product M.1 N.1 Q.1) →
            φ (Quot.mk _ Q) = φ (Quot.mk _ M) * φ (Quot.mk _ N) :=
  ⟨pathConnectedSpace_picardSSet hC, exists_picardClasses_equiv_pi_one hC⟩

/-- The balancing `(b ⊗ m) ⊗ n ≅ m ⊗ (b ⊗ n)` of the vertex is the inverse braiding followed by
the associator, and its associativity isomorphism is the associator. -/
theorem vertex_balancing_associator {i j l o : Fin 1} (p : i ≤ j) (q : j ≤ l) (r : l ≤ o)
    (m b n : C.carrier) :
    (((picardVertex C hC).triangle p q).functor.balancing m b n).hom =
        (β_ m b).inv ▷ n ≫ (α_ m b n).hom ∧
      (((picardVertex C hC).tetrahedron p q r).iso m b n).hom = (α_ m b n).hom :=
  ⟨rfl, rfl⟩

end Class

section Nondegenerate

open scoped Topology

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] (hC : HasTrivialMugerCenter C.carrier)
include hC

/-- The inverse is two-sided and again invertible, and an object of the class is an invertible
bimodule category. -/
theorem obj_two_sided (X : (picardClass k C hC).Obj) :
    (∃ Y : (picardClass k C hC).Obj,
      Nonempty (SemisimpleModuleCat.Product X.1 Y.1 (SemisimpleModuleCat.self C)) ∧
        Nonempty (SemisimpleModuleCat.Product Y.1 X.1 (SemisimpleModuleCat.self C))) ∧
      ((picardClass k C hC).toBimod X).IsInvertible := by
  obtain ⟨N, hN, h, h'⟩ := X.2.exists_two_sided hC
  exact ⟨⟨⟨N, hN⟩, h, h'⟩, X.2.toBimod hC⟩

/-- An associativity isomorphism of `C ⊠_C C = C`, as morphisms of `C`. -/
abbrev assocApp
    (a : BimodClass.AssocIso (SemisimpleModuleCat.selfComposite (SemisimpleModuleCat.self C))
      (SemisimpleModuleCat.selfComposite (SemisimpleModuleCat.self C))
      (SemisimpleModuleCat.selfComposite (SemisimpleModuleCat.self C))
      (SemisimpleModuleCat.selfComposite (SemisimpleModuleCat.self C)))
    (m n x : C.carrier) : (m ⊗ n) ⊗ x ⟶ m ⊗ n ⊗ x :=
  (a.iso m n x).hom

/-- The associativity isomorphism of the vertex is forced: the associator is the only one for the
product `C ⊠_C C = C` that satisfies the pentagon on four objects, so no multiple of it, with
another sign for instance, is the tetrahedron of a vertex. -/
theorem vertex_tetrahedron_unique
    (a : BimodClass.AssocIso (SemisimpleModuleCat.selfComposite (SemisimpleModuleCat.self C))
      (SemisimpleModuleCat.selfComposite (SemisimpleModuleCat.self C))
      (SemisimpleModuleCat.selfComposite (SemisimpleModuleCat.self C))
      (SemisimpleModuleCat.selfComposite (SemisimpleModuleCat.self C)))
    (h : ∀ m n x y : C.carrier,
      assocApp a (m ⊗ n) x y ≫ assocApp a m n (x ⊗ y) =
        assocApp a m n x ▷ y ≫ assocApp a m (n ⊗ x) y ≫ m ◁ assocApp a n x y)
    (m n x : C.carrier) :
    assocApp a m n x = (α_ m n x).hom := by
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  obtain ⟨β, hβ⟩ := BimodClass.AssocIso.exists_eq_smul
    (SemisimpleModuleCat.isInvertible_self.toBimod hC) (SemisimpleModuleCat.selfAssocIso C) a
  have e : ∀ p q r : C.carrier,
      assocApp a p q r = (β : k) • (α_ p q r).hom :=
    fun p q r => hβ p q r
  let I := 𝟙_ C.carrier
  have hR : ∀ {p q : C.carrier} (f : p ⟶ q), ((β : k) • f) ▷ I = (β : k) • (f ▷ I) := fun f => by
    have := (C.tensor_bilinear.2 I).1
    have := (C.tensor_bilinear.2 I).2.1
    exact ((curriedTensor C.carrier).flip.obj I).map_smul (β : k) f
  have hL : ∀ {p q : C.carrier} (f : p ⟶ q), I ◁ ((β : k) • f) = (β : k) • (I ◁ f) := fun f => by
    have := (C.tensor_bilinear.1 I).1
    have := (C.tensor_bilinear.1 I).2.1
    exact ((curriedTensor C.carrier).obj I).map_smul (β : k) f
  have hp := h I I I I
  simp only [e, hR, hL] at hp
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul] at hp
  rw [← MonoidalCategory.pentagon] at hp
  have hne : ((α_ I I I).hom ▷ I ≫ (α_ I (I ⊗ I) I).hom ≫ I ◁ (α_ I I I).hom) ≠ 0 := by
    intro h0
    have hz : IsZero (((I ⊗ I) ⊗ I) ⊗ I) := (IsZero.iff_id_eq_zero _).2 (by
      rw [← (whiskerRightIso (α_ I I I) I ≪≫ α_ I (I ⊗ I) I ≪≫
        whiskerLeftIso I (α_ I I I)).hom_inv_id]
      simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
      rw [h0, zero_comp])
    exact Simple.not_isZero I (hz.of_iso ((ρ_ _ ≪≫ ρ_ _ ≪≫ ρ_ _).symm))
  have hb := smul_left_injective k hne hp
  have hb' : (β : k) = 1 := by
    have h3 : (β : k) * (β : k) * ((β : k) - 1) = 0 := by
      have hb'' : (β : k) * (β : k) = (β : k) * ((β : k) * (β : k)) := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hb
      linear_combination -hb''
    simpa [sub_eq_zero] using h3
  rw [e, hb', one_smul]

/-- The edge of every vertex is forced: as a module category it is equivalent to `C`, so no other
invertible module category can stand at the base point. -/
theorem vertex_edge_forced
    (x : (picardSSet C hC).obj (Opposite.op (SimplexCategory.mk 0))) (i : Fin 1) :
    (x.edge i i le_rfl).1.IsEquivalent (SemisimpleModuleCat.self C) := by
  obtain ⟨U, hU, -⟩ := x.exists_unit i
  exact SemisimpleModuleCat.isEquivalent_of_toBimod
    (BimoduleEquivalentSanity.trans ⟨U, hU⟩
      (BimoduleEquivalentSanity.symm ⟨SemisimpleModuleCat.selfToRegular C,
        inferInstanceAs (𝟭 C.carrier).IsEquivalence⟩))

/-- The nerve is a Kan complex with the homotopy groups of `BPic(C)`. -/
theorem sSet_homotopy :
    SSet.KanComplex (picardSSet C hC) ∧ PathConnectedSpace (SSet.toTop.obj (picardSSet C hC)) ∧
      Nonempty (π_ 2 (SSet.toTop.obj (picardSSet C hC))
          (SSet.realizationPoint (picardVertex C hC)) ≃*
        (Skeleton C.carrier)ˣ) ∧
      Nonempty (π_ 3 (SSet.toTop.obj (picardSSet C hC))
          (SSet.realizationPoint (picardVertex C hC)) ≃*
        kˣ) ∧
      ∀ n, 4 ≤ n → Subsingleton
        (π_ n (SSet.toTop.obj (picardSSet C hC)) (SSet.realizationPoint (picardVertex C hC))) :=
  ⟨kanComplex_picardSSet hC, pathConnectedSpace_picardSSet hC,
    nonempty_pi_two_picard_mulEquiv hC, nonempty_pi_three_picard_mulEquiv hC,
    fun _ hn => subsingleton_pi_picard_of_four_le hC hn⟩

/-- In every presentation the automorphisms of the unit are the invertible objects of `C`. -/
theorem presentation_aut_unit {P : Type (w + 2)} [Category.{w + 2} P] [MonoidalCategory P]
    [IsCategoricalGroup P] (d : PicardPresentation k C hC P) :
    Nonempty (Aut (𝟙_ P) ≃* (Skeleton C.carrier)ˣ) := by
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  have : SSet.KanComplex (picardClass k C hC).sSet := kanComplex_picardSSet hC
  obtain ⟨e⟩ := BimodClass.nonempty_pi_two_mulEquiv (picardVertex C hC) d
  obtain ⟨e'⟩ := nonempty_pi_two_picard_mulEquiv hC
  exact ⟨e.symm.trans e'⟩

end Nondegenerate

section SelfProduct

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier]

/-- The value of a product of `C` with itself at two objects, as an object of `C`. -/
abbrev productObj (c : SemisimpleModuleCat.Product (SemisimpleModuleCat.self C)
    (SemisimpleModuleCat.self C) (SemisimpleModuleCat.self C)) (a b : C.carrier) : C.carrier :=
  (c.1.functor.functor.obj a).obj b

/-- Every product of `C` with itself is the tensor product followed by tensoring with its value
at two unit objects. -/
theorem nonempty_product_self_iso (c : SemisimpleModuleCat.Product (SemisimpleModuleCat.self C)
    (SemisimpleModuleCat.self C) (SemisimpleModuleCat.self C)) (a b : C.carrier) :
    Nonempty (productObj c a b ≅ a ⊗ b ⊗ productObj c (𝟙_ C.carrier) (𝟙_ C.carrier)) := by
  have e₁ (x m n : C.carrier) : Nonempty (productObj c (x ⊗ m) n ≅ x ⊗ productObj c m n) :=
    letI := c.1.leftLinear n
    ⟨(Functor.LeftLinear.μₗIso (c.1.functor.functor.flip.obj n) x m).symm⟩
  have e₂ {x y : C.carrier} (i : x ≅ y) (z : C.carrier) :
      Nonempty (productObj c x z ≅ productObj c y z) := ⟨(c.1.functor.functor.mapIso i).app z⟩
  have e₃ {x y : C.carrier} (i : x ≅ y) (z : C.carrier) :
      Nonempty (productObj c z x ≅ productObj c z y) := ⟨(c.1.functor.functor.obj z).mapIso i⟩
  have e₄ : Nonempty (productObj c (b ⊗ 𝟙_ C.carrier) (𝟙_ C.carrier) ≅
      productObj c (𝟙_ C.carrier) (b ⊗ 𝟙_ C.carrier)) :=
    ⟨c.1.functor.balancing (𝟙_ C.carrier) b (𝟙_ C.carrier)⟩
  obtain ⟨i₁⟩ := e₂ (ρ_ a).symm b
  obtain ⟨i₂⟩ := e₁ a (𝟙_ C.carrier) b
  obtain ⟨i₃⟩ := e₃ (ρ_ b).symm (𝟙_ C.carrier)
  obtain ⟨i₄⟩ := e₁ b (𝟙_ C.carrier) (𝟙_ C.carrier)
  obtain ⟨i₅⟩ := e₄
  exact ⟨i₁ ≪≫ i₂ ≪≫ whiskerLeftIso a (i₃ ≪≫ i₅.symm ≪≫ i₄)⟩

end SelfProduct

section Vertex

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] (hC : HasTrivialMugerCenter C.carrier)

/-- The product of the base vertex. -/
abbrev vertexProduct : SemisimpleModuleCat.Product (SemisimpleModuleCat.self C)
    (SemisimpleModuleCat.self C) (SemisimpleModuleCat.self C) :=
  ⟨(picardVertex C hC).triangle (le_refl 0) (le_refl 0),
    (picardVertex C hC).triangle_isComposite (le_refl 0) (le_refl 0)⟩

/-- The base vertex is at the unit object of `C`: up to isomorphism its product is the only
product of `C` with itself that sends two unit objects to the unit object. -/
theorem product_iso_vertex_iff (c : SemisimpleModuleCat.Product (SemisimpleModuleCat.self C)
    (SemisimpleModuleCat.self C) (SemisimpleModuleCat.self C)) :
    (∀ a b : C.carrier, Nonempty (productObj c a b ≅ productObj (vertexProduct hC) a b)) ↔
      Nonempty (productObj c (𝟙_ C.carrier) (𝟙_ C.carrier) ≅ 𝟙_ C.carrier) := by
  have e (a b : C.carrier) : Nonempty (productObj (vertexProduct hC) a b ≅ a ⊗ b) :=
    ⟨Iso.refl _⟩
  refine ⟨fun h => ?_, fun ⟨i⟩ a b => ?_⟩
  · obtain ⟨i⟩ := h (𝟙_ C.carrier) (𝟙_ C.carrier)
    obtain ⟨j⟩ := e (𝟙_ C.carrier) (𝟙_ C.carrier)
    exact ⟨i ≪≫ j ≪≫ λ_ _⟩
  · obtain ⟨j⟩ := nonempty_product_self_iso c a b
    obtain ⟨l⟩ := e a b
    exact ⟨j ≪≫ whiskerLeftIso a (whiskerLeftIso b i ≪≫ ρ_ b) ≪≫ l.symm⟩

/-- The identity of `C`, with the inverse braiding as right lineator, carries the product of the
base vertex to the multiplication of the regular bimodule category. -/
theorem vertex_isInduced {i j l : Fin 1} (p : i ≤ j) (q : j ≤ l) :
    ((picardVertex C hC).triangle p q).IsInduced
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
      (SemisimpleModuleCat.selfToRegular C) (SemisimpleModuleCat.selfToRegular C)
      (SemisimpleModuleCat.selfToRegular C) := by
  refine ⟨fun m n => Iso.refl _, ?_,
    fun (m : C.carrier) (b : C.carrier) (n : C.carrier) => ?_,
    fun (a : C.carrier) (m : C.carrier) (n : C.carrier) => ?_,
    fun (m : C.carrier) (n : C.carrier) (c : C.carrier) => ?_⟩
  · intro m m' n n' f g
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change ((β_ m b).inv ▷ n ≫ (α_ m b n).hom) ≫ 𝟙 _ ≫ m ◁ 𝟙 (b ⊗ n) =
      𝟙 _ ≫ (β_ m b).inv ▷ n ≫ (α_ m b n).hom
    simp
  · change (α_ a m n).hom ≫ 𝟙 _ ≫ a ◁ 𝟙 (m ⊗ n) = 𝟙 _ ≫ 𝟙 (a ⊗ m) ▷ n ≫ (α_ a m n).hom
    simp
  · change (((α_ m c n).inv ≫ (β_ m c).hom ▷ n) ≫ (α_ c m n).hom) ≫ (β_ (m ⊗ n) c).inv ≫
        𝟙 (m ⊗ n) ▷ c = 𝟙 _ ≫ m ◁ (β_ n c).inv ≫ (α_ m n c).inv
    simp [BraidedCategory.braiding_tensor_left_inv]

/-- Every vertex is joined to the base vertex, so another product at the vertex changes the base
point only within its component. -/
theorem exists_edge_to_vertex
    (v : (picardSSet C hC).obj (Opposite.op (SimplexCategory.mk 0))) :
    ∃ e, (picardSSet C hC).δ 1 e = picardVertex C hC ∧ (picardSSet C hC).δ 0 e = v := by
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  exact BimodClass.exists_δ_eq (picardModelPresentation hC) _ v

/-- A vertex with edge `C` and the tensor product as product is the base vertex. -/
theorem eq_vertex_of_triangle
    (v : (picardSSet C hC).obj (Opposite.op (SimplexCategory.mk 0)))
    (he : v.edge = (picardVertex C hC).edge)
    (hc : HEq (@BimodClass.Simplex.triangle _ _ _ _ _ _ v)
      (@BimodClass.Simplex.triangle _ _ _ _ _ _ (picardVertex C hC))) :
    v = picardVertex C hC := by
  obtain ⟨e, c, hcc, t, hu, hp⟩ := v
  subst he
  obtain rfl := eq_of_heq hc
  suffices H : @t = fun {_ _ _ _} _ _ _ => SemisimpleModuleCat.selfAssocIso C by
    subst H; rfl
  funext i j l m p q r
  obtain rfl := Subsingleton.elim (α := Fin 1) i 0
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  obtain rfl := Subsingleton.elim (α := Fin 1) l 0
  obtain rfl := Subsingleton.elim (α := Fin 1) m 0
  exact BimodClass.AssocIso.ext_of_hom fun a b x => vertex_tetrahedron_unique hC (t p q r)
    (fun a b x d => hp p q r (le_refl (0 : Fin 1)) a b x d) a b x

end Vertex

section Semisimple

open FurtherTheory FurtherTheory.PicardClosure

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier]

/-- Over any braided semisimple category the Picard classes are a group: any two have a product, and
the class of a product is the product of the classes. -/
theorem exists_group_picardClasses :
    ∃ G : Group (PicardClasses k C),
      ∀ M N : { M : SemisimpleModuleCat k C // M.IsInvertible },
        (∃ Q : { M : SemisimpleModuleCat k C // M.IsInvertible },
          Nonempty (SemisimpleModuleCat.Product M.1 N.1 Q.1)) ∧
        ∀ Q : { M : SemisimpleModuleCat k C // M.IsInvertible },
          Nonempty (SemisimpleModuleCat.Product M.1 N.1 Q.1) →
            (Quot.mk _ Q : PicardClasses k C) = G.mul (Quot.mk _ M) (Quot.mk _ N) := by
  refine ⟨PicardClasses.group, fun M N => ⟨?_, fun Q ⟨c⟩ => (mk_mul_mk c).symm⟩⟩
  obtain ⟨P, ⟨c⟩⟩ := exists_product_of_isInvertible M.1 N.2
  exact ⟨⟨P, isInvertible_product_of_fusion c M.2 N.2⟩, ⟨c⟩⟩

attribute [local instance] PicardClasses.group BrauerPicardClasses.group in
/-- **The Picard group is the subgroup of the Brauer–Picard group** that consists of the classes of
those invertible bimodule categories that come from module categories. -/
theorem exists_subgroup_brauerPicard :
    ∃ φ : PicardClasses k C →* BrauerPicardClasses k C, Function.Injective φ ∧
      (∀ M, φ (PicardClasses.mk M) =
        BrauerPicardClasses.mk ⟨M.1.toBimod, isInvertible_toBimod_of_fusion M.2⟩) ∧
      ∀ (M : SemisimpleModuleCat k C) (hM : M.toBimod.IsInvertible),
        BrauerPicardClasses.mk ⟨M.toBimod, hM⟩ ∈ φ.range := by
  let ψ (M : { M : SemisimpleModuleCat k C // M.IsInvertible }) : BrauerPicardClasses k C :=
    BrauerPicardClasses.mk ⟨M.1.toBimod, isInvertible_toBimod_of_fusion M.2⟩
  have hψ (M N) : ψ M = ψ N ↔ M.1.IsEquivalent N.1 :=
    (BrauerPicardGroupSanity.mk_eq_mk_iff _ _).trans
      (SemisimpleModuleCatSanity.isEquivalent_iff_toBimod _ _).symm
  refine ⟨MonoidHom.mk' (Quot.lift ψ fun M N h => (hψ M N).2 h) fun x y => ?_, fun x y h => ?_,
    fun M => rfl, fun M hM => ⟨.mk ⟨M, isInvertible_of_isInvertible_toBimod hM⟩, rfl⟩⟩
  · induction x using Quot.ind with | _ M => ?_
    induction y using Quot.ind with | _ N => ?_
    obtain ⟨P, ⟨c⟩⟩ := exists_product_of_isInvertible M.1 N.2
    exact (congrArg _ (mk_mul_mk (Q := ⟨P, isInvertible_product_of_fusion c M.2 N.2⟩) c)).trans
      (BrauerPicardGroupSanity.mk_mul_mk c.1).symm
  · induction x using Quot.ind with | _ M => ?_
    induction y using Quot.ind with | _ N => ?_
    exact Quot.sound ((hψ M N).1 h)

/-- The map from Picard classes to classes of bimodule categories is injective, has invertible
values and sends products to composites: the Picard group is a subgroup of the Brauer–Picard
group. -/
theorem classes_injective_into_bimod
    (M N Q : { M : SemisimpleModuleCat k C // M.IsInvertible }) :
    (M.1.toBimod.IsEquivalent N.1.toBimod ↔ (Quot.mk _ M : PicardClasses k C) = Quot.mk _ N) ∧
      M.1.toBimod.IsInvertible ∧
      (Nonempty (SemisimpleModuleCat.Product M.1 N.1 Q.1) →
        Nonempty (FinBimodCat.Composite M.1.toBimod N.1.toBimod Q.1.toBimod)) := by
  refine ⟨⟨fun h => class_eq C M N (SemisimpleModuleCat.isEquivalent_of_toBimod h), fun h => ?_⟩,
    isInvertible_toBimod_of_fusion M.2, fun ⟨c⟩ => ⟨c.1⟩⟩
  obtain ⟨F, -, hF⟩ := isEquivalent_of_class_eq C M N h
  exact ⟨F, hF⟩

/-- The invertible module categories are those whose bimodule category is invertible. -/
theorem isInvertible_iff_toBimod (M : SemisimpleModuleCat k C) :
    M.IsInvertible ↔ M.toBimod.IsInvertible :=
  isInvertible_iff_isInvertible_toBimod

/-- An inverse on one side is an inverse on both. -/
theorem nonempty_product_comm {M N : SemisimpleModuleCat k C}
    (h : Nonempty (SemisimpleModuleCat.Product M N (SemisimpleModuleCat.self C))) :
    Nonempty (SemisimpleModuleCat.Product N M (SemisimpleModuleCat.self C)) :=
  nonempty_product_symm h

omit [BraidedCategory C.carrier] in
/-- No exact module category is left out: over a semisimple category these are the semisimple
ones. -/
theorem isExactModuleCategory_iff_isSemisimple (M : Type (w + 1)) [Category.{w} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C.carrier M] [ActionLinear k C.carrier M]
    [IsFiniteAbelian k M] : IsExactModuleCategory k C.carrier M ↔ IsSemisimple M := by
  have := C.isFiniteAbelian
  refine ⟨fun _ => ?_, fun _ => isExactModuleCategory_of_isSemisimple k C.carrier M⟩
  exact FusionFieldTheory.Dualizable.isSemisimple_of_projective k
    (IsExactModuleCategory.projective_of_projective_unit k C.carrier
      (projective_of_isSemisimple_of_isLocallyFinite k _))

end Semisimple

section Fusion

open FurtherTheory Simplicial

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

variable (k C) in
/-- The unit `C` and its product `C ⊠_C C = C`, as a vertex of the nerve of the invertible module
categories over any braided fusion category. -/
def unitVertex : (invertibleModules k C).sSet _⦋0⦌ where
  edge _ _ _ := (invertibleModules k C).unit
  triangle _ _ := SemisimpleModuleCat.selfComposite (SemisimpleModuleCat.self C)
  triangle_isComposite _ _ :=
    SemisimpleModuleCat.isModuleComposite_selfComposite (SemisimpleModuleCat.self C)
  exists_unit _ :=
    (SemisimpleModuleCat.selfComposite (SemisimpleModuleCat.self C)).exists_unit_of_idempotent
      ⟨_, ⟨(SemisimpleModuleCat.selfComposite (SemisimpleModuleCat.self C)).postcomp
        (SemisimpleModuleCat.selfToRegular C) (inferInstanceAs (𝟭 C.carrier).IsEquivalence)⟩⟩
  tetrahedron _ _ _ := SemisimpleModuleCat.selfAssocIso C
  pentagon _ _ _ _ (a : C.carrier) (b : C.carrier) (c : C.carrier) (d : C.carrier) :=
    (MonoidalCategory.pentagon a b c d).symm

attribute [local instance] PicardClasses.group in
/-- Over any braided fusion category the Picard group is the fundamental group of the nerve of the
invertible module categories. -/
theorem nonempty_mulEquiv_pi_one :
    PathConnectedSpace (SSet.toTop.obj (invertibleModules k C).sSet) ∧
      Nonempty (PicardClasses k C ≃*
        HomotopyGroup.Pi 1 (SSet.toTop.obj (invertibleModules k C).sSet)
          (SSet.realizationPoint (unitVertex k C))) := by
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  have : SSet.KanComplex (invertibleModules k C).sSet :=
    BimodClass.kanComplex_sSet picardGroupoidPresentation
  obtain ⟨φ, hφ⟩ := BimodClass.exists_pi_one_equiv (unitVertex k C) picardGroupoidPresentation
  obtain ⟨ψ, -⟩ := exists_mulEquiv_picardGroup (k := k) (C := C)
  exact ⟨SSet.pathConnectedSpace_toTop (v := unitVertex k C)
    (BimodClass.exists_δ_eq picardGroupoidPresentation (unitVertex k C)),
    ⟨ψ.trans (MulEquiv.mk φ hφ)⟩⟩

end Fusion

section Unique

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] (hC : HasTrivialMugerCenter C.carrier)
  {P : Type (w + 2)} [Category.{w + 2} P] [MonoidalCategory P]
include hC

/-- Two presentations are monoidally equivalent. -/
theorem presentation_unique (d : PicardPresentation k C hC P) {P' : Type (w + 2)}
    [Category.{w + 2} P'] [MonoidalCategory P'] (d' : PicardPresentation k C hC P') :
    ∃ e : P ≌ P', Nonempty e.functor.Monoidal :=
  BimodClass.GroupPresentation.exists_monoidalEquivalence d d'

/-- A presentation is the categorical group of braided autoequivalences, associativity included:
a monoidal category that is not monoidally equivalent to that one, whatever its groups of classes
and of automorphisms of the unit, is not presented. -/
theorem isEmpty_presentation_of_not_equivalent
    (hP : ¬ ∃ e : P ≌ BraidedAutGroupoid k C.carrier, Nonempty e.functor.Monoidal) :
    IsEmpty (PicardPresentation k C hC P) := by
  refine ⟨fun d => hP ?_⟩
  have := isEquivalence_picardComparison hC d
  exact ⟨(picardComparison hC d).asEquivalence, exists_picardComparison_monoidal hC d⟩

end Unique

section Inversion

open InversionExample groupCohomology

attribute [local instance] linesBraided lines_isFusion lines_isSemisimple

/-- The character of degree, as an automorphism of the identity compatible with products. -/
abbrev degreeTwist : 𝟭 lines.carrier ≅ 𝟭 lines.carrier :=
  VecG.characterIso (mulAbelianCocycles₃.toCocycle cocycle) character.toMonoidHom

/-- It moves the line of degree one. -/
theorem degreeTwist_app_ne_id :
    degreeTwist.hom.app (VecG.single ℂ (mulAbelianCocycles₃.toCocycle cocycle)
      (Multiplicative.ofAdd (1 : ZMod 3))) ≠ 𝟙 _ := fun h => by
  let X : VecG ℂ (mulAbelianCocycles₃.toCocycle cocycle) :=
    VecG.single ℂ (mulAbelianCocycles₃.toCocycle cocycle) (Multiplicative.ofAdd (1 : ZMod 3))
  have e := congrArg (fun f => VecG.mat f (PUnit.unit : X.ι) (PUnit.unit : X.ι)) h
  have e1 := (VecG.mat_mono_apply (k := ℂ) (X := X) (Y := X) (Equiv.refl X.ι)
    (VecG.Obj.DegPreserving.refl _) (fun i => (character.toMonoidHom (X.deg i) : ℂ))
    PUnit.unit PUnit.unit).trans (if_pos rfl)
  have e2 : VecG.mat (𝟙 X) (PUnit.unit : X.ι) PUnit.unit = (1 : ℂ) := by
    rw [VecG.mat_id, Matrix.one_apply_eq]
  have e3 : (character 1 : ℂˣ) = 1 := Units.ext (e1.symm.trans (e.trans e2))
  rw [character, AddChar.zmodChar_apply, isPrimitiveRoot_root.pow_eq_one_iff_dvd] at e3
  revert e3
  decide

/-- The line of degree `a`. -/
abbrev lineOf (a : ZMod 3) : lines.carrier :=
  VecG.single ℂ (mulAbelianCocycles₃.toCocycle cocycle) (Multiplicative.ofAdd a)

/-- Over the lines of `ℤ/3` the product of the base vertex adds the degrees of lines. -/
theorem vertex_product_lines (a b : ZMod 3) :
    Nonempty (productObj (vertexProduct lines_hasTrivialMugerCenter) (lineOf a) (lineOf b) ≅
      lineOf (a + b)) :=
  VecG.nonempty_single_tensor_single_iso (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)

/-- Over the lines of `ℤ/3` the line of degree one braids with itself by `ω`, and the balancing of
the base vertex moves it past itself by `ω⁻¹`. -/
theorem vertex_balancing_line {i j l : Fin 1} (p : i ≤ j) (q : j ≤ l) :
    (((picardVertex lines lines_hasTrivialMugerCenter).triangle p q).functor.balancing
      (lineOf 1) (lineOf 1) (lineOf 1)).hom =
        ((root⁻¹ : ℂˣ) : ℂ) • (α_ (lineOf 1) (lineOf 1) (lineOf 1)).hom := by
  have h : (β_ (lineOf 1) (lineOf 1)).inv = ((root⁻¹ : ℂˣ) : ℂ) • 𝟙 (lineOf 1 ⊗ lineOf 1) :=
    (VecG.braiding_inv_single_self cocycle (Multiplicative.ofAdd 1)).trans
      (congrArg (fun u : ℂˣ => ((u⁻¹ : ℂˣ) : ℂ) • 𝟙 (lineOf 1 ⊗ lineOf 1)) (pow_one root))
  change (β_ (lineOf 1) (lineOf 1)).inv ▷ lineOf 1 ≫
    (α_ (lineOf 1) (lineOf 1) (lineOf 1)).hom = _
  rw [h, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp]

/-- Over the lines of `ℤ/3` some equivalence of `C` as a bimodule category is not a morphism of
the Picard 2-group: its morphisms are module functors. -/
theorem exists_equivalence_not_isHom :
    ∃ F : (picardClass ℂ lines lines_hasTrivialMugerCenter).toBimod
          (picardClass ℂ lines lines_hasTrivialMugerCenter).unit ⟶
        (picardClass ℂ lines lines_hasTrivialMugerCenter).toBimod
          (picardClass ℂ lines lines_hasTrivialMugerCenter).unit,
      F.toFunctor.IsEquivalence ∧
        ¬ (picardClass ℂ lines lines_hasTrivialMugerCenter).IsHom F :=
  ⟨SemisimpleModuleCatSanity.twistedSelf degreeTwist
      (VecG.characterIso_hom_app_tensor _ _) (VecG.characterIso_hom_app_unit _ _),
    inferInstanceAs (𝟭 lines.carrier).IsEquivalence,
    fun h => SemisimpleModuleCatSanity.not_isModuleFunctor_twistedSelf _ _ _ _
      degreeTwist_app_ne_id h.1⟩

/-- Over the lines of `ℤ/3` some presentation of `C ⊠_C C = C` by bimodule categories is not
allowed in the Picard 2-group: products of module categories are. -/
theorem exists_not_isComposite :
    ∃ c : FinBimodCat.Composite
        ((picardClass ℂ lines lines_hasTrivialMugerCenter).toBimod
          (picardClass ℂ lines lines_hasTrivialMugerCenter).unit)
        ((picardClass ℂ lines lines_hasTrivialMugerCenter).toBimod
          (picardClass ℂ lines lines_hasTrivialMugerCenter).unit)
        ((picardClass ℂ lines lines_hasTrivialMugerCenter).toBimod
          (picardClass ℂ lines lines_hasTrivialMugerCenter).unit),
      ¬ (picardClass ℂ lines lines_hasTrivialMugerCenter).IsComposite c :=
  ⟨SemisimpleModuleCatSanity.twistedSelfComposite degreeTwist
      (VecG.characterIso_hom_app_tensor _ _) (VecG.characterIso_hom_app_unit _ _),
    fun h => SemisimpleModuleCatSanity.not_product_twistedSelfComposite _ _ _ _
      degreeTwist_app_ne_id ⟨_, h⟩ rfl⟩

/-- Over the lines of `ℤ/3` the nerve has a non-trivial third homotopy group at the base vertex:
it remembers the scalars of the associativity isomorphisms, which the nerve of the group of
classes forgets. -/
theorem pi_three_vertex_lines_nontrivial :
    Nontrivial (HomotopyGroup.Pi 3 (SSet.toTop.obj (picardSSet lines lines_hasTrivialMugerCenter))
      (SSet.realizationPoint (picardVertex lines lines_hasTrivialMugerCenter))) := by
  obtain ⟨-, -, -, ⟨e⟩, -⟩ := sSet_homotopy (C := lines) lines_hasTrivialMugerCenter
  have hne : (1 : ℂˣ) ≠ -1 := fun h => absurd (congrArg (fun u : ℂˣ => (u : ℂ).re) h) (by norm_num)
  exact ⟨e.symm 1, e.symm (-1), fun h => hne (e.symm.injective h)⟩

/-- Over the lines of `ℤ/3` a simplex of dimension three is not given by its faces: the nerve
keeps the associativity isomorphism. -/
theorem exists_ne_three_simplex_same_faces :
    ∃ x y : (picardSSet lines lines_hasTrivialMugerCenter).obj
        (Opposite.op (SimplexCategory.mk 3)),
      (∀ r : Fin 4, (picardSSet lines lines_hasTrivialMugerCenter).δ r x =
          (picardSSet lines lines_hasTrivialMugerCenter).δ r y) ∧ x ≠ y := by
  by_contra h
  have : SSet.KanComplex (picardSSet lines lines_hasTrivialMugerCenter) :=
    kanComplex_picardSSet lines_hasTrivialMugerCenter
  let v := picardVertex lines lines_hasTrivialMugerCenter
  have hv : Subsingleton (HomotopyGroup.Pi 3
      (SSet.toTop.obj (picardSSet lines lines_hasTrivialMugerCenter))
      (SSet.realizationPoint v)) :=
    SSet.subsingleton_pi_of_forall_sphere (n := 2) fun s hs =>
      Classical.byContradiction fun hne =>
        h ⟨s, SSet.constSimplex v 3, fun r => (hs r).trans (SSet.δ_constSimplex v r).symm, hne⟩
  exact not_nontrivial_iff_subsingleton.2 hv pi_three_vertex_lines_nontrivial

/-- In a presentation for the lines of `ℤ/3` the automorphisms of the unit are the three invertible
lines, not the invertible objects of the centre. -/
theorem exists_presentation_aut_unit_lines :
    ∃ (P : Type 2) (_ : Category.{2} P) (_ : MonoidalCategory P)
      (_ : PicardPresentation ℂ lines lines_hasTrivialMugerCenter P),
      Nonempty (Aut (𝟙_ P) ≃* (Skeleton lines.carrier)ˣ) := by
  obtain ⟨P, iC, iM, ⟨d⟩⟩ := exists_presentation lines lines_hasTrivialMugerCenter
  have := d.isCategoricalGroup
  exact ⟨P, iC, iM, d, presentation_aut_unit lines_hasTrivialMugerCenter d⟩

/-- Some invertible module category over the lines of `ℤ/3` is not equivalent to `C`. -/
theorem exists_lines_obj_not_unit : ∃ M : (picardClass ℂ lines lines_hasTrivialMugerCenter).Obj,
    ¬ M.1.IsEquivalent (SemisimpleModuleCat.self lines) := by
  by_contra hne
  push Not at hne
  have key : ∀ x : PicardClasses ℂ lines, x = unitClass lines := by
    intro x
    induction x using Quot.ind with
    | _ M => exact Quot.sound (hne M)
  exact inversionAut_ne_one ((picardClassesEquiv lines_hasTrivialMugerCenter).symm.injective
    ((key _).trans (key _).symm))

/-- Over the lines of `ℤ/3` two different edges are loops at the base vertex, one of them an
invertible module category other than `C`: the nerve is not the set of classes. -/
theorem exists_loops_ne :
    ∃ (hC : HasTrivialMugerCenter lines.carrier)
      (x y : (picardSSet lines hC).obj (Opposite.op (SimplexCategory.mk 1))), x ≠ y ∧
        (picardSSet lines hC).δ 0 x = picardVertex lines hC ∧
        (picardSSet lines hC).δ 1 x = picardVertex lines hC ∧
        (picardSSet lines hC).δ 0 y = picardVertex lines hC ∧
        (picardSSet lines hC).δ 1 y = picardVertex lines hC ∧
        ¬ (x.edge (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _)).1.IsEquivalent
          (SemisimpleModuleCat.self lines) := by
  have hC := lines_hasTrivialMugerCenter
  obtain ⟨M, hM⟩ := exists_lines_obj_not_unit
  have := simple_unit_of_isSemisimple (C := lines.carrier) ℂ
  have := (picardModelPresentation hC).isCategoricalGroup
  have key : ∀ X : (picardClass ℂ lines hC).Obj,
      ∃ z : (picardSSet lines hC).obj (Opposite.op (SimplexCategory.mk 1)),
        (picardSSet lines hC).δ 0 z = picardVertex lines hC ∧
          (picardSSet lines hC).δ 1 z = picardVertex lines hC ∧ z.edge 0 1 (Fin.zero_le _) = X := by
    intro X
    obtain ⟨z, h₀, h₁, hz⟩ := BimodClass.exists_simplex_edge
      (picardModelPresentation hC) (picardVertex lines hC) (picardVertex lines hC) X
    refine ⟨z, Eq.trans ?_ h₁, Eq.trans ?_ h₀, hz⟩
    · exact congrArg (fun f => z.pullback (picardClass ℂ lines hC) f)
        (OrderHom.ext _ _ (funext fun a => by fin_cases a; rfl))
    · exact congrArg (fun f => z.pullback (picardClass ℂ lines hC) f)
        (OrderHom.ext _ _ (funext fun a => by fin_cases a; rfl))
  obtain ⟨x, hx₀, hx₁, hx⟩ := key M
  obtain ⟨y, hy₀, hy₁, hy⟩ := key (picardClass ℂ lines hC).unit
  refine ⟨hC, x, y, fun h => hM ?_, hx₀, hx₁, hy₀, hy₁,
    fun h => hM ((congrArg Subtype.val hx) ▸ h)⟩
  have e : M = (picardClass ℂ lines hC).unit :=
    hx.symm.trans ((congrArg (fun z => z.edge 0 1 (Fin.zero_le _)) h).trans hy)
  rw [e]
  exact ⟨𝟙 _, SemisimpleModuleCat.isModuleFunctor_id _,
    (inferInstance : (𝟭 lines.carrier).IsEquivalence)⟩

/-- An edge of the nerve is not determined by its two end points. -/
theorem exists_ne_loops :
    ∃ (hC : HasTrivialMugerCenter lines.carrier)
      (x y : (picardSSet lines hC).obj (Opposite.op (SimplexCategory.mk 1))),
      (picardSSet lines hC).δ 0 x = (picardSSet lines hC).δ 0 y ∧
        (picardSSet lines hC).δ 1 x = (picardSSet lines hC).δ 1 y ∧ x ≠ y := by
  obtain ⟨hC, x, y, hne, hx₀, hx₁, hy₀, hy₁, -⟩ := exists_loops_ne
  exact ⟨hC, x, y, hx₀.trans hy₀.symm, hx₁.trans hy₁.symm, hne⟩

/-- Over the lines of `ℤ/3` a presentation has objects that no morphism joins. -/
theorem exists_presentation_two_components :
    ∃ (hC : HasTrivialMugerCenter lines.carrier)
      (P : Type 2) (_ : Category.{2} P) (_ : MonoidalCategory P)
      (_ : PicardPresentation ℂ lines hC P) (X Y : P), IsEmpty (X ⟶ Y) := by
  have hC := lines_hasTrivialMugerCenter
  obtain ⟨M, hM⟩ := exists_lines_obj_not_unit
  obtain ⟨X, F, hF⟩ := (picardModelPresentation hC).exists_obj M
  obtain ⟨Y, G, hG⟩ := (picardModelPresentation hC).exists_obj (picardClass ℂ lines hC).unit
  refine ⟨hC, PicardModel hC, inferInstance, inferInstance,
    picardModelPresentation hC, X, Y, ⟨fun f => hM ?_⟩⟩
  exact SemisimpleModuleCatSanity.isEquivalent_trans
    (SemisimpleModuleCatSanity.isEquivalent_symm ⟨F, hF.1.1, hF.2⟩)
    (SemisimpleModuleCatSanity.isEquivalent_trans
      ⟨_, ((picardModelPresentation hC).map_isEquiv f).1.1,
        ((picardModelPresentation hC).map_isEquiv f).2⟩ ⟨G, hG.1.1, hG.2⟩)

/-- Over the lines of `ℤ/3` a presentation has only module functors as automorphisms of its unit
object: the identity of `C` twisted by a character is none. -/
theorem exists_presentation_unit_automorphisms :
    ∃ (P : Type 2) (_ : Category.{2} P) (_ : MonoidalCategory P)
      (d : PicardPresentation ℂ lines lines_hasTrivialMugerCenter P),
      (d.obj (𝟙_ P)).1.IsEquivalent (SemisimpleModuleCat.self lines) ∧
        ∀ f : 𝟙_ P ⟶ 𝟙_ P, SemisimpleModuleCat.IsModuleFunctor (d.map f) := by
  let d := picardModelPresentation (C := lines) lines_hasTrivialMugerCenter
  obtain ⟨F, hF⟩ := d.exists_unit
  exact ⟨PicardModel lines_hasTrivialMugerCenter, inferInstance, inferInstance, d,
    ⟨F, hF.1.1, hF.2⟩, fun f => (d.map_isEquiv f).1.1⟩

/-- Over the lines of `ℤ/3` the bimodule category of some object of the class is not that of
`C`. -/
theorem exists_obj_bimod_not_unit :
    ∃ X : (picardClass ℂ lines lines_hasTrivialMugerCenter).Obj,
      ¬ ((picardClass ℂ lines lines_hasTrivialMugerCenter).toBimod X).IsEquivalent
        (SemisimpleModuleCat.self lines).toBimod := by
  obtain ⟨M, hM⟩ := exists_lines_obj_not_unit
  exact ⟨M, fun h => hM (SemisimpleModuleCat.isEquivalent_of_toBimod h)⟩

end Inversion

section NonExamples

attribute [local instance] Square.leftAction Square.preadditive Square.linear

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] (hC : HasTrivialMugerCenter C.carrier)
include hC

/-- The sum `C ⊕ C` is not invertible: it has a non-scalar endomorphism of the identity. -/
theorem not_isInvertible_square_self : ¬ (SemisimpleModuleCat.self C).square.IsInvertible := by
  intro h
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  let M := (SemisimpleModuleCat.self C).square
  let η : 𝟙 M.toBimod ⟶ 𝟙 M.toBimod :=
    ⟨{ app := fun (m : C.carrier × C.carrier) => ((𝟙 m.1, 0) : m ⟶ m)
       naturality := fun (m m' : C.carrier × C.carrier) (f : m ⟶ m') =>
        Prod.ext (show f.1 ≫ 𝟙 m'.1 = 𝟙 m.1 ≫ f.1 by simp)
          (show f.2 ≫ (0 : m'.2 ⟶ m'.2) = (0 : m.2 ⟶ m.2) ≫ f.2 by simp) },
      fun (c : C.carrier) (m : C.carrier × C.carrier) => Prod.ext
        (show 𝟙 (c ⊗ m.1) ≫ c ◁ 𝟙 m.1 = 𝟙 (c ⊗ m.1) ≫ 𝟙 (c ⊗ m.1) by simp)
        (show 𝟙 (c ⊗ m.2) ≫ c ◁ (0 : m.2 ⟶ m.2) = 0 ≫ 𝟙 (c ⊗ m.2) by simp),
      fun (m : C.carrier × C.carrier) (c : C.carrier) => Prod.ext
        (show 𝟙 (c ⊗ m.1) ≫ c ◁ 𝟙 m.1 = 𝟙 (c ⊗ m.1) ≫ 𝟙 (c ⊗ m.1) by simp)
        (show 𝟙 (c ⊗ m.2) ≫ c ◁ (0 : m.2 ⟶ m.2) = 0 ≫ 𝟙 (c ⊗ m.2) by simp)⟩
  obtain ⟨a, ha⟩ := (h.toBimod hC).exists_eq_smul_id η
  have e := ha ((𝟙_ C.carrier, 𝟙_ C.carrier) : C.carrier × C.carrier)
  have e₁ : 𝟙 (𝟙_ C.carrier) = a • 𝟙 (𝟙_ C.carrier) := congrArg Prod.fst e
  have e₂ : (0 : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier) = a • 𝟙 (𝟙_ C.carrier) := congrArg Prod.snd e
  exact id_nonzero (𝟙_ C.carrier) (e₁.trans e₂.symm)

/-- Some non-zero module category is no object of the class. -/
theorem exists_module_not_obj :
    ∃ M : SemisimpleModuleCat k C, (∃ m : M.carrier, ¬ IsZero m) ∧
      ∀ X : (picardClass k C hC).Obj, X.1 ≠ M := by
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  refine ⟨(SemisimpleModuleCat.self C).square,
    ⟨((𝟙_ C.carrier, 𝟙_ C.carrier) : C.carrier × C.carrier), fun h => ?_⟩,
    fun X h => not_isInvertible_square_self hC (h ▸ X.2)⟩
  exact id_nonzero (𝟙_ C.carrier) (congrArg Prod.fst ((IsZero.iff_id_eq_zero _).1 h))

/-- The bimodule category of some non-zero module category is that of no object of the class. -/
theorem exists_bimod_not_obj :
    ∃ M : SemisimpleModuleCat k C, (∃ m : M.carrier, ¬ IsZero m) ∧
      ∀ X : (picardClass k C hC).Obj, (picardClass k C hC).toBimod X ≠ M.toBimod := by
  obtain ⟨M, hm, hM⟩ := exists_module_not_obj hC
  refine ⟨M, hm, fun X h => hM X ?_⟩
  obtain ⟨N, hN⟩ := X
  obtain ⟨_⟩ := N
  obtain ⟨_⟩ := M
  cases h
  rfl

end NonExamples

end TensorCat.PicardSanity

end
