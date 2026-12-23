import Canon.TensorCat.Centralizer
import Canon.TensorCat.Centralizer.Subcategory
import Canon.TensorCat.Functor
import Canon.TensorCat.Modular
import Canon.TensorCat.Nondegenerate
import Canon.Lemmas.Center.TrivialMugerCenter
import Canon.Lemmas.Checks.TensorCat.TrivialMugerCenter
import Canon.Lemmas.Pivotal.NormalizedLoop
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.CentralizerModular
import Canon.Lemmas.TensorCat.DrinfeldMorphism
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.PointedMonodromy
import Canon.Lemmas.TensorCat.RepTrivialOn
import Canon.Lemmas.TensorCat.RibbonDimSum
import Canon.Lemmas.TensorCat.STilde
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.ToricCenter
import Mathlib.Algebra.Group.Int.Units
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Data.ZMod.Basic

/-!
# Tests for centralizers and the Müger centre

The general properties are those of Müger, *On the structure of modular categories*,
Lemma 2.8 and Remark 2.10, and of Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*,
Section 8.20.  They include the behaviour under braided functors and the values that the
sources read off the S-matrices: simple objects that centralize each other have `s̃_{X,Y} = 1`
in a braided fusion category and `S(X, Y) = d(X) d(Y)` in a pre-modular category, and the
last equation for every `Y` characterizes the transparent `X`.  The examples are

* the pointed braided category of a bicharacter `b` on an abelian group, where two objects
  centralize each other exactly when `b x y * b y x = 1`;
* the toric code, the case `b ((a, a'), (c, c')) = (-1)^(a c')` on `ℤ/2 × ℤ/2`: the charges
  `e` and `m` do not centralize each other and the Müger centre is trivial;
* the same four simple objects inside the Drinfeld centre of the vector spaces graded by a
  group of order two, a braided fusion category with direct sums;
* the Drinfeld centre of the vector spaces graded by any finite group, with trivial Müger
  centre;
* the simple objects of super vector spaces, the case `b (a, c) = (-1)^(a c)` on `ℤ/2`: a
  symmetric category whose fermion is transparent and not a sum of copies of the unit;
* finite-dimensional vector spaces, with trivial Müger centre, and the representations of a
  group of order two, whose Müger centre contains the sign representation;
* three anyons with braiding `2^(a c)` in the integers modulo seven, where a generator does
  not centralize itself.
-/

namespace TensorCat

namespace CentralizerSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Witnesses

universe w v v₂ u u₂

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-! ### Objects that centralize each other -/

/-- `X` and `Y` centralize each other exactly when the braiding of `Y` with `X` is the
inverse of the braiding of `X` with `Y`. -/
theorem centralize_iff_braiding_eq_inv (X Y : C) :
    Centralize X Y ↔ (β_ Y X).hom = (β_ X Y).inv :=
  ⟨Centralize.braiding_hom_eq_inv, centralize_of_braiding_hom_eq_inv⟩

/-- The relation is symmetric. -/
theorem centralize_symm (X Y : C) : Centralize X Y ↔ Centralize Y X :=
  centralize_comm

/-- The unit object centralizes every object. -/
theorem centralize_unit (X : C) : Centralize (𝟙_ C) X ∧ Centralize X (𝟙_ C) :=
  ⟨centralize_unit_left X, centralize_unit_right X⟩

/-- If `X₁` and `X₂` centralize `Y`, so does `X₁ ⊗ X₂`. -/
theorem centralize_tensor (X₁ X₂ Y : C) (h₁ : Centralize X₁ Y) (h₂ : Centralize X₂ Y) :
    Centralize (X₁ ⊗ X₂) Y :=
  h₁.tensor_left h₂

/-- The relation is invariant under isomorphisms in both arguments. -/
theorem centralize_iso {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y') :
    Centralize X Y ↔ Centralize X' Y' :=
  centralize_congr e e'

/-- A retract of an object centralizing `Y` centralizes `Y`. -/
theorem centralize_retract {X X' : C} (r : Retract X' X) (Y : C) (h : Centralize X Y) :
    Centralize X' Y :=
  h.of_retract r

/-- An object centralizes `Y` exactly when a dual of it does. -/
theorem centralize_dual (X X' Y : C) [ExactPairing X X'] :
    Centralize X Y ↔ Centralize X' Y :=
  ⟨Centralize.of_exactPairing, Centralize.of_exactPairing_left⟩

/-- A direct sum centralizes `Y` exactly when every summand does. -/
theorem centralize_biproduct_iff [Preadditive C] [MonoidalPreadditive C] {J : Type} [Fintype J]
    {f : J → C} (b : Bicone f) (hb : b.IsBilimit) (Y : C) :
    Centralize b.pt Y ↔ ∀ j, Centralize (f j) Y :=
  ⟨fun h j => h.of_bicone_pt j, Centralize.of_isBilimit hb⟩

/-- In a symmetric monoidal category any two objects centralize each other. -/
theorem centralize_of_symmetric {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] (X Y : D) : Centralize X Y :=
  SymmetricCategory.symmetry X Y

/-- The tensor product `A ⊗ B` of two commutative algebras that centralize each other is a
commutative algebra, for the multiplication `(μ_A ⊗ μ_B) ∘ (A ⊗ c_{B,A} ⊗ B)` of the tensor
product of two algebras in a braided category (Etingof–Gelaki–Nikshych–Ostrik,
Exercise 8.20.2). -/
theorem isCommMonObj_tensor_of_centralize {A B : C} [MonObj A] [MonObj B] [IsCommMonObj A]
    [IsCommMonObj B] (h : Centralize A B) : IsCommMonObj (A ⊗ B) where
  mul_comm := by
    have h' : (β_ B A).hom = (β_ A B).inv := h.braiding_hom_eq_inv
    simp [← IsIso.inv_comp_eq, tensorμ, ← associator_inv_naturality_left_assoc,
      ← associator_naturality_right_assoc, h', ← tensorHom_def_assoc, -whiskerRight_tensor,
      -tensor_whiskerLeft, MonObj.tensorObj.mul_def, ← MonoidalCategory.whiskerLeft_comp_assoc,
      -MonoidalCategory.whiskerLeft_comp]

/-! ### Centralizers -/

/-- Taking centralizers reverses inclusions. -/
theorem centralizer_antitone {P Q : ObjectProperty C} (h : P ≤ Q) :
    centralizer Q ≤ centralizer P :=
  centralizer_anti h

/-- A class of objects is contained in its double centralizer. -/
theorem le_double_centralizer (P : ObjectProperty C) : P ≤ centralizer (centralizer P) :=
  le_centralizer_centralizer P

/-- The triple centralizer is the centralizer. -/
theorem triple_centralizer (P : ObjectProperty C) :
    centralizer (centralizer (centralizer P)) = centralizer P :=
  centralizer_centralizer_centralizer P

/-- The centralizer of a union is the intersection of the centralizers. -/
theorem centralizer_union (P Q : ObjectProperty C) :
    centralizer (P ⊔ Q) = centralizer P ⊓ centralizer Q :=
  centralizer_sup P Q

/-- Every object centralizes the empty class. -/
theorem centralizer_empty : centralizer (⊥ : ObjectProperty C) = ⊤ :=
  centralizer_bot

/-- Every object centralizes the unit object. -/
theorem centralizer_unit_class : centralizer (fun X : C => X = 𝟙_ C) = ⊤ := by
  ext X
  exact ⟨fun _ => trivial, fun _ Y hY => hY ▸ centralize_unit_right X⟩

/-- A centralizer is closed under isomorphisms. -/
theorem centralizer_replete (P : ObjectProperty C) {X X' : C} (e : X ≅ X')
    (h : centralizer P X) : centralizer P X' :=
  centralizer_of_iso e h

/-- A centralizer contains an object exactly when it contains a dual of it. -/
theorem centralizer_dual (P : ObjectProperty C) (X X' : C) [ExactPairing X X'] :
    centralizer P X ↔ centralizer P X' :=
  ⟨centralizer_of_exactPairing, centralizer_of_exactPairing_left⟩

/-- In a right rigid category, the right dual of an object of the full subcategory of a
centralizer is its right dual in the ambient category, with the same coevaluation and
evaluation. -/
theorem centralizer_rightDual [RightRigidCategory C] (P : ObjectProperty C)
    (X : (centralizer P).FullSubcategory) :
    (Xᘁ).obj = X.objᘁ ∧ (η_ X Xᘁ).hom = η_ X.obj X.objᘁ ∧ (ε_ X Xᘁ).hom = ε_ X.obj X.objᘁ :=
  ⟨rfl, rfl, rfl⟩

/-- A centralizer contains the unit object and is closed under tensor products, isomorphisms
and retracts. -/
theorem centralizer_isMonoidal_isStableUnderRetracts (P : ObjectProperty C) :
    (centralizer P).IsMonoidal ∧ (centralizer P).IsClosedUnderIsomorphisms ∧
      (centralizer P).IsStableUnderRetracts :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- A centralizer is closed under finite direct sums: the point of a biproduct lies in it
exactly when every summand does. -/
theorem centralizer_biproduct_iff [Preadditive C] [MonoidalPreadditive C] {J : Type} [Fintype J]
    (P : ObjectProperty C) {f : J → C} (b : Bicone f) (hb : b.IsBilimit) :
    centralizer P b.pt ↔ ∀ j, centralizer P (f j) :=
  ⟨fun h j Y hY => (h Y hY).of_bicone_pt j, centralizer_of_isBilimit hb⟩

/-- Every class of objects between the union of two classes and the double centralizer of
this union has for centralizer the intersection of the two centralizers. -/
theorem centralizer_generated_sup (K₁ K₂ Q : ObjectProperty C) (h₁ : K₁ ⊔ K₂ ≤ Q)
    (h₂ : Q ≤ centralizer (centralizer (K₁ ⊔ K₂))) :
    centralizer Q = centralizer K₁ ⊓ centralizer K₂ := by
  rw [← centralizer_sup]
  exact centralizer_eq_of_le_of_le h₁ h₂

/-- A monoidal class of objects is contained in its centralizer exactly when its full
subcategory, with the inherited braiding, is symmetric. -/
theorem le_centralizer_self_iff_symmetric (P : ObjectProperty C) [P.IsMonoidal] :
    P ≤ centralizer P ↔
      ∀ X Y : P.FullSubcategory, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  constructor
  · intro h X Y
    apply ObjectProperty.hom_ext
    exact h X.obj X.property Y.obj Y.property
  · intro h X hX Y hY
    exact congrArg (fun f => f.hom) (h ⟨X, hX⟩ ⟨Y, hY⟩)

/-! ### The Müger centre -/

/-- An object is transparent exactly when its double braiding with every object is an
identity. -/
theorem mugerCenter_iff_forall (X : C) :
    mugerCenter C X ↔ ∀ Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  mugerCenter_iff C

/-- A braided category coincides with its Müger centre exactly when its braiding is
symmetric. -/
theorem mugerCenter_eq_top_iff_symmetric :
    mugerCenter C = ⊤ ↔ ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  mugerCenter_eq_top_iff C

/-- Every object of a symmetric monoidal category is transparent. -/
theorem mugerCenter_of_symmetric {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] : mugerCenter D = ⊤ :=
  (mugerCenter_eq_top_iff D).2 SymmetricCategory.symmetry

/-- The Müger centre is contained in every centralizer. -/
theorem mugerCenter_le (P : ObjectProperty C) : mugerCenter C ≤ centralizer P :=
  mugerCenter_le_centralizer C P

/-- The Müger centre of a monoidal full subcategory consists of its objects that lie in its
centralizer. -/
theorem mugerCenter_fullSubcategory_iff (P : ObjectProperty C) [P.IsMonoidal]
    (X : P.FullSubcategory) : mugerCenter P.FullSubcategory X ↔ centralizer P X.obj := by
  constructor
  · intro h Y hY
    exact congrArg (fun f => f.hom) (h ⟨Y, hY⟩ trivial)
  · intro h Y _
    apply ObjectProperty.hom_ext
    exact h Y.obj Y.property

/-- The Müger centre, with the inherited braiding, is a symmetric category. -/
theorem mugerCenter_symmetric (X Y : (mugerCenter C).FullSubcategory) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  apply ObjectProperty.hom_ext
  exact X.property Y.obj trivial

/-! ### Trivial Müger centre -/

/-- In a semisimple locally finite category over a field with simple unit object the Müger
centre is trivial exactly when every transparent simple object is isomorphic to the unit
object. -/
theorem hasTrivialMugerCenter_iff_simple (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [IsLocallyFinite k C] [IsSemisimple C] [Simple (𝟙_ C)] :
    HasTrivialMugerCenter C ↔
      ∀ X : C, Simple X → mugerCenter C X → Nonempty (X ≅ 𝟙_ C) :=
  hasTrivialMugerCenter_iff_forall_simple k

/-- With chosen finite biproducts, the Müger centre is trivial exactly when every transparent
object is isomorphic to a biproduct of copies of the unit object. -/
theorem hasTrivialMugerCenter_iff_biproduct [Preadditive C] [HasFiniteBiproducts C] :
    HasTrivialMugerCenter C ↔
      ∀ X : C, mugerCenter C X → ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => 𝟙_ C) := by
  refine forall₂_congr fun X _ => ⟨?_, ?_⟩
  · rintro ⟨n, b, ⟨hb⟩, ⟨e⟩⟩
    exact ⟨n, ⟨e ≪≫ hb.isLimit.conePointUniqueUpToIso (biproduct.isLimit _)⟩⟩
  · rintro ⟨n, ⟨e⟩⟩
    exact ⟨n, biproduct.bicone _, ⟨biproduct.isBilimit _⟩, ⟨e⟩⟩

end General

/-! ### The pointed braided category of a bicharacter -/

section Pointed

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] (b : Bicharacter G R)

/-- Two objects of the pointed category centralize each other exactly when the symmetrized
bicharacter is trivial on their degrees. -/
theorem pointed_centralize_iff (X Y : Pointed b) :
    Centralize X Y ↔ b.toFun X.deg Y.deg * b.toFun Y.deg X.deg = 1 :=
  Pointed.doubleBraiding_eq_id_iff X Y

/-- The centralizer of a class of objects of the pointed category. -/
theorem pointed_centralizer_iff (P : ObjectProperty (Pointed b)) (X : Pointed b) :
    centralizer P X ↔
      ∀ Y : Pointed b, P Y → b.toFun X.deg Y.deg * b.toFun Y.deg X.deg = 1 :=
  forall₂_congr fun Y _ => pointed_centralize_iff b X Y

/-- The transparent objects of the pointed category are those whose degree lies in the
radical of the symmetrized bicharacter. -/
theorem pointed_mugerCenter_iff (X : Pointed b) :
    mugerCenter (Pointed b) X ↔ ∀ g : G, b.toFun X.deg g * b.toFun g X.deg = 1 :=
  (mugerCenter_iff _).trans
    ⟨fun h g => (pointed_centralize_iff b X ⟨g⟩).1 (h _),
      fun h Y => (pointed_centralize_iff b X Y).2 (h Y.deg)⟩

/-- The pointed category has trivial Müger centre exactly when the symmetrized bicharacter is
non-degenerate. -/
theorem pointed_hasTrivialMugerCenter_iff [Nontrivial R] :
    HasTrivialMugerCenter (Pointed b) ↔
      ∀ g : G, (∀ h : G, b.toFun g h * b.toFun h g = 1) → g = 0 := by
  constructor
  · intro h g hg
    exact (Pointed.exists_bicone_unit_iff (⟨g⟩ : Pointed b)).1
      (h _ ((pointed_mugerCenter_iff b _).2 hg))
  · intro h X hX
    exact (Pointed.exists_bicone_unit_iff X).2
      (h X.deg ((pointed_mugerCenter_iff b X).1 hX))

end Pointed

/-! ### The toric code -/

section Toric

/-- The bicharacter `((a, a'), (c, c')) ↦ (-1)^(a c')` on pairs of integers modulo two, with
values in the units of `ℤ`. -/
def toricBicharacter : Bicharacter (ZMod 2 × ZMod 2) ℤ where
  toFun x y := (-1) ^ (x.1.val * y.2.val)
  map_add_left := by decide
  map_add_right := by decide

/-- The toric code on its simple objects: the pointed braided category of the bicharacter
`((a, a'), (c, c')) ↦ (-1)^(a c')`. -/
abbrev Toric : Type :=
  Pointed toricBicharacter

/-- The electric charge. -/
def e : Toric :=
  ⟨(1, 0)⟩

/-- The magnetic charge. -/
def m : Toric :=
  ⟨(0, 1)⟩

/-- The fermion, the product of the electric and the magnetic charge. -/
def em : Toric :=
  ⟨(1, 1)⟩

/-- The electric and the magnetic charge do not centralize each other. -/
theorem toric_not_centralize_e_m : ¬ Centralize e m := by
  rw [pointed_centralize_iff]
  decide

/-- Each of the three charges centralizes itself. -/
theorem toric_centralize_self : Centralize e e ∧ Centralize m m ∧ Centralize em em := by
  simp only [pointed_centralize_iff]
  decide

/-- The fermion centralizes neither the electric nor the magnetic charge. -/
theorem toric_not_centralize_em : ¬ Centralize em e ∧ ¬ Centralize em m := by
  simp only [pointed_centralize_iff]
  decide

/-- The centralizer of the electric charge consists of the unit object and the electric
charge. -/
theorem toric_centralizer_e (X : Toric) :
    centralizer (fun Y => Y = e) X ↔ X = 𝟙_ Toric ∨ X = e := by
  rw [pointed_centralizer_iff]
  simp only [forall_eq]
  obtain ⟨g⟩ := X
  change toricBicharacter.toFun g (1, 0) * toricBicharacter.toFun (1, 0) g = 1 ↔
    (⟨g⟩ : Toric) = ⟨0⟩ ∨ (⟨g⟩ : Toric) = ⟨(1, 0)⟩
  simp only [Pointed.mk.injEq]
  revert g
  decide

/-- The double centralizer of the electric charge is again the unit object and the electric
charge. -/
theorem toric_double_centralizer_e (X : Toric) :
    centralizer (centralizer (fun Y => Y = e)) X ↔ X = 𝟙_ Toric ∨ X = e := by
  rw [pointed_centralizer_iff]
  simp only [toric_centralizer_e]
  obtain ⟨g⟩ := X
  change (∀ Y : Toric, Y = ⟨0⟩ ∨ Y = ⟨(1, 0)⟩ →
    toricBicharacter.toFun g Y.deg * toricBicharacter.toFun Y.deg g = 1) ↔
    (⟨g⟩ : Toric) = ⟨0⟩ ∨ (⟨g⟩ : Toric) = ⟨(1, 0)⟩
  simp only [forall_eq_or_imp, forall_eq, Pointed.mk.injEq]
  revert g
  decide

/-- Only the unit object centralizes both the electric and the magnetic charge. -/
theorem toric_centralizer_e_m (X : Toric) :
    centralizer (fun Y => Y = e ∨ Y = m) X ↔ X = 𝟙_ Toric := by
  rw [pointed_centralizer_iff]
  obtain ⟨g⟩ := X
  change (∀ Y : Toric, Y = ⟨(1, 0)⟩ ∨ Y = ⟨(0, 1)⟩ →
    toricBicharacter.toFun g Y.deg * toricBicharacter.toFun Y.deg g = 1) ↔
    (⟨g⟩ : Toric) = ⟨0⟩
  simp only [forall_eq_or_imp, forall_eq, Pointed.mk.injEq]
  revert g
  decide

/-- The only transparent object of the toric code is the unit object. -/
theorem toric_mugerCenter_iff (X : Toric) : mugerCenter Toric X ↔ X = 𝟙_ Toric := by
  rw [pointed_mugerCenter_iff]
  obtain ⟨g⟩ := X
  change (∀ h : ZMod 2 × ZMod 2, toricBicharacter.toFun g h * toricBicharacter.toFun h g = 1) ↔
    (⟨g⟩ : Toric) = ⟨0⟩
  simp only [Pointed.mk.injEq]
  revert g
  decide

/-- The toric code has trivial Müger centre. -/
theorem toric_hasTrivialMugerCenter : HasTrivialMugerCenter Toric := by
  rw [pointed_hasTrivialMugerCenter_iff]
  decide

end Toric

/-! ### The toric code as a Drinfeld centre -/

section ToricCenter

/-- The Drinfeld centre of the category of vector spaces over `k` graded by the group with
two elements, with trivial associativity constraint. -/
abbrev ToricCenter (k : Type u) [Field k] : Type (max 1 u) :=
  DrinfeldCenter (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))

/-- Over a field in which `2 ≠ 0`, the Drinfeld centre of the vector spaces graded by the
group with two elements has four simple objects `X t`, indexed by `t` in `ℤ/2 × ℤ/2`, to one
of which every simple object is isomorphic, and `X 0` is isomorphic to the unit object.  The
objects `X s` and `X t` centralize each other exactly when `s₁ t₂ + s₂ t₁ = 0`; the object
`X t` is transparent exactly when `t = 0`; and every transparent simple object is isomorphic
to the unit object. -/
theorem toricCenter_centralize_iff (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ X : ZMod 2 × ZMod 2 → ToricCenter k,
      (∀ t, Simple (X t)) ∧ (∀ Y : ToricCenter k, Simple Y → ∃ t, Nonempty (Y ≅ X t)) ∧
      Nonempty (X 0 ≅ 𝟙_ (ToricCenter k)) ∧
      (∀ s t, Centralize (X s) (X t) ↔ s.1 * t.2 + s.2 * t.1 = 0) ∧
      (∀ t, mugerCenter (ToricCenter k) (X t) ↔ t = 0) ∧
      ∀ Y : ToricCenter k, Simple Y → mugerCenter (ToricCenter k) Y →
        Nonempty (Y ≅ 𝟙_ (ToricCenter k)) := by
  obtain ⟨X, hsimple, hclass, htensor, -, hself, hem, ⟨e0⟩⟩ :=
    VecG.exists_toric_simples_drinfeldCenter_unit k h2
  have hP_self : ∀ t, Centralize (X t) (X t) := by
    intro t
    unfold Centralize
    rw [hself t, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, ← mul_pow]
    simp
  have hP_add : ∀ s s' t, Centralize (X s) (X t) → Centralize (X s') (X t) →
      Centralize (X (s + s')) (X t) := fun s s' t h h' =>
    (h.tensor_left h').of_iso_left (htensor s s').some.symm
  have hP_symm : ∀ s t, Centralize (X s) (X t) → Centralize (X t) (X s) := fun s t h => h.symm
  have hP_zero : ∀ t, Centralize (X 0) (X t) := fun t =>
    (centralize_unit_left (X t)).of_iso_left e0.symm
  have hem' : ¬ Centralize (X (1, 0)) (X (0, 1)) := by
    intro h
    unfold Centralize at h
    rw [hem] at h
    have hid : 𝟙 (X (1, 0) ⊗ X (0, 1)) ≠ 0 := by
      intro h0
      have hs := hsimple ((1, 0) + (0, 1))
      apply id_nonzero (X ((1, 0) + (0, 1)))
      obtain ⟨e⟩ := htensor (1, 0) (0, 1)
      rw [← e.hom_inv_id, ← Category.comp_id e.hom, h0]
      simp
    have h3 : (2 : k) • 𝟙 (X (1, 0) ⊗ X (0, 1)) = 0 := by
      have h4 : (2 : k) = 1 - (-1) := by norm_num
      rw [h4, sub_smul, one_smul, h, sub_self]
    rcases smul_eq_zero.mp h3 with h5 | h5
    · exact h2 h5
    · exact hid h5
  have hfe : ¬ Centralize (X (1, 1)) (X (1, 0)) := fun h =>
    hem' (hP_symm _ _ (hP_add (1, 1) (1, 0) (1, 0) h (hP_self _)))
  have hfm : ¬ Centralize (X (1, 1)) (X (0, 1)) := fun h =>
    hem' (hP_add (1, 1) (0, 1) (0, 1) h (hP_self _))
  have hcases : ∀ s t : ZMod 2 × ZMod 2, (s = 0 ∨ t = 0 ∨ s = t) ∨
      ((s = (1, 0) ∧ t = (0, 1)) ∨ (s = (0, 1) ∧ t = (1, 0)) ∨ (s = (1, 1) ∧ t = (1, 0)) ∨
        (s = (1, 0) ∧ t = (1, 1)) ∨ (s = (1, 1) ∧ t = (0, 1)) ∨ (s = (0, 1) ∧ t = (1, 1))) := by
    decide
  have hsq : ∀ t : ZMod 2 × ZMod 2, t.1 * t.2 + t.2 * t.1 = 0 := by decide
  have hP : ∀ s t, Centralize (X s) (X t) ↔ s.1 * t.2 + s.2 * t.1 = 0 := by
    intro s t
    rcases hcases s t with (rfl | rfl | rfl) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact iff_of_true (hP_zero t) (by simp)
    · exact iff_of_true (hP_symm _ _ (hP_zero s)) (by simp)
    · exact iff_of_true (hP_self s) (hsq s)
    · exact iff_of_false hem' (by decide)
    · exact iff_of_false (fun h => hem' (hP_symm _ _ h)) (by decide)
    · exact iff_of_false hfe (by decide)
    · exact iff_of_false (fun h => hfe (hP_symm _ _ h)) (by decide)
    · exact iff_of_false hfm (by decide)
    · exact iff_of_false (fun h => hfm (hP_symm _ _ h)) (by decide)
  have hnd : ∀ t : ZMod 2 × ZMod 2, t ≠ 0 →
      ∃ s : ZMod 2 × ZMod 2, t.1 * s.2 + t.2 * s.1 ≠ 0 := by
    decide
  have hcentre : ∀ t, mugerCenter (ToricCenter k) (X t) ↔ t = 0 := by
    intro t
    constructor
    · intro ht
      by_contra hne
      obtain ⟨s, hs⟩ := hnd t hne
      exact hs ((hP t s).mp (ht (X s) trivial))
    · rintro rfl
      exact centralizer_of_iso e0.symm (mugerCenter_unit (ToricCenter k))
  refine ⟨X, hsimple, fun Y hY => ?_, ⟨e0⟩, hP, hcentre, fun Y hY hZ => ?_⟩
  · obtain ⟨t, ht, -⟩ := hclass Y hY
    exact ⟨t, ht⟩
  · obtain ⟨t, ⟨e⟩, -⟩ := hclass Y hY
    have ht : t = 0 := (hcentre t).mp (centralizer_of_iso e hZ)
    rw [ht] at e
    exact ⟨e ≪≫ e0⟩

/-- The Drinfeld centre of the vector spaces graded by a finite group, with any associativity
constraint, has trivial Müger centre. -/
theorem drinfeldCenter_hasTrivialMugerCenter (k : Type u) [Field k] {G : Type v} [Group G]
    [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ) :
    HasTrivialMugerCenter (DrinfeldCenter (VecG k ω)) := by
  have := Fintype.ofFinite G
  let _ : RigidCategory (VecG k ω) := IsMultitensor.rigidCategory k _
  have := IsLocallyFinite.hasFiniteBiproducts k (VecG k ω)
  exact DrinfeldCenter.hasTrivialMugerCenter_of_isSplitSemisimple
    (VecG.isSplitSemisimple_single (k := k)) 1 (Iso.refl _)

end ToricCenter

/-! ### The simple objects of super vector spaces -/

section SuperVec

/-- The bicharacter `(a, c) ↦ (-1)^(a c)` on the integers modulo two, with values in the units
of `ℤ`. -/
def signBicharacter : Bicharacter (ZMod 2) ℤ where
  toFun a c := (-1) ^ (a.val * c.val)
  map_add_left := by decide
  map_add_right := by decide

/-- Super vector spaces on their simple objects: the pointed braided category of the
bicharacter `(a, c) ↦ (-1)^(a c)`. -/
abbrev SVec : Type :=
  Pointed signBicharacter

/-- The odd line, the fermion. -/
def fermion : SVec :=
  ⟨1⟩

/-- Any two objects centralize each other: the category is symmetric. -/
theorem sVec_centralize (X Y : SVec) : Centralize X Y := by
  rw [pointed_centralize_iff]
  obtain ⟨g⟩ := X
  obtain ⟨h⟩ := Y
  change signBicharacter.toFun g h * signBicharacter.toFun h g = 1
  revert g h
  decide

/-- Every object is transparent, the fermion included. -/
theorem sVec_mugerCenter_fermion : mugerCenter SVec = ⊤ ∧ mugerCenter SVec fermion :=
  have h : mugerCenter SVec = ⊤ := (mugerCenter_eq_top_iff SVec).2 sVec_centralize
  ⟨h, h ▸ trivial⟩

/-- The Müger centre is not trivial: the fermion is transparent and is not a direct sum of
copies of the unit object. -/
theorem sVec_not_hasTrivialMugerCenter : ¬ HasTrivialMugerCenter SVec := by
  rw [pointed_hasTrivialMugerCenter_iff]
  decide

end SuperVec

/-! ### Vector spaces and representations -/

section Vec

/-- Every finite-dimensional vector space is transparent. -/
theorem vec_mugerCenter (k : Type u) [Field k] : mugerCenter (FGModuleCat.{u} k) = ⊤ :=
  mugerCenter_of_symmetric

/-- Finite-dimensional vector spaces have trivial Müger centre: a basis exhibits a space as a
direct sum of copies of the ground field. -/
theorem vec_hasTrivialMugerCenter (k : Type u) [Field k] :
    HasTrivialMugerCenter (FGModuleCat.{u} k) :=
  fun V _ => ⟨_, fgModuleCatBasisBicone V, ⟨fgModuleCatBasisBiconeIsBilimit V⟩, ⟨Iso.refl _⟩⟩

/-- The sign representation of a group of order two is transparent. -/
theorem rep_mugerCenter_sign :
    mugerCenter (Action (FGModuleCat ℚ) ℤˣ) (signAction (FGModuleCat.of ℚ ℚ)) :=
  mugerCenter_of_symmetric (D := Action (FGModuleCat ℚ) ℤˣ) ▸ trivial

/-- The rational representations of a group of order two do not have trivial Müger centre:
the sign representation is transparent and is not a direct sum of trivial representations. -/
theorem rep_not_hasTrivialMugerCenter : ¬ HasTrivialMugerCenter (Action (FGModuleCat ℚ) ℤˣ) := by
  intro h
  obtain ⟨n, b, ⟨hb⟩, ⟨i⟩⟩ := h _ rep_mugerCenter_sign
  exact not_trivialOn_signAction_rat
    (trivialOn_of_iso _ i.symm (trivialOn_bicone _ b hb fun _ => trivialOn_unit _))

end Vec

/-! ### Braided functors -/

section Functor

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M] [BraidedCategory M]

/-- A braided monoidal functor carries objects that centralize each other to objects that
centralize each other. -/
theorem centralize_map (F : B ⥤ M) [F.Braided] {X Y : B} (h : Centralize X Y) :
    Centralize (F.obj X) (F.obj Y) :=
  h.map F

/-- For a faithful braided monoidal functor, two objects centralize each other exactly when
their images do. -/
theorem centralize_map_iff_of_faithful (F : B ⥤ M) [F.Braided] [F.Faithful] (X Y : B) :
    Centralize (F.obj X) (F.obj Y) ↔ Centralize X Y :=
  TensorCat.centralize_map_iff F

/-- An essentially surjective braided monoidal functor carries transparent objects to
transparent objects. -/
theorem mugerCenter_map (F : B ⥤ M) [F.Braided] [F.EssSurj] {X : B} (hX : mugerCenter B X) :
    mugerCenter M (F.obj X) :=
  mugerCenter_map_of_essSurj F hX

/-- Braided equivalent linear categories have trivial Müger centre together. -/
theorem hasTrivialMugerCenter_iff_of_isBraidedEquivalent {k : Type w} [Field k]
    [Preadditive B] [Linear k B] [Preadditive M] [Linear k M] (h : IsBraidedEquivalent k B M) :
    HasTrivialMugerCenter B ↔ HasTrivialMugerCenter M :=
  h.hasTrivialMugerCenter_iff

end Functor

/-! ### The S-matrices -/

section SMatrix

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The remark after Definition 8.20.1 of Etingof–Gelaki–Nikshych–Ostrik: in a braided fusion
category over an algebraically closed field, if the representatives of two classes of simple
objects centralize each other, the entry `s̃_{X,Y}` of the matrix `S̃` at these classes is `1`:
the loop coloured `Y` is unlinked from the strand `X`, so the numerator of `s̃_{X,Y}` equals its
denominator. -/
theorem sTildeMatrix_eq_one_of_centralize [IsAlgClosed k] [IsFusion k C] (a b : SimpleClass C)
    (h : Centralize a.out b.out) : sTildeMatrix k C a b = 1 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  let Y : C := b.out
  let _ : ExactPairing (Yᘁ : C) Y := exactPairingCongrRight (asIso (drinfeldMorphism Y))
  obtain ⟨d, hd⟩ := exists_eq_smul_id_of_surjective_algebraMap
    (IsTensor.unit_end (k := k) (C := C)).2 (Pivotal.rightTrace Y (Yᘁ : C) (𝟙 Y))
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hd
    exact rightTrace_id_ne_zero_of_simple k
      (IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)) Y (Yᘁ : C) hd
  rw [sTildeMatrix_eq_div k a b (Iso.refl _)
    (Pivotal.encircle_eq_smul_of_monodromy_eq_id_of_rightTrace Y (Yᘁ : C) h hd) hd, div_self hd0]

/-- In a braided fusion category over an algebraically closed field, the row of the matrix
`S̃` at the class of a transparent simple object consists of ones. -/
theorem sTildeMatrix_eq_one_of_mugerCenter [IsAlgClosed k] [IsFusion k C] (a : SimpleClass C)
    (h : mugerCenter C a.out) (b : SimpleClass C) : sTildeMatrix k C a b = 1 :=
  sTildeMatrix_eq_one_of_centralize k a b (h _ trivial)

/-- Half of Müger's Remark 2.10.3: in a pre-modular category, if the representatives `X`, `Y`
of two classes of simple objects centralize each other, the entry of the S-matrix at these
classes is the product of the dimensions, `S(X, Y) = d(X) d(Y)`: the trace of the identity of
`X ⊗ Y`. -/
theorem sMatrix_eq_dim_mul_dim_of_centralize {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ)
    (a b : SimpleClass C) (h : Centralize a.out b.out) :
    sMatrix k θ a b = ribbonScalarDim k θ a.out * ribbonScalarDim k θ b.out := by
  have := hθ.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hU : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  rw [← hθ.2.1.ribbonScalarDim_tensor k hU]
  change endScalar k (ribbonTrace θ ((β_ a.out b.out).hom ≫ (β_ b.out a.out).hom)) = _
  rw [h]
  rfl

/-- Half of Müger's Remark 2.10.3: in a pre-modular category, a transparent simple object `X`
has `S(X, Y) = d(X) d(Y)` for every simple object `Y`. -/
theorem sMatrix_eq_dim_mul_dim_of_mugerCenter {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ)
    (a : SimpleClass C) (h : mugerCenter C a.out) (b : SimpleClass C) :
    sMatrix k θ a b = ribbonScalarDim k θ a.out * ribbonScalarDim k θ b.out :=
  sMatrix_eq_dim_mul_dim_of_centralize k hθ a b (h _ trivial)

/-- Müger's Remark 2.10.3: in a pre-modular category over an algebraically closed field of
characteristic zero, a simple object `X` is transparent exactly when `S(X, Y) = d(X) d(Y)` for
every simple object `Y`. -/
theorem mugerCenter_iff_sMatrix_eq_dim_mul_dim [IsAlgClosed k] [CharZero k] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsPremodular k θ) (a : SimpleClass C) :
    mugerCenter C a.out ↔ ∀ b : SimpleClass C,
      sMatrix k θ a b = ribbonScalarDim k θ a.out * ribbonScalarDim k θ b.out :=
  Checks.mugerCenter_iff_sMatrix_eq k hθ (Checks.premodularDim_ne_zero k hθ) a

/-- Müger's double centralizer theorem, Theorem 3.2: in a modular category over an algebraically
closed field, a fusion subcategory that contains the duals of its objects is the centralizer of
its centralizer. -/
theorem double_centralizer_eq_of_isModular [IsAlgClosed k] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModular k θ)
    (D : ObjectProperty C) [IsThickMonoidal D] (hD : ∀ X : C, D X → D Xᘁ) :
    centralizer (centralizer D) = D :=
  have := hθ.1.1
  centralizer_centralizer_eq_of_isModular k θ hθ
    (fun X _ => IsLocallyFinite.bijective_algebraMap_end k X) D hD

end SMatrix

/-! ### An anyon that does not centralize itself -/

section Anyon

/-- The bicharacter `(a, c) ↦ 2^(a c)` on the integers modulo three, with values in the units of
the integers modulo seven, in which `2` is a primitive cube root of unity. -/
def cubicBicharacter : Bicharacter (ZMod 3) (ZMod 7) where
  toFun a c := (⟨2, 4, by decide, by decide⟩ : (ZMod 7)ˣ) ^ (a.val * c.val)
  map_add_left := by decide
  map_add_right := by decide

instance : Nontrivial (ZMod 7) :=
  ⟨⟨0, 1, by decide⟩⟩

/-- The pointed category of three invertible objects with braiding `2^(a c)`. -/
abbrev Cubic : Type :=
  Pointed cubicBicharacter

/-- A generating anyon. -/
def anyon : Cubic :=
  ⟨1⟩

/-- An object need not centralize itself, nor an object isomorphic to it. -/
theorem cubic_not_centralize_self : ¬ Centralize anyon anyon := by
  rw [pointed_centralize_iff]
  decide

/-- A class need not meet its centralizer: the anyon is not in the centralizer of itself, which
consists of the unit object alone. -/
theorem cubic_centralizer_anyon (X : Cubic) :
    centralizer (fun Y => Y = anyon) X ↔ X = 𝟙_ Cubic := by
  rw [pointed_centralizer_iff]
  simp only [forall_eq]
  obtain ⟨g⟩ := X
  change cubicBicharacter.toFun g 1 * cubicBicharacter.toFun 1 g = 1 ↔ (⟨g⟩ : Cubic) = ⟨0⟩
  simp only [Pointed.mk.injEq]
  revert g
  decide

/-- This category has trivial Müger centre. -/
theorem cubic_hasTrivialMugerCenter : HasTrivialMugerCenter Cubic := by
  rw [pointed_hasTrivialMugerCenter_iff]
  decide

end Anyon

end CentralizerSanity

end TensorCat
