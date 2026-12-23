/-
Tests for isomorphism classes of simple objects, rank and fusion multiplicities.
-/
import Canon.TensorCat.Simples
import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Canon.CategoryTheory.Monoidal.Fusion.SixJSymbol
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.TensorCat.Equivalence.Basic
import Canon.Lemmas.TensorCat.FPdimComparison
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.PointedSkelHom
import Canon.Lemmas.TensorCat.SemisimpleHom
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.TensorCat.SimpleClassSum
import Canon.Lemmas.TensorCat.SimplesModels
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecFinrank
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecTensor
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for classes of simple objects

The notions of `Canon.TensorCat.Simples` are tested on

* finite-dimensional vector spaces over a field, a fusion category with one class of simple
  objects and many simple objects, in which the multiplicity of `U` in `V ⊗ W` is the product
  of the three dimensions;
* the finite-dimensional representations of the group of units of a finite field, a fusion
  category in which the line on which a unit `u` acts by `u` has for dual the line on which
  it acts by `u⁻¹`, another class as soon as some unit is not its own inverse;
* the representations of the group of order two, with exactly two classes, and those of the
  group of sequences of signs, with infinitely many;
* the modules over a polynomial ring, where a simple quotient of the unit object is no
  subobject of it, so that the direction of the morphisms matters;
* the second description of the classes, as classes of objects with simple representative,
  which is in bijection with the first;
* the skeletal pointed category of a monoid, where the multiplicity of `c` in `a ⊗ b` is one
  if `c = a * b` and zero otherwise, so that for a non-commutative monoid the order of the
  factors matters.
-/

namespace TensorCat.SimplesSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v v' u u'

/-! ### Classes of simple objects and their chosen representatives -/

section Classes

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- Property. Two simple objects have the same class exactly when they are isomorphic. -/
theorem mk_eq_mk_iff (X Y : C) [Simple X] [Simple Y] :
    SimpleClass.mk X = SimpleClass.mk Y ↔ Nonempty (X ≅ Y) :=
  SimpleClass.mk_eq_mk_iff X Y

/-- Property. Every class is the class of a simple object. -/
theorem exists_mk_eq (a : SimpleClass C) :
    ∃ (X : C) (h : Simple X), a = @SimpleClass.mk C _ _ X h :=
  SimpleClass.exists_rep a

/-- Property. The chosen representative of a class lies in that class. -/
theorem mk_out (a : SimpleClass C) : SimpleClass.mk a.out = a :=
  SimpleClass.mk_out a

/-- Property. The chosen representative of a class is a simple object. -/
theorem simple_out (a : SimpleClass C) : Simple a.out :=
  inferInstance

/-- Property. The chosen representative of the class of a simple object `X` is isomorphic
to `X`, so any two choices of representatives are isomorphic. -/
theorem nonempty_out_mk_iso (X : C) [Simple X] : Nonempty ((SimpleClass.mk X).out ≅ X) :=
  SimpleClass.nonempty_out_mk_iso X

/-- Property. One representative is chosen in each class: isomorphic simple objects have the
same chosen representative. -/
theorem out_mk_eq_of_iso (X Y : C) [Simple X] [Simple Y] (h : Nonempty (X ≅ Y)) :
    (SimpleClass.mk X).out = (SimpleClass.mk Y).out :=
  congrArg SimpleClass.out ((SimpleClass.mk_eq_mk_iff X Y).mpr h)

/-- Property. Classes whose chosen representatives are isomorphic are equal. -/
theorem eq_of_nonempty_out_iso (a b : SimpleClass C) (h : Nonempty (a.out ≅ b.out)) : a = b :=
  SimpleClass.eq_of_nonempty_out_iso h

/-- Property. The chosen representatives are a complete set of representatives of the simple
objects: every simple object is isomorphic to the representative of exactly one class. -/
theorem existsUnique_nonempty_iso_out (X : C) [Simple X] :
    ∃! a : SimpleClass C, Nonempty (X ≅ a.out) := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  refine ⟨SimpleClass.mk X, ⟨e.symm⟩, fun b ⟨f⟩ => ?_⟩
  exact SimpleClass.eq_of_nonempty_out_iso ⟨f.symm ≪≫ e.symm⟩

/-- Link. The classes of objects whose representative is simple, the type
`CategoryTheory.SimpleClass C`, correspond one to one to the classes of simple objects, with
isomorphic representatives, so the rank counts those classes as well. -/
theorem exists_equiv_categoryTheory_simpleClass :
    (∃ e : CategoryTheory.SimpleClass C ≃ SimpleClass C,
      ∀ i : CategoryTheory.SimpleClass C, Nonempty ((e i).out ≅ i.1.out)) ∧
      rank C = Nat.card (CategoryTheory.SimpleClass C) := by
  obtain ⟨e, he⟩ := SimpleClass.exists_equiv_simpleClass (C := C)
  exact ⟨⟨e, he⟩, (Nat.card_congr e).symm⟩

end Classes

section Schur

/-- Property. There is no non-zero morphism between the chosen representatives of two
distinct classes of simple objects. -/
theorem hom_out_eq_zero_of_ne {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C]
    (a b : SimpleClass C) (h : a ≠ b) (f : a.out ⟶ b.out) : f = 0 :=
  (SimpleClass.homOrthogonal_out h).elim f 0

/-- Property. In a locally finite category over an algebraically closed field the
endomorphisms of the chosen representative of a class are the scalars. -/
theorem finrank_end_out (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [IsLocallyFinite k C] (a : SimpleClass C) :
    finrank k (a.out ⟶ a.out) = 1 := by
  have := IsLocallyFinite.toAbelian k C
  have := IsLocallyFinite.finite_hom (k := k) a.out a.out
  exact finrank_endomorphism_simple_eq_one k a.out

end Schur

/-! ### The rank -/

section Rank

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- Property. The rank is the number of members of any family of pairwise non-isomorphic
simple objects that contains every simple object up to isomorphism. -/
theorem rank_eq_card_of_complete {ι : Type*} (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) : rank C = Nat.card ι :=
  SimpleClass.card_eq_of_complete S hinj hsurj

/-- Convention. The rank of a category with infinitely many classes of simple objects is
zero. -/
theorem rank_eq_zero_of_infinite [Infinite (SimpleClass C)] : rank C = 0 :=
  Nat.card_eq_zero_of_infinite

/-- Property. A fusion category has finitely many classes of simple objects and at least
one, so its rank is positive. -/
theorem rank_pos (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsFusion k C] : 0 < rank C := by
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit k C⟩
  exact Nat.card_pos

/-- Property. Equivalent categories have the same rank. -/
theorem rank_eq_of_equivalence {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
    (e : C ≌ D) : rank C = rank D := by
  have hS : ∀ a : SimpleClass C, Simple (e.functor.obj a.out) := fun a =>
    simple_obj e.functor a.out
  rw [rank_eq_card_of_complete (C := D) (fun a : SimpleClass C => e.functor.obj a.out)
    (fun a b ⟨f⟩ => eq_of_nonempty_out_iso a b ⟨e.functor.preimageIso f⟩)
    (fun X hX => by
      have := simple_obj e.inverse X
      obtain ⟨g⟩ := nonempty_out_mk_iso (e.inverse.obj X)
      exact ⟨SimpleClass.mk (e.inverse.obj X),
        ⟨(e.counitIso.app X).symm ≪≫ e.functor.mapIso g.symm⟩⟩)]
  rfl

/-- Property. A multifusion category has finitely many classes of simple objects. -/
theorem finite_simpleClass (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsMultifusion k C] : Finite (SimpleClass C) :=
  SimpleClass.finite_of_isFiniteAbelian k C

/-- Value. The representations of the group of sequences of signs have infinitely many
classes of simple objects, one for each place of the sequence at least, so the rank is
zero by convention. -/
theorem rank_fdRep_signs : rank (FDRep ℚ (ℕ → ℤˣ)) = 0 := by
  have : Infinite (SimpleClass (FDRep ℚ (ℕ → ℤˣ))) :=
    Infinite.of_injective
      (fun n : ℕ => @SimpleClass.mk _ _ _ (signLine ℚ n) (signLine_simple ℚ n))
      (fun n m h => by
        obtain ⟨e⟩ := (@SimpleClass.mk_eq_mk_iff _ _ _ (signLine ℚ n) (signLine ℚ m)
          (signLine_simple ℚ n) (signLine_simple ℚ m)).1 h
        exact eq_of_signLine_iso ℚ two_ne_zero e)
  exact Nat.card_eq_zero_of_infinite

/-- Value. The representations of the group of order two, over a field in which `2 ≠ 0`,
have rank two: the classes are those of the trivial line and of the sign line. -/
theorem rank_fdRep_intUnits (K : Type u) [Field K] (h2 : (2 : K) ≠ 0) :
    rank (FDRep K ℤˣ) = 2 := by
  have hS : ∀ i : Fin 2, Simple
      (![characterLine (1 : ℤˣ →* K), characterLine (intUnitsSign K)] i) := by
    intro i
    fin_cases i
    · exact characterLine_simple _
    · exact characterLine_simple _
  have h := @SimpleClass.card_eq_of_complete (FDRep K ℤˣ) _ _ (Fin 2)
    ![characterLine (1 : ℤˣ →* K), characterLine (intUnitsSign K)] hS
    (by
      intro i j ⟨e⟩
      fin_cases i <;> fin_cases j
      · rfl
      · exact ((characterLine_intUnitsSign_not_iso K h2).false e.symm).elim
      · exact ((characterLine_intUnitsSign_not_iso K h2).false e).elim
      · rfl)
    (by
      intro X hX
      rcases fdRep_intUnits_simple_iso K X with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩)
  rw [rank, h, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Value. The skeletal pointed category of a monoid `A` over a field has one class of
simple objects for each element of `A`. -/
theorem rank_pointedSkel (k : Type w) [Field k] (A : Type u) :
    rank (PointedSkel k A) = Nat.card A :=
  SimpleClass.card_eq_of_complete (fun a : A => (⟨a⟩ : PointedSkel k A))
    (fun _ _ h => PointedSkel.nonempty_iso_iff.1 h)
    (fun X _ => ⟨X.as, ⟨Iso.refl _⟩⟩)

end Rank

/-! ### Vector spaces -/

section Vec

variable (k : Type u) [Field k]

attribute [local instance] fgModuleCat_isFusion

/-- Example. All simple finite-dimensional vector spaces lie in one class. -/
theorem mk_fgModuleCat_eq (V W : FGModuleCat.{u} k) [Simple V] [Simple W] :
    SimpleClass.mk V = SimpleClass.mk W := by
  obtain ⟨e⟩ := fgModuleCat_simple_iso V
  obtain ⟨f⟩ := fgModuleCat_simple_iso W
  exact (SimpleClass.mk_eq_mk_iff V W).mpr ⟨e ≪≫ f.symm⟩

/-- Value. The category of finite-dimensional vector spaces has rank one. -/
theorem rank_fgModuleCat : rank (FGModuleCat.{u} k) = 1 := by
  have := fgModuleCat_simple_field (k := k)
  rw [rank_eq_card_of_complete (fun _ : Unit => FGModuleCat.of k k) (fun _ _ _ => rfl)
    (fun X _ => ⟨(), fgModuleCat_simple_iso X⟩)]
  exact Nat.card_unique

/-- Example. All simple finite-dimensional vector spaces have the same chosen
representative. -/
theorem out_mk_fgModuleCat_eq (V W : FGModuleCat.{u} k) [Simple V] [Simple W] :
    (SimpleClass.mk V).out = (SimpleClass.mk W).out :=
  congrArg SimpleClass.out (mk_fgModuleCat_eq k V W)

/-- Example. Every simple finite-dimensional vector space has the class of the unit
object. -/
theorem mk_fgModuleCat_eq_unit (V : FGModuleCat.{u} k) [Simple V] :
    SimpleClass.mk V = SimpleClass.unit k (FGModuleCat.{u} k) :=
  have : Simple (𝟙_ (FGModuleCat.{u} k)) := fgModuleCat_simple_field
  mk_fgModuleCat_eq k V (𝟙_ (FGModuleCat.{u} k))

/-- Example. The only class of simple vector spaces is its own dual. -/
theorem dual_fgModuleCat (a : SimpleClass (FGModuleCat.{u} k)) : SimpleClass.dual k a = a := by
  rw [← SimpleClass.mk_out a, ← SimpleClass.mk_out (SimpleClass.dual k (SimpleClass.mk a.out))]
  exact mk_fgModuleCat_eq k _ _

/-- Value. For finite-dimensional vector spaces the multiplicity of `U` in `V ⊗ W` is the
product of the dimensions of the three spaces. -/
theorem fusionCoeff_fgModuleCat (V W U : FGModuleCat.{u} k) :
    fusionCoeff k V W U = finrank k U * (finrank k V * finrank k W) := by
  rw [fusionCoeff, (fgHomLinearEquiv k U (V ⊗ W)).finrank_eq, Module.finrank_linearMap,
    fgModuleCat_finrank_tensorObj]

end Vec

/-! ### The unit class -/

section Unit

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- Property. The chosen representative of the unit class is isomorphic to the unit
object. -/
theorem nonempty_unit_out_iso : Nonempty ((SimpleClass.unit k C).out ≅ 𝟙_ C) :=
  SimpleClass.nonempty_unit_out_iso k

/-- Property. The unit class is the class of the simple objects isomorphic to the unit
object. -/
theorem mk_eq_unit_iff (X : C) [Simple X] :
    SimpleClass.mk X = SimpleClass.unit k C ↔ Nonempty (X ≅ 𝟙_ C) :=
  have := IsFusion.simple_unit k C
  SimpleClass.mk_eq_mk_iff X (𝟙_ C)

/-- Property. The unit class is its own dual. -/
theorem dual_unit : SimpleClass.dual k (SimpleClass.unit k C) = SimpleClass.unit k C :=
  SimpleClass.dual_unit k

/-- The normalisation `X_0 = 𝟙` given back. There is a complete set of representatives of
the simple objects whose member at the unit class is the unit object itself: each member is
simple and isomorphic to the chosen representative of its class, every simple object is
isomorphic to exactly one member, and the multiplicities of the members are those of the
chosen representatives. -/
theorem exists_representatives_unit_eq :
    ∃ X : SimpleClass C → C, X (SimpleClass.unit k C) = 𝟙_ C ∧
      (∀ a, Simple (X a)) ∧ (∀ a, Nonempty (X a ≅ a.out)) ∧
      (∀ (Y : C) [Simple Y], ∃! a, Nonempty (Y ≅ X a)) ∧
      ∀ a b c, fusionCoeff k (X a) (X b) (X c) = fusionCoeff k a.out b.out c.out := by
  classical
  obtain ⟨eu⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  let X : SimpleClass C → C := fun a => if a = SimpleClass.unit k C then 𝟙_ C else a.out
  have hX : ∀ a, Nonempty (X a ≅ a.out) := fun a => by
    by_cases h : a = SimpleClass.unit k C
    · subst h
      exact ⟨eqToIso (if_pos rfl) ≪≫ eu.symm⟩
    · exact ⟨eqToIso (if_neg h)⟩
  refine ⟨X, if_pos rfl, fun a => ?_, hX, fun Y _ => ?_, fun a b c => ?_⟩
  · obtain ⟨e⟩ := hX a
    exact Simple.of_iso e
  · obtain ⟨a, ⟨e⟩, huniq⟩ := existsUnique_nonempty_iso_out Y
    exact ⟨a, ⟨e ≪≫ (hX a).some.symm⟩, fun b ⟨f⟩ => huniq b ⟨f ≪≫ (hX b).some⟩⟩
  · exact TensorCat.fusionCoeff_congr k (hX a).some (hX b).some (hX c).some

end Unit

/-! ### The dual class -/

section Dual

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultifusion k C]

/-- Property. The chosen representative of the dual class is a dual of the chosen
representative of the class. -/
theorem nonempty_exactPairing_out_dual (a : SimpleClass C) :
    Nonempty (ExactPairing a.out (SimpleClass.dual k a).out) :=
  SimpleClass.nonempty_exactPairing_out_dual k a

/-- Property. The dual class is the only class whose chosen representative is a dual of
the chosen representative of the class. -/
theorem eq_dual_of_exactPairing (a b : SimpleClass C)
    (h : Nonempty (ExactPairing a.out b.out)) : b = SimpleClass.dual k a := by
  obtain ⟨p⟩ := h
  have h1 := SimpleClass.dual_mk k a.out b.out
  rw [SimpleClass.mk_out, SimpleClass.mk_out] at h1
  exact h1.symm

include k in
/-- Property. A dual class exists and is unique: exactly one class has for chosen
representative a dual of the chosen representative of the given class. -/
theorem existsUnique_exactPairing_out (a : SimpleClass C) :
    ∃! b : SimpleClass C, Nonempty (ExactPairing a.out b.out) :=
  SimpleClass.existsUnique_exactPairing_out k a

/-- Property. The dual class of the class of `X` is the class of every dual `Y` of `X`,
with evaluation `Y ⊗ X ⟶ 𝟙`. -/
theorem dual_mk (X Y : C) [Simple X] [Simple Y] [ExactPairing X Y] :
    SimpleClass.dual k (SimpleClass.mk X) = SimpleClass.mk Y :=
  SimpleClass.dual_mk k X Y

/-- Property. The dual class of the class of `X` is also the class of every dual `Y` of `X`
on the other side, with evaluation `X ⊗ Y ⟶ 𝟙`: the side does not matter. -/
theorem dual_mk_of_leftDual (X Y : C) [Simple X] [Simple Y] [ExactPairing Y X] :
    SimpleClass.dual k (SimpleClass.mk X) = SimpleClass.mk Y :=
  SimpleClass.dual_mk_of_leftDual k X Y

/-- Property. Passing to the dual class is an involution. -/
theorem dual_dual (a : SimpleClass C) : SimpleClass.dual k (SimpleClass.dual k a) = a :=
  SimpleClass.dual_dual k a

end Dual

/-! ### Representations of the units of a finite field -/

section Units

variable (K : Type u) [Field K] [Finite K]

attribute [local instance] fdRep_units_isFusion unitsLine_simple unitsInvLine_simple
  fdRepTwin_simple

/-- Example. The trivial representation on the twin of the ground field, a simple object
isomorphic to the unit object and different from it, has the unit class. -/
theorem mk_fdRepTwin_eq_unit :
    SimpleClass.mk (fdRepTwin K Kˣ) = SimpleClass.unit K (FDRep K Kˣ) :=
  (mk_eq_unit_iff K (fdRepTwin K Kˣ)).mpr (fdRepTwin_nonempty_iso_unit K Kˣ)

/-- Value. The dual of the class of the line on which the units act by multiplication is
the class of the line on which they act by their inverses. -/
theorem dual_mk_unitsLine :
    SimpleClass.dual K (SimpleClass.mk (unitsLine K)) = SimpleClass.mk (unitsInvLine K) := by
  obtain ⟨e₁⟩ := unitsLine_tensor_unitsInvLine K
  obtain ⟨e₂⟩ := unitsInvLine_tensor_unitsLine K
  obtain ⟨p, -, -⟩ := ExactPairing.exists_of_tensorIso e₁.symm e₂
  exact @SimpleClass.dual_mk K _ _ _ _ _ _ _ (unitsLine K) (unitsInvLine K) _ _ p

/-- Value. When some unit is not its own inverse, the class of the line on which the units
act by multiplication is not its own dual. -/
theorem dual_mk_unitsLine_ne (u : Kˣ) (hu : u * u ≠ 1) :
    SimpleClass.dual K (SimpleClass.mk (unitsLine K)) ≠ SimpleClass.mk (unitsLine K) := by
  rw [dual_mk_unitsLine]
  intro h
  obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff _ _).1 h
  exact (unitsLine_not_iso_unitsInvLine K u hu).false e.symm

/-- Example. The representations of the units of a finite field in which some unit is not
its own inverse, as those of the field with five elements, have a class of simple objects
that is not its own dual. -/
theorem exists_dual_ne_self (u : Kˣ) (hu : u * u ≠ 1) :
    ∃ a : SimpleClass (FDRep K Kˣ), SimpleClass.dual K a ≠ a :=
  ⟨SimpleClass.mk (unitsLine K), dual_mk_unitsLine_ne K u hu⟩

/-- Value. When some unit is not `1`, the class of the line on which the units act by
multiplication is not the unit class. -/
theorem mk_unitsLine_ne_unit (u : Kˣ) (hu : u ≠ 1) :
    SimpleClass.mk (unitsLine K) ≠ SimpleClass.unit K (FDRep K Kˣ) := by
  intro h
  obtain ⟨e⟩ := (mk_eq_unit_iff K (unitsLine K)).mp h
  obtain ⟨e'⟩ := characterLine_one_iso (K := K) (G := Kˣ)
  have h1 : Units.coeHom K = 1 := eq_of_characterLine_iso (e ≪≫ e'.symm)
  exact hu (Units.ext (DFunLike.congr_fun h1 u))

/-- Example. The representations of the units of a finite field with more than two elements
have a class of simple objects other than the unit class. -/
theorem exists_ne_unit (u : Kˣ) (hu : u ≠ 1) :
    ∃ a : SimpleClass (FDRep K Kˣ), a ≠ SimpleClass.unit K (FDRep K Kˣ) :=
  ⟨SimpleClass.mk (unitsLine K), mk_unitsLine_ne_unit K u hu⟩

end Units

/-! ### Fusion multiplicities -/

section Fusion

variable (k : Type w) [Field k]

/-- Property. The multiplicity depends only on the isomorphism classes of the three
objects. -/
theorem fusionCoeff_congr {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] {X X' Y Y' Z Z' : C} (eX : X ≅ X') (eY : Y ≅ Y') (eZ : Z ≅ Z') :
    fusionCoeff k X Y Z = fusionCoeff k X' Y' Z' :=
  TensorCat.fusionCoeff_congr k eX eY eZ

/-- Property. A fully faithful linear monoidal functor preserves the multiplicities. -/
theorem fusionCoeff_map {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] (X Y Z : C) :
    fusionCoeff k (F.obj X) (F.obj Y) (F.obj Z) = fusionCoeff k X Y Z := by
  rw [fusionCoeff, fusionCoeff,
    (Linear.homCongr k (Iso.refl (F.obj Z)) (Functor.Monoidal.μIso F X Y)).finrank_eq]
  exact (LinearEquiv.ofBijective (F.mapLinearMap k (X := Z) (Y := X ⊗ Y))
    ⟨F.map_injective, F.map_surjective⟩).finrank_eq.symm

/-- Value. If `Z` is isomorphic to `X ⊗ Y` and its endomorphisms are the scalars, then `Z`
occurs exactly once in `X ⊗ Y`. -/
theorem fusionCoeff_eq_one_of_iso {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] {X Y Z : C} (e : Z ≅ X ⊗ Y) (h : finrank k (Z ⟶ Z) = 1) :
    fusionCoeff k X Y Z = 1 := by
  rw [fusionCoeff, ← (Linear.homCongr k (Iso.refl Z) e).finrank_eq, h]

open scoped Classical in
/-- Property. When `X ⊗ Y` is a direct sum of simple objects and `Z` is a simple object whose
endomorphisms are the scalars, the multiplicity of `Z` is the number of summands isomorphic
to `Z`. -/
theorem fusionCoeff_eq_card_of_iso_biproduct {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [HasKernels C] {ι : Type} [Fintype ι] {S : ι → C}
    [HasBiproduct S] [∀ i, Simple (S i)] {X Y : C} (e : X ⊗ Y ≅ ⨁ S) (Z : C) [Simple Z]
    (hZ : finrank k (Z ⟶ Z) = 1) :
    fusionCoeff k X Y Z = (Finset.univ.filter fun i => Nonempty (Z ≅ S i)).card := by
  rw [fusionCoeff, (Linear.homCongr k (Iso.refl Z) e).finrank_eq]
  exact finrank_hom_biproduct_of_finrank_end S Z hZ

/-- Convention. The multiplicity is zero when the space of morphisms from `Z` to `X ⊗ Y` is
not finite-dimensional. -/
theorem fusionCoeff_eq_zero_of_not_finite {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] (X Y Z : C) (h : ¬ Module.Finite k (Z ⟶ X ⊗ Y)) :
    fusionCoeff k X Y Z = 0 :=
  Module.finrank_of_not_finite h

/-- Value. In the skeletal pointed category of a monoid the object with label `c` occurs
once in the product of the objects with labels `a` and `b` if `c = a * b`, and does not
occur otherwise. -/
theorem fusionCoeff_pointedSkel {A : Type u} [Monoid A] [DecidableEq A]
    (X Y Z : PointedSkel k A) :
    fusionCoeff k X Y Z = if Z.as = X.as * Y.as then 1 else 0 :=
  PointedSkel.finrank_hom_tensor X Y Z

/-- Value. The order of the two factors matters: for two transpositions `s` and `t` of three
points that do not commute, the object `s * t` occurs in `s ⊗ t` and not in `t ⊗ s`. -/
theorem fusionCoeff_pointedSkel_perm :
    fusionCoeff ℚ (⟨Equiv.swap 0 1⟩ : PointedSkel ℚ (Equiv.Perm (Fin 3))) ⟨Equiv.swap 1 2⟩
        ⟨Equiv.swap 0 1 * Equiv.swap 1 2⟩ = 1 ∧
      fusionCoeff ℚ (⟨Equiv.swap 1 2⟩ : PointedSkel ℚ (Equiv.Perm (Fin 3))) ⟨Equiv.swap 0 1⟩
        ⟨Equiv.swap 0 1 * Equiv.swap 1 2⟩ = 0 := by
  constructor
  · exact PointedSkel.finrank_hom_of_eq rfl
  · exact PointedSkel.finrank_hom_of_ne (by decide)

/-- Value. For characters `χ`, `ψ`, `φ` of a monoid, the line of `φ` occurs once in the
tensor product of the lines of `χ` and `ψ` if `φ = χ * ψ`, and does not occur otherwise. -/
theorem fusionCoeff_characterLine {K : Type u} [Field K] {G : Type v} [Monoid G]
    (χ ψ φ : G →* K) [Decidable (φ = χ * ψ)] :
    fusionCoeff K (characterLine χ) (characterLine ψ) (characterLine φ) =
      if φ = χ * ψ then 1 else 0 := by
  split_ifs with h
  · subst h
    exact finrank_hom_characterLine_tensor χ ψ
  · exact finrank_hom_characterLine_tensor_of_ne h

/-- Property. In a braided category the multiplicity is symmetric in the two factors. -/
theorem fusionCoeff_comm {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] (X Y Z : C) :
    fusionCoeff k X Y Z = fusionCoeff k Y X Z :=
  TensorCat.fusionCoeff_comm k X Y Z

/-- Property. In a locally finite semisimple category over an algebraically closed field
the multiplicity of a simple object `Z` in `X ⊗ Y` is also the dimension of the space of
morphisms from `X ⊗ Y` to `Z`. -/
theorem fusionCoeff_eq_finrank_hom [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsLocallyFinite k C] [IsSemisimple C]
    (X Y Z : C) [Simple Z] : fusionCoeff k X Y Z = finrank k (X ⊗ Y ⟶ Z) :=
  finrank_hom_simple_comm k (X ⊗ Y) Z

/-- Property. In a fusion category over an algebraically closed field the unit class occurs
exactly once in the product of a class and its dual class. -/
theorem fusionCoeff_dual_unit [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsFusion k C] (a : SimpleClass C) :
    fusionCoeff k a.out (SimpleClass.dual k a).out (SimpleClass.unit k C).out = 1 :=
  SimpleClass.fusionCoeff_dual_unit k a

end Fusion

/-! ### Modules over the polynomial ring -/

section Polynomials

open scoped ModuleCat.Algebra

/-- Value. The multiplicity is taken from the morphisms into the tensor product. Among the
modules over `K[X]` the unit object is `K[X]`, and the line on which `X` acts by zero is a
quotient of it and not a submodule: it has multiplicity `0` in `𝟙 ⊗ 𝟙`, while the morphisms
from `𝟙 ⊗ 𝟙` to it form a line. -/
theorem fusionCoeff_polynomialModules (K : Type) [Field K] :
    fusionCoeff K (𝟙_ (ModuleCat.{0} (Polynomial K))) (𝟙_ (ModuleCat.{0} (Polynomial K)))
        ((ModuleCat.restrictScalars (Polynomial.evalRingHom (0 : K))).obj
          (ModuleCat.of K K)) = 0 ∧
      finrank K (𝟙_ (ModuleCat.{0} (Polynomial K)) ⊗ 𝟙_ (ModuleCat.{0} (Polynomial K)) ⟶
        (ModuleCat.restrictScalars (Polynomial.evalRingHom (0 : K))).obj
          (ModuleCat.of K K)) = 1 := by
  let Z := (ModuleCat.restrictScalars (Polynomial.evalRingHom (0 : K))).obj (ModuleCat.of K K)
  let u : ModuleCat.{0} (Polynomial K) := 𝟙_ (ModuleCat.{0} (Polynomial K))
  have e := (Linear.homCongr K (Iso.refl Z) (λ_ u)).finrank_eq
  have e' := (Linear.homCongr K (λ_ u) (Iso.refl Z)).finrank_eq
  constructor
  · rw [fusionCoeff]
    refine e.trans ?_
    have : Subsingleton (Z ⟶ u) := by
      refine subsingleton_of_forall_eq 0 fun f => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
      have h0 : (Polynomial.X : Polynomial K) • z = 0 := by
        show (Polynomial.evalRingHom (0 : K) Polynomial.X) • (show K from z) = (0 : K)
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X]
        exact zero_mul _
      have h1 : (Polynomial.X : Polynomial K) * (show Polynomial K from f.hom z) = 0 := by
        have := f.hom.map_smul (Polynomial.X : Polynomial K) z
        rw [h0, map_zero] at this
        exact this.symm
      exact (mul_eq_zero.1 h1).resolve_left Polynomial.X_ne_zero
    exact finrank_eq_zero_of_subsingleton _ _
  · refine e'.trans ?_
    let L : (u ⟶ Z) ≃ₗ[K] K :=
      { toFun := fun f => (show K from f.hom (1 : Polynomial K))
        map_add' := fun f g => rfl
        map_smul' := fun c f => by
          show (Polynomial.evalRingHom (0 : K) (algebraMap K (Polynomial K) c)) •
            (show K from f.hom (1 : Polynomial K)) = c • (show K from f.hom (1 : Polynomial K))
          simp
        invFun := fun z => ConcreteCategory.ofHom (C := ModuleCat (Polynomial K)) (X := u) (Y := Z)
          (LinearMap.toSpanSingleton (Polynomial K) Z (show Z from z))
        left_inv := fun f => ModuleCat.hom_ext (LinearMap.ext_ring (one_smul _ _))
        right_inv := fun z => by
          show LinearMap.toSpanSingleton (Polynomial K) Z (show Z from z) (1 : Polynomial K) =
            (show Z from z)
          exact LinearMap.toSpanSingleton_apply_one _ _ _ }
    rw [L.finrank_eq, Module.finrank_self]

end Polynomials

/-! ### The fusion rules of a fusion category -/

section Laws

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- Schur's lemma: in a fusion category over an algebraically closed field every
endomorphism of a simple object is a scalar. -/
theorem exists_eq_smul_id (X : C) (_hX : Simple X) (f : X ⟶ X) : ∃ c : k, f = c • 𝟙 X := by
  let := IsLocallyFinite.toAbelian k C
  have := IsLocallyFinite.finite_hom (k := k) X X
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
  exact ⟨c, hc.symm⟩

open Classical in
/-- Property. The unit class is a unit on the left for the multiplicities. -/
theorem fusionCoeff_unit_left (b c : SimpleClass C) :
    fusionCoeff k (SimpleClass.unit k C).out b.out c.out = if b = c then 1 else 0 :=
  SimpleClass.fusionCoeff_unit_left k (exists_eq_smul_id k) b c

open Classical in
/-- Property. The unit class is a unit on the right for the multiplicities. -/
theorem fusionCoeff_unit_right (b c : SimpleClass C) :
    fusionCoeff k b.out (SimpleClass.unit k C).out c.out = if b = c then 1 else 0 :=
  SimpleClass.fusionCoeff_unit_right k (exists_eq_smul_id k) b c

open Classical in
/-- Property. The unit class occurs in the product of two classes exactly when the second
is the dual class of the first, and then once. -/
theorem fusionCoeff_unit_eq_ite (a b : SimpleClass C) :
    fusionCoeff k a.out b.out (SimpleClass.unit k C).out =
      if b = SimpleClass.dual k a then 1 else 0 :=
  SimpleClass.fusionCoeff_unit_of_split k (exists_eq_smul_id k) a b

open Classical in
/-- Property. The dual class is determined by the morphisms to the unit object, on either
side: the space of morphisms from the product of the chosen representatives of `a` and `b`,
in either order, to the unit object is a line if `b` is the dual class of `a`, and zero
otherwise. -/
theorem finrank_tensor_out_hom_unit (a b : SimpleClass C) :
    finrank k (a.out ⊗ b.out ⟶ 𝟙_ C) = (if b = SimpleClass.dual k a then 1 else 0) ∧
      finrank k (b.out ⊗ a.out ⟶ 𝟙_ C) = if b = SimpleClass.dual k a then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_unit_out_iso k (C := C)
  have key : ∀ x y : SimpleClass C,
      finrank k (x.out ⊗ y.out ⟶ 𝟙_ C) = if y = SimpleClass.dual k x then 1 else 0 := by
    intro x y
    rw [← (Linear.homCongr k (Iso.refl (x.out ⊗ y.out)) e).finrank_eq,
      ← fusionCoeff_eq_finrank_hom k, fusionCoeff_unit_eq_ite]
  refine ⟨key a b, ?_⟩
  rw [key b a]
  exact if_congr ⟨fun h => by rw [h, dual_dual], fun h => by rw [h, dual_dual]⟩ rfl rfl

open Classical in
/-- Value. The space of morphisms from the unit object to the chosen representative of a
class is a line for the unit class and zero for every other class. -/
theorem finrank_unit_hom_out (a : SimpleClass C) :
    finrank k (𝟙_ C ⟶ a.out) = if a = SimpleClass.unit k C then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_unit_out_iso k (C := C)
  have := IsLocallyFinite.toAbelian k C
  rw [← (Linear.homCongr k e (Iso.refl a.out)).finrank_eq]
  split_ifs with h
  · subst h
    exact finrank_end_out k _
  · have : Subsingleton ((SimpleClass.unit k C).out ⟶ a.out) :=
      ⟨fun f g => by
        rw [hom_out_eq_zero_of_ne _ _ (Ne.symm h) f, hom_out_eq_zero_of_ne _ _ (Ne.symm h) g]⟩
    exact Module.finrank_zero_of_subsingleton

open Classical in
/-- Property. The product of two objects is a direct sum of chosen representatives of
classes of simple objects, in which each class occurs as many times as its multiplicity. -/
theorem exists_iso_biproduct_out (X Y : C) :
    ∃ (n : ℕ) (c : Fin n → SimpleClass C) (b : Bicone fun j => (c j).out),
      Nonempty b.IsBilimit ∧ Nonempty (X ⊗ Y ≅ b.pt) ∧
        ∀ d : SimpleClass C,
          fusionCoeff k X Y d.out = (Finset.univ.filter fun j => c j = d).card := by
  have := IsLocallyFinite.toAbelian k C
  have := IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k (X ⊗ Y)
  let c : Fin n → SimpleClass C := fun j => @SimpleClass.mk C _ _ (S j) (hS j)
  have hiso : ∀ j, Nonempty ((c j).out ≅ S j) := fun j =>
    @SimpleClass.nonempty_out_mk_iso C _ _ (S j) (hS j)
  let φ : ∀ j, (c j).out ≅ S j := fun j => Classical.choice (hiso j)
  let e' : X ⊗ Y ≅ ⨁ fun j => (c j).out :=
    e ≪≫ (biproduct.uniqueUpToIso S hb) ≪≫ (biproduct.mapIso φ).symm
  refine ⟨n, c, biproduct.bicone _, ⟨biproduct.isBilimit _⟩, ⟨e'⟩, fun d => ?_⟩
  rw [fusionCoeff_eq_card_of_iso_biproduct k e' d.out (finrank_end_out k d)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => (eq_of_nonempty_out_iso _ _ h).symm, fun h => h ▸ ⟨Iso.refl _⟩⟩

/-- Property. Frobenius reciprocity: the multiplicity of `c` in `a ⊗ b` is that of `b` in
`a* ⊗ c`. -/
theorem fusionCoeff_frobenius (a b c : SimpleClass C) :
    fusionCoeff k (SimpleClass.dual k a).out c.out b.out = fusionCoeff k a.out b.out c.out :=
  SimpleClass.fusionCoeff_frobenius_of_split k (exists_eq_smul_id k) a b c

/-- Property. The multiplicities are associative: both sides count the occurrences of `d` in
`a ⊗ b ⊗ c`. -/
theorem fusionCoeff_assoc [Fintype (SimpleClass C)] (a b c d : SimpleClass C) :
    ∑ u : SimpleClass C, fusionCoeff k a.out b.out u.out * fusionCoeff k u.out c.out d.out =
      ∑ u : SimpleClass C, fusionCoeff k b.out c.out u.out * fusionCoeff k a.out u.out d.out :=
  SimpleClass.fusionCoeff_assoc_of_split k (exists_eq_smul_id k) a b c d

end Laws

/-! ### Namesakes -/

/-- Link. The multiplicity is that of the six-j symbols and, on classes, that of the fusion
matrices. -/
theorem fusionCoeff_eq_namesakes (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (X Y Z : C) (i j l : CategoryTheory.SimpleClass C) :
    fusionCoeff k X Y Z = CategoryTheory.fusionCoeff k X Y Z ∧
      CategoryTheory.MonoidalCategory.fusionCoeff k i j l = fusionCoeff k i.1.out j.1.out l.1.out :=
  ⟨rfl, rfl⟩

/-- Link. The rank is the count of the classes of objects with simple representative. -/
theorem rank_eq_simpleClass_rank {C : Type u} [Category.{v} C] [HasZeroMorphisms C] :
    rank C = CategoryTheory.SimpleClass.rank C :=
  exists_equiv_categoryTheory_simpleClass.2

end TensorCat.SimplesSanity
