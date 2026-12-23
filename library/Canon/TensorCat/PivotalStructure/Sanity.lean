import Canon.TensorCat.PivotalStructure
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Dimension
import Canon.Lemmas.TensorCat.VecTrace
import Canon.Lemmas.TensorCat.PointedSkelRigid
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Hopf.FDRep.Pivotal
import Canon.Lemmas.Hopf.Representation
import Mathlib.Data.ZMod.Basic

/-!
# Tests for pivotal structures

A pivotal structure is the same datum as the structure of a pivotal category,
`CategoryTheory.PivotalCategoryB`, and as a pivotal structure in the sense of
`CategoryTheory.MonoidalCategory.PivotalStructure`, which gives the isomorphisms to the double
duals object by object. General properties: a right rigid category with a pivotal
structure has left duals, and the isomorphism of a dual object is the inverse of the mate of the
isomorphism of the object.

Examples. Finite-dimensional vector spaces have exactly one pivotal structure, the canonical
isomorphisms to the double duals. On the pointed category of a group `A` over `k`, the category
of `A`-graded modules of rank one in skeletal form, the pivotal structures are the characters of
`A`: a family of scalars is one exactly when it is multiplicative. So the constant family `2` is
none, the group `{1, -1}` has two pivotal structures over the rationals, and a category may have
several. The finite-dimensional representations of a Hopf algebra have a pivotal structure for
every pivotal element; for a group these are the canonical one and one for every central
element of the group.
-/

namespace CategoryTheory

namespace PivotalStructureSanity

open MonoidalCategory TensorCat

universe w v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The pivotal category given by a pivotal structure. -/
@[reducible] def toPivotalCategoryB (a : PivotalStructure C) : PivotalCategoryB C where
  pivotalIso X := a.iso.app X
  pivotalIso_naturality f := a.iso.hom.naturality f
  pivotalIso_tensor := a.tensor

/-- The pivotal structure of a pivotal category. -/
def ofPivotalCategoryB (P : PivotalCategoryB C) : PivotalStructure C where
  iso := NatIso.ofComponents (fun X => P.pivotalIso X) (fun f => P.pivotalIso_naturality f)
  tensor := P.pivotalIso_tensor

/-- Property. A pivotal structure on `C` is the same datum as the structure of a pivotal
category on `C`, with the same isomorphisms to the double duals. -/
theorem exists_equiv_pivotalCategoryB :
    ∃ e : PivotalStructure C ≃ PivotalCategoryB C,
      ∀ (a : PivotalStructure C) (X : C), (e a).pivotalIso X = a.iso.app X :=
  ⟨{ toFun := toPivotalCategoryB
     invFun := ofPivotalCategoryB
     left_inv := fun a => by
       cases a
       rfl
     right_inv := fun P => rfl }, fun _ _ => rfl⟩

/-- Property. A pivotal structure on `C` is the same datum as a pivotal structure in the sense
of `CategoryTheory.MonoidalCategory.PivotalStructure`, a family of isomorphisms `X ≅ X**`
given object by object with its naturality and its compatibility with the tensor product:
the correspondence keeps the isomorphisms to the double duals. -/
theorem exists_equiv_monoidalCategory_pivotalStructure :
    ∃ e : PivotalStructure C ≃ MonoidalCategory.PivotalStructure C,
      ∀ (a : PivotalStructure C) (X : C), (e a).iso X = a.iso.app X :=
  ⟨{ toFun := fun a =>
       { iso := fun X => a.iso.app X
         naturality := fun f => a.iso.hom.naturality f
         tensor := a.tensor }
     invFun := fun φ =>
       { iso := NatIso.ofComponents (fun X => φ.iso X) (fun f => φ.naturality f)
         tensor := φ.tensor }
     left_inv := fun a => by
       cases a
       rfl
     right_inv := fun φ => rfl }, fun _ _ => rfl⟩

/-- Property. The components of a pivotal structure are isomorphisms from the objects to their
double duals, and the double dual functor sends a morphism to the mate of its mate. -/
theorem iso_app_naturality (a : PivotalStructure C) {X Y : C} (f : X ⟶ Y) :
    f ≫ a.iso.hom.app Y = a.iso.hom.app X ≫ rightAdjointMate (rightAdjointMate f) :=
  a.iso.hom.naturality f

/-- Property. A right rigid monoidal category with a pivotal structure is rigid: the right dual
of every object is also a left dual of it, so the category is one of the rigid categories of
the source. -/
theorem nonempty_leftRigidCategory (a : PivotalStructure C) : Nonempty (LeftRigidCategory C) :=
  ⟨{ leftDual := fun X =>
      { leftDual := (Xᘁ : C)
        exact := exactPairingCongrRight (show X ≅ ((Xᘁ : C)ᘁ : C) from a.iso.app X) } }⟩

/-- Property. The isomorphism of a dual object is the inverse of the mate of the isomorphism of
the object. -/
theorem iso_rightDual_inv (a : PivotalStructure C) (X : C) :
    a.iso.inv.app (Xᘁ : C) = (a.iso.hom.app X)ᘁ :=
  Pivotal.RigidDuals.inv_rightDual (fun X : C => a.iso.app X)
    (fun f => a.iso.hom.naturality f) (fun X Y => a.tensor X Y) X

end General

section Vec

variable {K : Type u} [Field K]

/-- Example. Finite-dimensional vector spaces have a pivotal structure: the canonical
isomorphisms from the spaces to their double duals, each sending a vector to the evaluation at
this vector. -/
theorem exists_pivotalStructure_vec :
    ∃ a : PivotalStructure (FGModuleCat.{u} K), ∀ V : FGModuleCat.{u} K,
      (a.iso.hom.app V).hom.hom = Module.Dual.eval K V :=
  ⟨{ iso := NatIso.ofComponents (fun V => fgModuleCatDoubleDualIso K V)
       (fun f => fgModuleCatDoubleDualIso_naturality K f)
     tensor := fun X Y => fgModuleCatDoubleDualIso_tensor K X Y },
    fun _ => rfl⟩

/-- Value. Finite-dimensional vector spaces have only one pivotal structure: every pivotal
structure consists of the canonical isomorphisms to the double duals. -/
theorem iso_app_vec (a : PivotalStructure (FGModuleCat.{u} K)) (V : FGModuleCat.{u} K) :
    a.iso.app V = fgModuleCatDoubleDualIso K V :=
  fgModuleCat_doubleDualIso_unique K (fun V => a.iso.app V)
    (fun f => a.iso.hom.naturality f) (fun X Y => a.tensor X Y) V

end Vec

section Pointed

variable {k : Type w} [CommRing k] {A : Type u} [Group A]

/-- The pivotal structure of the pointed category of a group `A` given by a character of `A`:
the isomorphism of the object `x` is the scalar `χ x`. -/
def pointedPivotal (χ : A →* kˣ) : PivotalStructure (PointedSkel k A) :=
  ofPivotalCategoryB
    { pivotalIso := fun X => PointedSkel.scalarIso (inv_inv X.as).symm (χ X.as)
      pivotalIso_naturality := fun {X Y} f => PointedSkel.hom_ext (by
        by_cases h : X.as = Y.as
        · simp [h, mul_comm]
        · simp [PointedSkel.val_eq_zero f h])
      pivotalIso_tensor := fun X Y => PointedSkel.hom_ext (by simp [doubleDualTensorHom]) }

/-- Example. On the pointed category of a group `A`, a family of invertible scalars is the
family of isomorphisms of a pivotal structure exactly when it is multiplicative: the pivotal
structures are the characters of `A`. -/
theorem exists_pivotalStructure_pointed_iff (t : A → kˣ) :
    (∃ a : PivotalStructure (PointedSkel k A), ∀ X : PointedSkel k A,
        (a.iso.hom.app X).1 = t X.as) ↔ ∀ x y : A, t (x * y) = t x * t y := by
  constructor
  · rintro ⟨a, ha⟩ x y
    have hP : ∀ X : PointedSkel k A, ((toPivotalCategoryB a).pivotalIso X).hom.1 = t X.as := ha
    have h := congrArg Subtype.val
      ((toPivotalCategoryB a).pivotalIso_tensor (⟨x⟩ : PointedSkel k A) ⟨y⟩)
    simp only [doubleDualTensorHom, PointedSkel.comp_val, PointedSkel.rightAdjointMate_val,
      PointedSkel.rightDualTensorIso_inv_val, PointedSkel.rightDualTensorIso_hom_val,
      PointedSkel.tensorHom_val, mul_one, hP] at h
    exact Units.ext h
  · intro h
    have h1 : t 1 = 1 := by
      have := h 1 1
      rw [one_mul] at this
      exact (mul_eq_left.mp this.symm)
    exact ⟨pointedPivotal ⟨⟨t, h1⟩, h⟩, fun X => rfl⟩

/-- Example. A family of isomorphisms to the double duals that is not compatible with the
tensor product is not a pivotal structure: on the pointed category of the group with three
elements over the integers modulo `7`, no pivotal structure has all its scalars equal to
`2`. -/
theorem not_exists_pivotalStructure_const :
    ¬ ∃ a : PivotalStructure (PointedSkel (ZMod 7) (Multiplicative (ZMod 3))),
        ∀ X, (a.iso.hom.app X).1 = 2 := by
  rintro ⟨a, ha⟩
  have h := (exists_pivotalStructure_pointed_iff
    (fun _ : Multiplicative (ZMod 3) => (⟨2, 4, by decide, by decide⟩ : (ZMod 7)ˣ))).1
      ⟨a, fun X => ha X⟩ 1 1
  exact absurd (congrArg Units.val h) (by decide)

/-- Example. A category may have several pivotal structures: the pointed category of the group
`{1, -1}` over the rationals has one with all scalars `1` and one with the scalar `-1` at the
element `-1`. -/
theorem exists_two_pivotalStructures_pointed :
    ∃ a b : PivotalStructure (PointedSkel ℚ ℤˣ),
      (∀ X, (a.iso.hom.app X).1 = 1) ∧ (b.iso.hom.app ⟨-1⟩).1 = -1 := by
  obtain ⟨a, ha⟩ := (exists_pivotalStructure_pointed_iff (k := ℚ)
    (fun _ : ℤˣ => (1 : ℚˣ))).2 (fun _ _ => (one_mul 1).symm)
  obtain ⟨b, hb⟩ := (exists_pivotalStructure_pointed_iff (k := ℚ)
    (fun x : ℤˣ => Units.map (Int.castRingHom ℚ).toMonoidHom x)).2 (fun x y => map_mul _ x y)
  refine ⟨a, b, fun X => by rw [ha]; rfl, ?_⟩
  rw [hb]
  simp

end Pointed

section Hopf

open Hopf

variable {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A] {g : A}

/-- Example. The finite-dimensional representations of a Hopf algebra `A` have a pivotal
structure for every pivotal element `g` of `A`, a group-like element by which the square of the
antipode is the conjugation: the isomorphism of `M` sends `m` to the functional
`φ ↦ φ (g • m)`. For a Hopf algebra whose antipode is an involution, such as a semisimple one
in characteristic zero, `g = 1` is a pivotal element. -/
theorem exists_pivotalStructure_fdRep (hg : IsPivotalElem k g) :
    ∃ a : PivotalStructure (Hopf.FDRep k A),
      ∀ M : Hopf.FDRep k A, a.iso.app M = Hopf.FDRep.pivotalIso hg M :=
  ⟨ofPivotalCategoryB (Hopf.FDRep.pivotalCategory hg), fun _ => rfl⟩

/-- Example. The finite-dimensional representations of a group `G`, the modules over its group
algebra, have the canonical pivotal structure, that of the pivotal element `1`; and every
central element `z` of `G` gives another one, that of the pivotal element `z`, whose
isomorphisms are the canonical ones composed with the action of `z`. -/
theorem exists_pivotalStructure_rep_group {G : Type u} [Group G] (z : G)
    (hz : ∀ x : G, z * x = x * z) :
    ∃ (h1 : IsPivotalElem k (1 : MonoidAlgebra k G))
      (hz' : IsPivotalElem k (MonoidAlgebra.of k G z))
      (a b : PivotalStructure (Hopf.FDRep k (MonoidAlgebra k G))),
      (∀ M, a.iso.app M = Hopf.FDRep.pivotalIso h1 M) ∧
        ∀ M, b.iso.app M = Hopf.FDRep.pivotalIso hz' M := by
  have h1 : IsPivotalElem k (1 : MonoidAlgebra k G) :=
    (isSphericalElem_one_monoidAlgebra (R := k) (G := G)).toIsPivotalElem
  have hc : ∀ x : MonoidAlgebra k G, MonoidAlgebra.of k G z * x = x * MonoidAlgebra.of k G z := by
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of g => rw [← map_mul, ← map_mul, hz]
    | add f g hf hg => rw [mul_add, add_mul, hf, hg]
    | smul r f hf => rw [mul_smul_comm, smul_mul_assoc, hf]
  have hz' : IsPivotalElem k (MonoidAlgebra.of k G z) := by
    have := h1.mul_of_central (MonoidAlgebra.isGroupLikeElem_of z) hc
    rwa [one_mul] at this
  exact ⟨h1, hz', ofPivotalCategoryB (Hopf.FDRep.pivotalCategory h1),
    ofPivotalCategoryB (Hopf.FDRep.pivotalCategory hz'), fun _ => rfl, fun _ => rfl⟩

end Hopf

end PivotalStructureSanity

end CategoryTheory
