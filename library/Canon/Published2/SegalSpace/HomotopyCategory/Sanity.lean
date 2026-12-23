import Canon.CobordismLurie.FirstHoCat
import Canon.Published2.SegalSpace.HomotopyCategory
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for the homotopy category of a Segal space

For a Segal space the classes of arrows are the path components of the mapping spaces, and the
category that they form is the homotopy category; it is determined up to an isomorphism of
categories. The homotopy category of the nerve of a category is the category.
-/

namespace Published2.SegalSpace.HomotopyCategorySanity

universe w v u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

section Segal

variable {X : NUpleSimplicialSpace.{u} 1} {x y z : X.Obj}

/-- In a simplicial space the classes of arrows are the path components of the mapping space. -/
noncomputable def componentEquiv (x y : X.Obj) :
    ArrowClass X x y ≃ SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) where
  toFun := Quot.lift (SSet.π₀.mk (X := mapSpace X.zeroSlice (X.objZero x) (X.objZero y)))
    fun _ _ h => h
  invFun := SSet.π₀.lift (Quot.mk _) fun a b e => Quot.sound (SSet.π₀.sound e)
  left_inv q := Quot.inductionOn q fun _ => rfl
  right_inv q := by
    induction q
    rfl

/-- In a simplicial space composition of classes is composition of path components. -/
theorem isComposite_iff (f : ArrowClass X x y) (g : ArrowClass X y z) (h : ArrowClass X x z) :
    f.IsComposite g h ↔ HigherCat.IsComposite X.zeroSlice (componentEquiv x y f)
      (componentEquiv y z g) (componentEquiv x z h) :=
  exists_congr fun _ => and_congr ((componentEquiv x y).injective.eq_iff (b := f)).symm
    (and_congr ((componentEquiv y z).injective.eq_iff (b := g)).symm
      ((componentEquiv x z).injective.eq_iff (b := h)).symm)

open CobordismLurie in
/-- The category of the path components of the mapping spaces of a Segal space is its homotopy
category. -/
theorem isHomotopyCategory_firstHoCat (hX : IsSegalSpace X.zeroSlice) :
    IsHomotopyCategory X (C := FirstHoCat X hX) ⟨.mk, fun a => a.obj, fun _ => rfl, fun _ => rfl⟩
      componentEquiv where
  map_id x := (FirstHoCat.id_eq (h := hX) ⟨x⟩).symm
  isComposite_iff {x y z} f g h := by
    refine (isComposite_iff f g h).trans ⟨FirstHoCat.comp_eq (a := ⟨x⟩) (b := ⟨y⟩) (c := ⟨z⟩), ?_⟩
    intro e
    exact e ▸ FirstHoCat.isComposite_comp (h := hX) (a := ⟨x⟩) (b := ⟨y⟩) (c := ⟨z⟩) _ _

end Segal

section Comparison

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {C : Type w} [Category.{v} C]
  {φ : X.Obj ≃ C} {ψ : ∀ x y : X.Obj, ArrowClass X x y ≃ (φ x ⟶ φ y)}

/-- A category that is the homotopy category is isomorphic to the category given by generators and
relations, through the given bijections. -/
theorem exists_isEquivalence (h : IsHomotopyCategory X φ ψ) :
    ∃ F : hoCat X ⥤ C, F.IsEquivalence ∧ Function.Bijective F.obj ∧
      ∃ e : ∀ x, F.obj (hoCat.mk x) = φ x, ∀ (x y : X.Obj) (a : (X.homSpace x y).Obj),
        F.map (hoCat.homMk a) = eqToHom (e x) ≫ ψ x y (Quot.mk _ a) ≫ eqToHom (e y).symm := by
  have hcomp : ∀ (x y z : X.Obj) (t : (X.compSpace x y z).Obj),
      ψ x y (Quot.mk _ (objMap (X.compFirst x y z) t)) ≫
          ψ y z (Quot.mk _ (objMap (X.compSecond x y z) t)) =
        ψ x z (Quot.mk _ (objMap (X.compComposite x y z) t)) :=
    fun x y z t => (h.isComposite_iff _ _ _).1 ⟨t, rfl, rfl, rfl⟩
  have hex : ∀ (x y z : X.Obj) (u : ArrowClass X x y) (v : ArrowClass X y z),
      ∃ t : (X.compSpace x y z).Obj, Quot.mk _ (objMap (X.compFirst x y z) t) = u ∧
        Quot.mk _ (objMap (X.compSecond x y z) t) = v := fun x y z u v =>
    have ⟨t, h₁, h₂, _⟩ := (h.isComposite_iff u v ((ψ x z).symm (ψ x y u ≫ ψ y z v))).2 (by simp)
    ⟨t, h₁, h₂⟩
  obtain ⟨hfull, hfaithful⟩ := hoCat.lift_full_and_faithful hex φ (fun x y => ψ x y) h.map_id hcomp
    fun x y => (ψ x y).bijective
  refine ⟨hoCat.lift φ (fun x y => ψ x y) h.map_id hcomp, ?_, ?_, fun _ => rfl, fun x y a => ?_⟩
  · exact { faithful := hfaithful, full := hfull, essSurj := ⟨fun c => ⟨hoCat.mk (φ.symm c),
      ⟨eqToIso (φ.apply_symm_apply c)⟩⟩⟩ }
  · refine ⟨fun p q hpq => ?_, fun c => ⟨hoCat.mk (φ.symm c), φ.apply_symm_apply c⟩⟩
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    exact congrArg hoCat.mk (φ.injective hpq)
  · exact (hoCat.lift_map_homMk φ (fun x y => ψ x y) h.map_id hcomp a).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

end Comparison

section Nerve

variable (C : Type u) [Category.{v} C]

/-- A category is the homotopy category of its nerve. -/
theorem isHomotopyCategory_nerve :
    IsHomotopyCategory (discreteSpace.obj (nerve C)) nerveEquiv (nerveClassEquiv C) where
  map_id := nerveClassEquiv_idHom C
  isComposite_iff {x y z} f g h := by
    constructor
    · rintro ⟨t, rfl, rfl, rfl⟩
      exact nerveClassEquiv_comp C x y z t
    · intro e
      obtain ⟨t, rfl, rfl⟩ := nerve_exists_comp C x y z f g
      exact ⟨t, rfl, rfl, (nerveClassEquiv C x z).injective
        ((nerveClassEquiv_comp C x y z t).symm.trans e)⟩

/-- The classes of arrows of the nerve of a category are its morphisms. -/
theorem nonempty_equiv_hom (x y : (nerve C) _⦋0⦌) :
    Nonempty (ArrowClass (discreteSpace.obj (nerve C)) x y ≃ (nerveEquiv x ⟶ nerveEquiv y)) :=
  ⟨nerveClassEquiv C x y⟩

/-- The comparison functor of the nerve is an isomorphism of categories. -/
theorem isEquivalence_ofNerve : (ofNerve C).IsEquivalence ∧ Function.Bijective (ofNerve C).obj :=
  hoCat.ofNerve_isEquivalence C

/-- The comparison functor sends the class of an arrow of the nerve to the morphism it is. -/
theorem ofNerve_map_homMk {x y : C}
    (a : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).Obj) :
    (ofNerve C).map (hoCat.homMk a) = discreteSpace.nerveHomEquiv x y a :=
  hoCat.ofNerve_map_homMk a

/-- The comparison functors are natural in the category. -/
theorem map_nerveMap_comp_ofNerve {D : Type u} [Category.{v} D] (F : C ⥤ D) :
    hoCat.map (discreteSpace.map (nerveMap F)) ⋙ ofNerve D = ofNerve C ⋙ F :=
  hoCat.map_nerveMap_comp_ofNerve F

/-- The bijections matter: the opposite of a monoid, with the same elements, is the homotopy
category of the nerve of the monoid only if the monoid is commutative. -/
theorem mul_comm_of_isHomotopyCategory_op {M : Type u} [Monoid M]
    (h : IsHomotopyCategory (C := SingleObj Mᵐᵒᵖ) (discreteSpace.obj (nerve (SingleObj M)))
      nerveEquiv fun x y => (nerveClassEquiv (SingleObj M) x y).trans MulOpposite.opEquiv)
    (a b : M) : a * b = b * a := by
  let x : (nerve (SingleObj M)) _⦋0⦌ := nerveEquiv.symm (SingleObj.star M)
  let e : ArrowClass (discreteSpace.obj (nerve (SingleObj M))) x x ≃ M :=
    nerveClassEquiv (SingleObj M) x x
  have h₁ := ((isHomotopyCategory_nerve (SingleObj M)).isComposite_iff (e.symm b) (e.symm a)
    (e.symm (a * b))).2 ((congrArg₂ (fun p q : M => q * p) (e.apply_symm_apply b)
      (e.apply_symm_apply a)).trans (e.apply_symm_apply (a * b)).symm)
  have h₂ := (h.isComposite_iff _ _ _).1 h₁
  have h₃ : MulOpposite.op (e (e.symm a)) * MulOpposite.op (e (e.symm b)) =
    MulOpposite.op (e (e.symm (a * b))) := h₂
  simpa using (congrArg MulOpposite.unop h₃).symm

end Nerve

end Published2.SegalSpace.HomotopyCategorySanity
