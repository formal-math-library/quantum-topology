/-
Tests for the double and quadruple duals and for conjugation as monoidal functors.
-/
import Canon.Hopf.FDRep.LeftDual
import Canon.Lemmas.DrinfeldCenter.PointedCenter
import Canon.Lemmas.FurtherTheory.DoubleDualInverse
import Canon.Lemmas.FurtherTheory.DoubleDualMonoid
import Canon.Lemmas.FurtherTheory.DualBimodule
import Canon.Lemmas.Hopf.Adjoint
import Canon.Lemmas.Hopf.FDRepDual
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Lemmas.Hopf.FunctionGroup
import Canon.Lemmas.Hopf.Taft
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.TensorCat.RadfordFourth.Extend
import Canon.Lemmas.TensorCat.ShiftDuals
import Canon.Lemmas.TensorCat.SignedPointed
import Canon.TensorCat.QuadrupleDual
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for the quadruple dual and conjugation

* The values on objects and morphisms, and the comparisons against those of the double dual of a
  tensor product; all comparisons are isomorphisms.
* In a pivotal category the double and the quadruple dual are monoidally the identity.
* In the natural numbers with the shift `x + 1` as dual the double dual moves an object by `2`,
  the quadruple dual by `4`; with `x + 3` as left dual the double left dual moves it by `6`.
* In the representations of a Hopf algebra `a` acts on the double duals through `S^{±2} a` and on
  the quadruple dual through `S⁴ a`; for the Taft algebra these actions differ from that of `a`
  and the two double duals from each other. The double left dual inverts the double right dual.
* Where `S² = id`, as for `Vec`, `Rep G` and `Vec_G`, the canonical maps `V → V**` are monoidal
  isomorphisms of the identity with both double duals.
* For algebra objects `A`, `B` the double duals `B**`, `**A` are algebra objects and the duals
  `M ↦ M*`, `M ↦ *M` equivalences of bimodule categories (Lemma 2.4.13), which for modules are
  compatible with tensoring (Corollary 2.4.14).
* In the pointed category of a bicharacter all comparisons have scalar one.
* Conjugation by the unit is monoidally the identity; in the category of the permutations of
  three letters conjugation by `c` sends `x` to `c x c⁻¹`.
-/

namespace TensorCat.QuadrupleDualSanity

universe v u

open CategoryTheory MonoidalCategory ExactPairing Opposite Functor.LaxMonoidal HopfAlgebra
open Hopf (FDRep Taft)

section Right

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

attribute [local instance 2000] RightRigidCategory.rightDual

/-- Value. The double dual sends `X` to `Xᘁᘁ` and `f` to the mate of its mate. -/
theorem doubleRightDual_values {X Y : C} (f : X ⟶ Y) :
    (doubleRightDual C).obj X = ((Xᘁ : C)ᘁ : C) ∧ (doubleRightDual C).map f = ((fᘁ)ᘁ) :=
  ⟨rfl, rfl⟩

/-- Value. The comparison of a tensor product is inverse to that of `(X ⊗ Y)ᘁᘁ` with
`Xᘁᘁ ⊗ Yᘁᘁ`, and the comparison of the unit to that of `𝟙ᘁᘁ` with `𝟙`. -/
theorem doubleRightDual_comparisons (X Y : C) :
    μ (doubleRightDual C).toFunctor X Y ≫ doubleDualTensorHom X Y = 𝟙 _ ∧
      ε (doubleRightDual C).toFunctor ≫ (doubleDualUnitIso C).hom = 𝟙 _ :=
  ⟨(asIso (doubleDualTensorHom X Y)).inv_hom_id, (doubleDualUnitIso C).inv_hom_id⟩

/-- Property. The double dual is monoidal, not only lax. -/
theorem isIso_doubleRightDual (X Y : C) :
    IsIso (μ (doubleRightDual C).toFunctor X Y) ∧ IsIso (ε (doubleRightDual C).toFunctor) :=
  ⟨inferInstanceAs (IsIso ((asIso (doubleDualTensorHom X Y)).symm.hom)),
    inferInstanceAs (IsIso (doubleDualUnitIso C).symm.hom)⟩

/-- Value. The quadruple dual sends `X` to `Xᘁᘁᘁᘁ` and `f` to the fourfold mate. -/
theorem quadrupleDual_values {X Y : C} (f : X ⟶ Y) :
    (quadrupleDual C).obj X = ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C) ∧
      (quadrupleDual C).map f = (((fᘁ)ᘁ)ᘁ)ᘁ :=
  ⟨rfl, rfl⟩

/-- Value. The comparisons of the quadruple dual are those of the double dual of the double
duals followed by the double dual of those of the double dual. -/
theorem quadrupleDual_comparisons (X Y : C) :
    μ (quadrupleDual C).toFunctor X Y ≫ ((doubleDualTensorHom X Y)ᘁ)ᘁ ≫
        doubleDualTensorHom ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) = 𝟙 _ ∧
      ε (quadrupleDual C).toFunctor ≫ (((doubleDualUnitIso C).hom)ᘁ)ᘁ ≫
        (doubleDualUnitIso C).hom = 𝟙 _ := by
  obtain ⟨h1, h2⟩ := doubleRightDual_comparisons X Y
  obtain ⟨h3, -⟩ := doubleRightDual_comparisons ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C)
  refine ⟨?_, ?_⟩
  · change (μ (doubleRightDual C).toFunctor _ _ ≫
      (doubleRightDual C).map (μ (doubleRightDual C).toFunctor X Y)) ≫
        (doubleRightDual C).map (doubleDualTensorHom X Y) ≫ _ = _
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (((doubleRightDual C).map_comp _ _).symm.trans ((congrArg (doubleRightDual C).map h1).trans
        ((doubleRightDual C).map_id _)))) |>.trans (Category.id_comp _))).trans h3
  · change (ε (doubleRightDual C).toFunctor ≫
      (doubleRightDual C).map (ε (doubleRightDual C).toFunctor)) ≫
        (doubleRightDual C).map (doubleDualUnitIso C).hom ≫ _ = _
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (((doubleRightDual C).map_comp _ _).symm.trans ((congrArg (doubleRightDual C).map h2).trans
        ((doubleRightDual C).map_id _)))) |>.trans (Category.id_comp _))).trans h2

/-- Property. The quadruple dual is monoidal, not only lax. -/
theorem isIso_quadrupleDual (X Y : C) :
    IsIso (μ (quadrupleDual C).toFunctor X Y) ∧ IsIso (ε (quadrupleDual C).toFunctor) := by
  obtain ⟨h1, h2⟩ := isIso_doubleRightDual X Y
  obtain ⟨h3, -⟩ := isIso_doubleRightDual ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C)
  exact ⟨IsIso.comp_isIso' h3 (Functor.map_isIso _ _),
    IsIso.comp_isIso' h2 (Functor.map_isIso _ _)⟩

/-- Example. In a pivotal category the double dual is monoidally the identity, by the pivotal
isomorphisms. -/
theorem doubleRightDual_pivotal [PivotalCategoryB C] :
    Nonempty (LaxMonoidalFunctor.of (𝟭 C) ≅ doubleRightDual C) := by
  refine ⟨LaxMonoidalFunctor.isoOfComponents (fun X => PivotalCategoryB.pivotalIso X)
    (fun f => PivotalCategoryB.pivotalIso_naturality f) ?_ (fun X Y => ?_)⟩
  · change 𝟙 (𝟙_ C) ≫ _ = (doubleDualUnitIso C).inv
    rw [Category.id_comp, ← cancel_mono (doubleDualUnitIso C).hom,
      PivotalCategoryB.pivotalIso_unit_hom_comp, Iso.inv_hom_id]
  · change 𝟙 (X ⊗ Y) ≫ _ = _
    refine (Category.id_comp _).trans ((cancel_mono (doubleDualTensorHom X Y)).1 ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact (PivotalCategoryB.pivotalIso_tensor X Y).trans
      ((congrArg (_ ≫ ·) (doubleRightDual_comparisons X Y).1).trans (Category.comp_id _)).symm

/-- Property (Exercise 4.7.9). For a monoidal isomorphism `e` of the identity with the double
dual the component at a dual `Xᘁ` is inverse to the dual of the component at `X`. -/
theorem doubleRightDual_iso_rightDual (e : LaxMonoidalFunctor.of (𝟭 C) ≅ doubleRightDual C)
    (X : C) : e.hom.hom.app (Xᘁ : C) ≫ (e.hom.hom.app X)ᘁ = 𝟙 (Xᘁ : C) := by
  let : PivotalCategoryB C :=
    { pivotalIso := fun Y =>
        { hom := e.hom.hom.app Y
          inv := e.inv.hom.app Y
          hom_inv_id := congrArg (fun t => t.hom.app Y) e.hom_inv_id
          inv_hom_id := congrArg (fun t => t.hom.app Y) e.inv_hom_id }
      pivotalIso_naturality := fun f => e.hom.hom.naturality f
      pivotalIso_tensor := fun Y Z => by
        have h := congrArg (· ≫ doubleDualTensorHom Y Z) (e.hom.isMonoidal.tensor Y Z)
        refine ((congrArg (· ≫ _) (Category.id_comp (e.hom.hom.app (Y ⊗ Z)))).symm.trans h).trans ?_
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (doubleRightDual_comparisons Y Z).1).trans (Category.comp_id _)) }
  exact PivotalCategoryB.pivotalIso_rightDual_hom_comp X

/-- Example. In a pivotal category the quadruple dual is monoidally the identity. -/
theorem quadrupleDual_pivotal [PivotalCategoryB C] :
    Nonempty (LaxMonoidalFunctor.of (𝟭 C) ≅ quadrupleDual C) := by
  obtain ⟨e⟩ := doubleRightDual_pivotal (C := C)
  let e₀ : 𝟭 C ≅ (doubleRightDual C).toFunctor :=
    { hom := e.hom.hom
      inv := e.inv.hom
      hom_inv_id := congrArg LaxMonoidalFunctor.Hom.hom e.hom_inv_id
      inv_hom_id := congrArg LaxMonoidalFunctor.Hom.hom e.inv_hom_id }
  have : NatTrans.IsMonoidal e₀.hom := e.hom.isMonoidal
  let e₁ : 𝟭 C ≅ (doubleRightDual C).toFunctor ⋙ (doubleRightDual C).toFunctor :=
    (𝟭 C).leftUnitor.symm ≪≫ NatIso.hcomp e₀ e₀
  have h₁ : NatTrans.IsMonoidal e₁.hom :=
    inferInstanceAs (NatTrans.IsMonoidal ((𝟭 C).leftUnitor.inv ≫ (e₀.hom ◫ e₀.hom)))
  exact ⟨@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ (.of (𝟭 C)) (quadrupleDual C) e₁ h₁⟩

end Right

section Left

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

attribute [local instance 2000] LeftRigidCategory.leftDual

/-- Value. The double left dual sends `X` to `ᘁᘁX` and `f` to the mate of its mate. -/
theorem doubleLeftDual_values {X Y : C} (f : X ⟶ Y) :
    (doubleLeftDual C).obj X = (ᘁ(ᘁX : C) : C) ∧ (doubleLeftDual C).map f = (ᘁ(ᘁf)) :=
  ⟨rfl, rfl⟩

/-- Property. The comparisons of the double left dual are the mates of the comparisons
`ᘁ(X ⊗ Y) ≅ ᘁY ⊗ ᘁX` and `ᘁ𝟙 ≅ 𝟙`. -/
theorem doubleLeftDual_comparisons (X Y : C) :
    AreMates (X₁ := (ᘁ(ᘁX : C) : C) ⊗ (ᘁ(ᘁY : C) : C)) (X₂ := (ᘁ(ᘁ(X ⊗ Y) : C) : C))
        (μ (doubleLeftDual C).toFunctor X Y) (leftDualTensorIso X Y).hom ∧
      @AreMates C _ _ _ _ _ _ exactPairingUnit
        (@HasLeftDual.exact C _ _ (ᘁ(𝟙_ C) : C) (LeftRigidCategory.leftDual _))
        (ε (doubleLeftDual C).toFunctor) (leftDualUnitIso C).hom :=
  ⟨areMates_doubleLeftDualTensorIso_hom X Y, areMates_doubleLeftDualUnitIso_hom⟩

/-- Property. The double left dual is monoidal, not only lax. -/
theorem isIso_doubleLeftDual (X Y : C) :
    IsIso (μ (doubleLeftDual C).toFunctor X Y) ∧ IsIso (ε (doubleLeftDual C).toFunctor) :=
  ⟨inferInstanceAs (IsIso (doubleLeftDualTensorIso X Y).hom),
    inferInstanceAs (IsIso (doubleLeftDualUnitIso (C := C)).hom)⟩

end Left

section Conjugation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Value. Conjugation sends `X` to `(D ⊗ X) ⊗ E` and `f` to its whiskering on both sides. -/
theorem conjugationFunctor_values (D E : C) [ExactPairing D E] {X Y : C} (f : X ⟶ Y) :
    (conjugationFunctor D E).obj X = (D ⊗ X) ⊗ E ∧
      (conjugationFunctor D E).map f = (D ◁ f) ▷ E :=
  ⟨rfl, rfl⟩

/-- Value. The comparison of conjugation contracts the inner `E ⊗ D` by the evaluation, and the
comparison of the unit is the coevaluation. -/
theorem conjugationFunctor_comparisons (D E : C) [ExactPairing D E] (X Y : C) :
    μ (conjugationFunctor D E).toFunctor X Y =
        (α_ (D ⊗ X) E ((D ⊗ Y) ⊗ E)).hom ≫ (D ⊗ X) ◁
          ((α_ E (D ⊗ Y) E).inv ≫ ((α_ E D Y).inv ≫ ε_ D E ▷ Y ≫ (λ_ Y).hom) ▷ E) ≫
            (α_ (D ⊗ X) Y E).inv ≫ (α_ D X Y).hom ▷ E ∧
      ε (conjugationFunctor D E).toFunctor = η_ D E ≫ (ρ_ D).inv ▷ E := by
  refine ⟨?_, ?_⟩
  · change conjugationμ D E X Y = _
    simp only [conjugationμ]
    monoidal
  · change conjugationε D E = _
    simp only [conjugationε]
    monoidal

/-- Example. Conjugation by the unit is monoidally isomorphic to the identity. -/
theorem conjugationFunctor_unit :
    Nonempty (conjugationFunctor (𝟙_ C) (𝟙_ C) ≅ LaxMonoidalFunctor.of (𝟭 C)) := by
  refine ⟨LaxMonoidalFunctor.isoOfComponents (fun X => ρ_ _ ≪≫ λ_ X) (fun f => ?_) ?_
    (fun X Y => ?_)⟩
  · change (𝟙_ C ◁ f) ▷ 𝟙_ C ≫ (ρ_ _ ≪≫ λ_ _).hom = (ρ_ _ ≪≫ λ_ _).hom ≫ f
    simp
  · change conjugationε (𝟙_ C) (𝟙_ C) ≫ (ρ_ _ ≪≫ λ_ _).hom = 𝟙 _
    rw [conjugationε, show η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv from rfl, Iso.trans_hom]
    monoidal
  · change conjugationμ (𝟙_ C) (𝟙_ C) X Y ≫ (ρ_ _ ≪≫ λ_ (X ⊗ Y)).hom =
      ((ρ_ _ ≪≫ λ_ X).hom ⊗ₘ (ρ_ _ ≪≫ λ_ Y).hom) ≫ 𝟙 _
    rw [conjugationμ, show ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom from rfl]
    simp only [Iso.trans_hom]
    monoidal

/-- Property. For an invertible object conjugation is monoidal, not only lax. -/
theorem isIso_conjugationFunctor (D E : C) [ExactPairing D E] [IsIso (η_ D E)]
    [IsIso (ε_ D E)] (X Y : C) :
    IsIso (μ (conjugationFunctor D E).toFunctor X Y) ∧
      IsIso (ε (conjugationFunctor D E).toFunctor) := by
  constructor
  · change IsIso (conjugationμ D E X Y); unfold conjugationμ monoidalComp; infer_instance
  · change IsIso (conjugationε D E); unfold conjugationε monoidalComp; infer_instance

/-- Non-example. When the coevaluation is no isomorphism conjugation is only lax. -/
theorem not_isIso_conjugationFunctor (D E : C) [ExactPairing D E] (h : ¬ IsIso (η_ D E)) :
    ¬ IsIso (ε (conjugationFunctor D E).toFunctor) := fun hi => by
  have hi' : IsIso (η_ D E ≫ (ρ_ D).inv ▷ E) :=
    (conjugationFunctor_comparisons D E (𝟙_ C) (𝟙_ C)).2 ▸ hi
  exact h (IsIso.of_isIso_comp_right (η_ D E) ((ρ_ D).inv ▷ E))

end Conjugation

section Discrete

/-- The three-cycle `(0 1 2)`. -/
abbrev c : Equiv.Perm (Fin 3) := finRotate 3

/-- The exact pairing of a permutation with its inverse. -/
@[instance_reducible]
def pairing (x : Equiv.Perm (Fin 3)) :
    ExactPairing (Discrete.mk x) (Discrete.mk x⁻¹) where
  coevaluation' := Discrete.eqToHom (mul_inv_cancel x).symm
  evaluation' := Discrete.eqToHom (inv_mul_cancel x)
  coevaluation_evaluation' := Subsingleton.elim _ _
  evaluation_coevaluation' := Subsingleton.elim _ _

section Sides

/-- `c` is paired with its inverse. -/
local instance pairingRight : ExactPairing (Discrete.mk c) (Discrete.mk c⁻¹) := pairing c

/-- `c⁻¹` is paired with `c` as well. -/
local instance pairingLeft : ExactPairing (Discrete.mk c⁻¹) (Discrete.mk c) where
  coevaluation' := Discrete.eqToHom (inv_mul_cancel c).symm
  evaluation' := Discrete.eqToHom (mul_inv_cancel c)
  coevaluation_evaluation' := Subsingleton.elim _ _
  evaluation_coevaluation' := Subsingleton.elim _ _

/-- Value. With pairings on both sides it is `c x c⁻¹` and not `c⁻¹ x c` that is the conjugate:
`(0 1)` goes to `(1 2)`, and so conjugation is not the identity either. -/
theorem conjugationFunctor_perm :
    ((conjugationFunctor (Discrete.mk c) (Discrete.mk c⁻¹)).obj
        (Discrete.mk (Equiv.swap 0 1))).as = Equiv.swap 1 2 ∧
      (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by
  decide

end Sides

end Discrete

section Shift

/-- Value. With `x + 1` as the dual of `x` the double duals send `0` to `2` and the quadruple dual
sends it to `4`. -/
theorem duals_shiftPt :
    ShiftPt.num ((doubleRightDual ShiftPt).obj (ShiftPt.of 0)) = 2 ∧
      ShiftPt.num ((doubleLeftDual ShiftPt).obj (ShiftPt.of 0)) = 2 ∧
      ShiftPt.num ((quadrupleDual ShiftPt).obj (ShiftPt.of 0)) = 4 :=
  ⟨rfl, rfl, rfl⟩

/-- Value. Conjugation by a pair of objects with numbers `1` and `2` sends `0` to `3`: it puts
one of them on each side. -/
theorem conjugationFunctor_shiftPt :
    letI := ShiftPt.pairing (ShiftPt.of 1) (ShiftPt.of 2)
    ShiftPt.num ((conjugationFunctor (ShiftPt.of 1) (ShiftPt.of 2)).obj (ShiftPt.of 0)) = 3 :=
  rfl

section Sides

/-- Another choice of left duals: `x + 3` on that side, while `x + 1` stays the right dual. -/
local instance (priority := 3000) leftShiftThree : LeftRigidCategory ShiftPt where
  leftDual x :=
    { leftDual := ShiftPt.of (ShiftPt.num x + 3), exact := ShiftPt.pairing _ _ }

/-- Value. With left duals `x + 3` and right duals `x + 1` the double left dual sends `0` to `6`,
twice to the left, and the double right dual to `2`. -/
theorem duals_shiftPt_sides :
    ShiftPt.num ((doubleLeftDual ShiftPt).obj (ShiftPt.of 0)) = 6 ∧
      ShiftPt.num ((doubleRightDual ShiftPt).obj (ShiftPt.of 0)) = 2 :=
  ⟨rfl, rfl⟩

end Sides

end Shift

section Rep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]

attribute [local instance 2000] RightRigidCategory.rightDual

/-- Value. On the representations of a Hopf algebra `a` acts on the double dual through `S² a`
and on the quadruple dual through `S⁴ a`. -/
theorem doubleRightDual_rep (M : FDRep k A) (a : A) (m : M.V) :
    ((doubleRightDual (FDRep k A)).obj M).ρ a (Module.Dual.eval k M.V m) =
        Module.Dual.eval k M.V (M.ρ (antipode k (antipode k a)) m) ∧
      ((quadrupleDual (FDRep k A)).obj M).ρ a
          (Module.Dual.eval k (Module.Dual k (Module.Dual k M.V)) (Module.Dual.eval k M.V m)) =
        Module.Dual.eval k (Module.Dual k (Module.Dual k M.V))
          (Module.Dual.eval k M.V ((M.ρ ((antipode k)^[4] a)) m)) :=
  ⟨rfl, rfl⟩

/-- Value. The comparison of the double dual of representations sends the evaluations at `x` and
at `y` to the evaluation at `x ⊗ y`. -/
theorem doubleRightDual_rep_comparison (M N : FDRep k A) (x : M.V) (y : N.V) :
    (μ (doubleRightDual (FDRep k A)).toFunctor M N).1
        (Module.Dual.eval k M.V x ⊗ₜ[k] Module.Dual.eval k N.V y) =
      Module.Dual.eval k (M ⊗ N).V (x ⊗ₜ[k] y) := by
  have h : (doubleDualTensorHom M N).1 (Module.Dual.eval k (M ⊗ N).V (x ⊗ₜ[k] y)) =
      Module.Dual.eval k M.V x ⊗ₜ[k] Module.Dual.eval k N.V y := by
    have hinj : Function.Injective
        (rightDualTensorIso (Nᘁ : FDRep k A) (Mᘁ : FDRep k A)).inv.1 := by
      intro a b hab
      have h1 := congrArg (rightDualTensorIso (Nᘁ : FDRep k A) (Mᘁ : FDRep k A)).hom.1 hab
      simpa only [← LinearMap.comp_apply, ← FDRep.comp_val, Iso.inv_hom_id, FDRep.id_val,
        LinearMap.id_apply] using h1
    refine hinj ?_
    rw [← LinearMap.comp_apply, ← FDRep.comp_val, doubleDualTensorHom, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, FDRep.rightAdjointMate_val,
      FDRep.rightDualTensorIso_inv_val, FDRep.rightDualTensorIso_inv_val]
    refine LinearMap.ext fun t => ?_
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul ψ φ =>
      exact (TensorProduct.dualDistrib_apply (R := k) φ ψ x y).trans (mul_comm _ _)
    | add s t hs ht => simp only [map_add, hs, ht]
  refine (congrArg (inv (doubleDualTensorHom M N)).1 h).symm.trans ?_
  exact LinearMap.congr_fun
    (congrArg Subtype.val (IsIso.hom_inv_id (doubleDualTensorHom M N))) _

variable [FiniteDimensional k A]

/-- Value. On the double left dual `S² a` acts as `a` does, so `a` acts through the inverse of
`S²`. -/
theorem doubleLeftDual_rep (M : FDRep k A) (a : A) (m : M.V) :
    letI := (FDRep.rigidCategory (k := k) (A := A)).toLeftRigidCategory
    ((doubleLeftDual (FDRep k A)).obj M).ρ (antipode k (antipode k a))
        (Module.Dual.eval k M.V m) = Module.Dual.eval k M.V (M.ρ a m) := by
  refine LinearMap.ext fun (φ : Module.Dual k M.V) => ?_
  let e := FDRep.antipodeEquiv (k := k) (A := A)
  change φ (M.ρ (e.symm (e.symm (e (e a)))) m) = φ (M.ρ a m)
  rw [e.symm_apply_apply, e.symm_apply_apply]

/-- Value. The comparison of the double left dual of representations sends the evaluations at `x`
and at `y` to the evaluation at `x ⊗ y`, in this order. -/
theorem doubleLeftDual_rep_comparison (M N : FDRep k A) (x : M.V) (y : N.V) :
    letI := (FDRep.rigidCategory (k := k) (A := A)).toLeftRigidCategory
    (μ (doubleLeftDual (FDRep k A)).toFunctor M N).1
        (Module.Dual.eval k M.V x ⊗ₜ[k] Module.Dual.eval k N.V y) =
      Module.Dual.eval k (M ⊗ N).V (x ⊗ₜ[k] y) := by
  let := (FDRep.rigidCategory (k := k) (A := A)).toLeftRigidCategory
  refine LinearMap.ext fun φ : Module.Dual k (M ⊗ N).V => ?_
  have h1 := congrArg
    (fun f : (ᘁ(M ⊗ N) : FDRep k A) ⊗
        ((ᘁ(ᘁM : FDRep k A) : FDRep k A) ⊗ (ᘁ(ᘁN : FDRep k A) : FDRep k A)) ⟶ 𝟙_ (FDRep k A) =>
      f.1 (φ ⊗ₜ[k] (Module.Dual.eval k M.V x ⊗ₜ[k] Module.Dual.eval k N.V y)))
    (doubleLeftDual_comparisons M N).1
  have h2 := congrArg
    (fun f : (M ⊗ N) ⊗ (ᘁ(M ⊗ N) : FDRep k A) ⟶ 𝟙_ (FDRep k A) =>
      f.1 ((x ⊗ₜ[k] y) ⊗ₜ[k] φ))
    (areMates_leftDualTensorIso_hom M N)
  simp only [id_whiskerRight, Category.id_comp] at h2
  have hT : ∀ t : ((ᘁN : FDRep k A) ⊗ (ᘁM : FDRep k A)).V,
      (ε_ ((ᘁ(ᘁM : FDRep k A) : FDRep k A) ⊗ (ᘁ(ᘁN : FDRep k A) : FDRep k A))
          ((ᘁN : FDRep k A) ⊗ (ᘁM : FDRep k A))).1
          (t ⊗ₜ[k] (Module.Dual.eval k M.V x ⊗ₜ[k] Module.Dual.eval k N.V y)) =
        (ε_ ((ᘁN : FDRep k A) ⊗ (ᘁM : FDRep k A)) (M ⊗ N)).1 ((x ⊗ₜ[k] y) ⊗ₜ[k] t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
    | tmul ψ χ =>
      rw [tensor_evaluation, tensor_evaluation]
      dsimp only [monoidalComp, MonoidalCoherence.iso]
      let a : k := (show Module.Dual k M.V from χ) x
      let b : k := (show Module.Dual k N.V from ψ) y
      change (a • Module.Dual.eval k N.V y) ψ = (b • (show Module.Dual k M.V from χ)) x
      exact mul_comm a b
    | add s t hs ht =>
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hs, ht]
  exact h1.trans ((hT _).trans h2)

section LeftUnit

attribute [local instance 2000] LeftRigidCategory.leftDual

/-- Value. The comparison of the unit of the double left dual of representations sends `1` to the
evaluation at `1`, with no scalar. -/
theorem doubleLeftDual_rep_unit :
    letI := (FDRep.rigidCategory (k := k) (A := A)).toLeftRigidCategory
    (ε (doubleLeftDual (FDRep k A)).toFunctor).1 (1 : k) =
      Module.Dual.eval k (𝟙_ (FDRep k A)).V (1 : k) := by
  let := (FDRep.rigidCategory (k := k) (A := A)).toLeftRigidCategory
  refine LinearMap.ext fun φ : Module.Dual k (𝟙_ (FDRep k A)).V => ?_
  have h1 := congrArg
    (fun f : (ᘁ(𝟙_ (FDRep k A)) : FDRep k A) ⊗ 𝟙_ (FDRep k A) ⟶ 𝟙_ (FDRep k A) =>
      f.1 (φ ⊗ₜ[k] (1 : k)))
    (doubleLeftDual_comparisons (𝟙_ (FDRep k A)) (𝟙_ (FDRep k A))).2
  have h2 := congrArg
    (fun f : 𝟙_ (FDRep k A) ⊗ (ᘁ(𝟙_ (FDRep k A)) : FDRep k A) ⟶ 𝟙_ (FDRep k A) =>
      f.1 ((1 : k) ⊗ₜ[k] φ))
    (areMates_leftDualUnitIso_hom (C := FDRep k A))
  simp only [id_whiskerRight, Category.id_comp] at h2
  exact h1.trans ((mul_comm _ _).trans h2)

end LeftUnit

omit [FiniteDimensional k A] in
/-- Value. For representations the comparison of the unit for conjugation is the canonical element
`∑ e_i ⊗ 1 ⊗ e^i`: the coevaluation, with no scalar. -/
theorem conjugationFunctor_rep_unit (D : FDRep k A) :
    (ε (conjugationFunctor D (Dᘁ : FDRep k A)).toFunctor).1 (1 : k) =
      ∑ i, (Module.Basis.ofVectorSpace k D.V i ⊗ₜ[k] (1 : k)) ⊗ₜ[k]
        (Module.Basis.ofVectorSpace k D.V).coord i := by
  rw [(conjugationFunctor_comparisons D (Dᘁ : FDRep k A) D D).2, FDRep.comp_val]
  change TensorProduct.map (ρ_ D).inv.1 LinearMap.id (_root_.coevaluation k D.V 1) = _
  rw [coevaluation_apply_one, map_sum]
  rfl

omit [FiniteDimensional k A] in
/-- Value. For representations the comparison of conjugation pairs the inner covector with the
inner vector and leaves the other factors in their order. -/
theorem conjugationFunctor_rep (D X Y : FDRep k A) (d d' : D.V) (x : X.V) (y : Y.V)
    (φ ψ : Module.Dual k D.V) :
    (μ (conjugationFunctor D (Dᘁ : FDRep k A)).toFunctor X Y).1
        (((d ⊗ₜ[k] x) ⊗ₜ[k] φ) ⊗ₜ[k] ((d' ⊗ₜ[k] y) ⊗ₜ[k] ψ)) =
      φ d' • ((d ⊗ₜ[k] (x ⊗ₜ[k] y)) ⊗ₜ[k] ψ) := by
  rw [(conjugationFunctor_comparisons D (Dᘁ : FDRep k A) X Y).1]
  change ((d ⊗ₜ[k] (x ⊗ₜ[k] (φ d' • y))) ⊗ₜ[k] ψ) = _
  simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']

end Rep

section Taft

variable (ζ : {ζ : ℂ // ζ ^ 2 + ζ + 1 = 0})

/-- Value. In the representations of the Taft algebra of dimension nine `x` acts on the double
right, the quadruple and the double left dual through `ζ x`, `ζ² x` and `ζ² x`. -/
theorem duals_taft (M : FDRep ℂ (Taft ζ)) (v : M.V) :
    letI := (FDRep.rigidCategory (k := ℂ) (A := Taft ζ)).toLeftRigidCategory
    ((doubleRightDual (FDRep ℂ (Taft ζ))).obj M).ρ (Taft.x ζ) (Module.Dual.eval ℂ M.V v) =
        (ζ : ℂ) • Module.Dual.eval ℂ M.V (M.ρ (Taft.x ζ) v) ∧
      ((quadrupleDual (FDRep ℂ (Taft ζ))).obj M).ρ (Taft.x ζ)
          (Module.Dual.eval ℂ _ (Module.Dual.eval ℂ M.V v)) =
        (ζ : ℂ) ^ 2 • Module.Dual.eval ℂ _ (Module.Dual.eval ℂ M.V (M.ρ (Taft.x ζ) v)) ∧
      ((doubleLeftDual (FDRep ℂ (Taft ζ))).obj M).ρ (Taft.x ζ) (Module.Dual.eval ℂ M.V v) =
        (ζ : ℂ) ^ 2 • Module.Dual.eval ℂ M.V (M.ρ (Taft.x ζ) v) := by
  have hS : antipode ℂ (antipode ℂ (Taft.x ζ)) = (ζ : ℂ) • Taft.x ζ := by
    rw [Taft.antipode_antipode_eq, Taft.scaleHom_x]
  have h3 := Hopf.pow_three_eq_one_of_root ζ.2
  refine ⟨?_, ?_, ?_⟩
  · refine (doubleRightDual_rep M (Taft.x ζ) v).1.trans ?_
    rw [hS, map_smul, LinearMap.smul_apply, map_smul]
  · refine (doubleRightDual_rep M (Taft.x ζ) v).2.trans ?_
    rw [show (antipode ℂ)^[4] (Taft.x ζ) = (ζ : ℂ) ^ 2 • Taft.x ζ by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hS, map_smul,
        smul_smul, ← pow_two], map_smul,
      LinearMap.smul_apply, map_smul, map_smul]
  · let := (FDRep.rigidCategory (k := ℂ) (A := Taft ζ)).toLeftRigidCategory
    have h : (ζ : ℂ) • ((doubleLeftDual (FDRep ℂ (Taft ζ))).obj M).ρ (Taft.x ζ)
        (Module.Dual.eval ℂ M.V v) = Module.Dual.eval ℂ M.V (M.ρ (Taft.x ζ) v) := by
      refine Eq.trans ?_ (doubleLeftDual_rep M (Taft.x ζ) v)
      rw [hS, map_smul]
      rfl
    refine Eq.trans ?_ (congrArg (fun w => (ζ : ℂ) ^ 2 • w) h)
    exact ((smul_smul _ _ _).trans
      ((congrArg (· • _) ((pow_succ _ 2).symm.trans h3)).trans (one_smul ℂ _))).symm

/-- Non-example. Where `x` does not act as zero the canonical map to the double or to the
quadruple dual is no morphism and the actions on the two double duals differ; `x` does not act as
zero on the unit of the regular representation. -/
theorem duals_taft_ne (M : FDRep ℂ (Taft ζ)) (v : M.V) (hv : M.ρ (Taft.x ζ) v ≠ 0) :
    letI := (FDRep.rigidCategory (k := ℂ) (A := Taft ζ)).toLeftRigidCategory
    ((doubleRightDual _).obj M).ρ (Taft.x ζ) (Module.Dual.eval ℂ M.V v) ≠
        Module.Dual.eval ℂ M.V (M.ρ (Taft.x ζ) v) ∧
      ((quadrupleDual _).obj M).ρ (Taft.x ζ)
          (Module.Dual.eval ℂ _ (Module.Dual.eval ℂ M.V v)) ≠
        Module.Dual.eval ℂ _ (Module.Dual.eval ℂ M.V (M.ρ (Taft.x ζ) v)) ∧
      ((doubleLeftDual _).obj M).ρ (Taft.x ζ) (Module.Dual.eval ℂ M.V v) ≠
        ((doubleRightDual _).obj M).ρ (Taft.x ζ) (Module.Dual.eval ℂ M.V v) ∧
      (FDRep.regular ℂ (Taft ζ)).ρ (Taft.x ζ) (FDRep.regularEquiv ℂ (Taft ζ) 1) ≠ 0 := by
  have hz : (ζ : ℂ) ≠ 1 ∧ (ζ : ℂ) ^ 2 ≠ 1 ∧ (ζ : ℂ) ^ 2 ≠ (ζ : ℂ) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h1 := ζ.2
      rw [h] at h1
      norm_num at h1
    · have h1 := ζ.2
      rw [h] at h1
      have h2 : (ζ : ℂ) = -2 := by linear_combination h1
      rw [h2] at h
      norm_num at h
    · have h1 := ζ.2
      rw [h] at h1
      have h2 : (ζ : ℂ) = -1 / 2 := by linear_combination h1 / 2
      rw [h2] at h
      norm_num at h
  have he := Module.eval_apply_injective ℂ (V := M.V)
  have he' := Module.eval_apply_injective ℂ (V := Module.Dual ℂ (Module.Dual ℂ M.V))
  have hw : Module.Dual.eval ℂ M.V (M.ρ (Taft.x ζ) v) ≠ 0 := fun h =>
    hv (he (h.trans (map_zero _).symm))
  obtain ⟨h1, h2, h3⟩ := duals_taft ζ M v
  refine ⟨fun h => hz.1 ?_, fun h => hz.2.1 ?_, fun h => hz.2.2 ?_, fun h => ?_⟩
  · exact smul_left_injective ℂ hw ((h1.symm.trans h).trans (one_smul ℂ _).symm)
  · exact smul_left_injective ℂ (fun h0 => hw (he' (h0.trans (map_zero _).symm)))
      ((h2.symm.trans h).trans (one_smul ℂ _).symm)
  · exact smul_left_injective ℂ hw ((h3.symm.trans h).trans h1)
  · rw [FDRep.regular_ρ_apply, mul_one, LinearEquiv.map_eq_zero_iff] at h
    simpa [Taft.x] using congrArg (fun a : Taft ζ => a.c1.c0) h

end Taft

section Inverse

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual

/-- Property. The double left dual followed by the double right dual is monoidally the
identity. -/
theorem doubleLeftDual_comp_doubleRightDual :
    Nonempty (LaxMonoidalFunctor.of
        ((doubleLeftDual C).toFunctor ⋙ (doubleRightDual C).toFunctor) ≅
      LaxMonoidalFunctor.of (𝟭 C)) := by
  let := (doubleRightDualCore C).toMonoidal
  let := (doubleLeftDualCore C).toMonoidal
  let L := doubleLeftDualFunctor C
  let R := doubleDualFunctor C
  obtain ⟨c, hc, ht⟩ := FurtherTheory.exists_doubleLeftDual_doubleDual (C := C)
    (fun X Y => μ L X Y) fun X Y => areMates_doubleLeftDualTensorIso_hom X Y
  let f : L ⋙ R ≅ 𝟭 C := NatIso.ofComponents c fun g => hc g
  have hμ : ∀ X Y : C, μ (L ⋙ R) X Y ≫ f.hom.app (X ⊗ Y) =
      (f.hom.app X ⊗ₘ f.hom.app Y) ≫ μ (𝟭 C) X Y := fun X Y => by
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact ((Category.assoc _ _ _).trans (congrArg (μ R _ _ ≫ ·) (ht X Y))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (doubleRightDual_comparisons (L.obj X) (L.obj Y)).1).trans (Category.id_comp _)))
  exact ⟨@LaxMonoidalFunctor.isoMk _ _ _ _ _ _
    (.of ((doubleLeftDual C).toFunctor ⋙ (doubleRightDual C).toFunctor)) (.of (𝟭 C)) f
    ⟨unit_comp_app_eq_of_tensor f (hμ _ _), hμ⟩⟩

end Inverse

/-- Example. In the pointed category of `ℤ/2`, whose two objects are not isomorphic, with the
pivotal structure of the sign character, the double and the quadruple dual are monoidally the
identity. -/
theorem duals_signPoints :
    Nonempty (LaxMonoidalFunctor.of (𝟭 SignPoints) ≅ doubleRightDual SignPoints) ∧
      Nonempty (LaxMonoidalFunctor.of (𝟭 SignPoints) ≅ quadrupleDual SignPoints) ∧
      IsEmpty ((SignedPointed.obj 0 : SignPoints) ≅ SignedPointed.obj 1) :=
  ⟨doubleRightDual_pivotal, quadrupleDual_pivotal,
    ⟨fun e => zero_ne_one (SignedPointed.deg_eq_of_iso e)⟩⟩

section Involutive

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]

attribute [local instance 2000] RightRigidCategory.rightDual

/-- Example. Where `S² = id` the canonical maps `V → V**`, `v ↦ (φ ↦ φ v)`, are a monoidal
natural isomorphism from the identity to the double dual. -/
theorem doubleRightDual_eval (hS : ∀ a : A, antipode k (antipode k a) = a) :
    ∃ e : LaxMonoidalFunctor.of (𝟭 (FDRep k A)) ≅ doubleRightDual (FDRep k A),
      ∀ (M : FDRep k A) (m : M.V), (e.hom.hom.app M).1 m = Module.Dual.eval k M.V m := by
  let T := doubleDualFunctor (FDRep k A)
  let _ : T.Monoidal := (doubleRightDualCore (FDRep k A)).toMonoidal
  have hρ : ∀ (M : FDRep k A) (a : A) (m : M.V), (T.obj M).ρ a (Module.Dual.eval k M.V m) =
      Module.Dual.eval k M.V (M.ρ a m) := fun M a m => by
    refine (doubleRightDual_rep M a m).1.trans ?_
    rw [hS]
  let c : ∀ M : FDRep k A, M ≅ T.obj M := fun M =>
    { hom := ⟨Module.Dual.eval k M.V,
        FDRep.mem_intertwiners fun a => LinearMap.ext fun m => (hρ M a m).symm⟩
      inv := ⟨(Module.evalEquiv k M.V).symm.toLinearMap,
        FDRep.mem_intertwiners fun a => LinearMap.ext fun F => by
          obtain ⟨m, rfl⟩ := (Module.evalEquiv k M.V).surjective F
          exact ((congrArg (Module.evalEquiv k M.V).symm (hρ M a m)).trans
            ((Module.evalEquiv k M.V).symm_apply_apply _)).trans
              (congrArg (M.ρ a) ((Module.evalEquiv k M.V).symm_apply_apply m)).symm⟩
      hom_inv_id := FDRep.hom_ext (LinearMap.ext fun m =>
        (Module.evalEquiv k M.V).symm_apply_apply m)
      inv_hom_id := FDRep.hom_ext (LinearMap.ext fun F =>
        (Module.evalEquiv k M.V).apply_symm_apply F) }
  let f : 𝟭 (FDRep k A) ≅ T :=
    NatIso.ofComponents c fun {M N} g => FDRep.hom_ext (LinearMap.ext fun m => by
      change Module.Dual.eval k N.V (g.1 m) =
        ((gᘁ)ᘁ : ((Mᘁ : FDRep k A)ᘁ : FDRep k A) ⟶ _).1 (Module.Dual.eval k M.V m)
      rw [FDRep.rightAdjointMate_val, FDRep.rightAdjointMate_val]
      rfl)
  have hμ : ∀ M N : FDRep k A, μ (𝟭 (FDRep k A)) M N ≫ f.hom.app (M ⊗ N) =
      (f.hom.app M ⊗ₘ f.hom.app N) ≫ μ T M N := fun M N =>
    FDRep.hom_ext (TensorProduct.ext' fun x y =>
      (doubleRightDual_rep_comparison M N x y).symm)
  exact ⟨@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ (.of (𝟭 (FDRep k A)))
    (doubleRightDual (FDRep k A)) f ⟨unit_comp_app_eq_of_tensor f (hμ _ _), hμ⟩, fun _ _ => rfl⟩

/-- Value. The comparison of the unit for representations sends `1` to the evaluation at `1`. -/
theorem doubleRightDual_rep_unit :
    (ε (doubleRightDual (FDRep k A)).toFunctor).1 (1 : k) =
      Module.Dual.eval k (𝟙_ (FDRep k A)).V (1 : k) := by
  let u := unitIsoRightDual (C := FDRep k A)
  have hu : ∀ c x : k, (show Module.Dual k k from u.hom.1 c) x = c * x := fun c x => by
    have h := congrArg (fun t : 𝟙_ (FDRep k A) ⊗ 𝟙_ (FDRep k A) ⟶ 𝟙_ (FDRep k A) =>
      t.1 (c ⊗ₜ[k] x)) (unitIsoRightDual_hom_whiskerRight_evaluation (C := FDRep k A))
    exact h.trans (mul_comm _ _)
  let d := doubleDualUnitIso (FDRep k A)
  have hd : d.hom.1 (Module.Dual.eval k (𝟙_ (FDRep k A)).V (1 : k)) = (1 : k) := by
    have h : ((u.hom)ᘁ).1 (Module.Dual.eval k (𝟙_ (FDRep k A)).V (1 : k)) = u.hom.1 (1 : k) := by
      rw [FDRep.rightAdjointMate_val]
      exact LinearMap.ext fun c => (hu c 1).trans ((mul_comm c 1).trans (hu 1 c).symm)
    exact (congrArg u.inv.1 h).trans (LinearMap.congr_fun (congrArg Subtype.val u.hom_inv_id) 1)
  exact (congrArg d.inv.1 hd).symm.trans
    (LinearMap.congr_fun (congrArg Subtype.val d.hom_inv_id) _)

variable [FiniteDimensional k A]

/-- Example. Where `S² = id` the canonical maps are also a monoidal natural isomorphism from the
identity to the double left dual. -/
theorem doubleLeftDual_eval (hS : ∀ a : A, antipode k (antipode k a) = a) :
    letI := (FDRep.rigidCategory (k := k) (A := A)).toLeftRigidCategory
    ∃ e : LaxMonoidalFunctor.of (𝟭 (FDRep k A)) ≅ doubleLeftDual (FDRep k A),
      ∀ (M : FDRep k A) (m : M.V), (e.hom.hom.app M).1 m = Module.Dual.eval k M.V m := by
  let := (FDRep.rigidCategory (k := k) (A := A)).toLeftRigidCategory
  let T := doubleLeftDualFunctor (FDRep k A)
  let _ : T.Monoidal := (doubleLeftDualCore (FDRep k A)).toMonoidal
  have hρ : ∀ (M : FDRep k A) (a : A) (m : M.V), (T.obj M).ρ a (Module.Dual.eval k M.V m) =
      Module.Dual.eval k M.V (M.ρ a m) := fun M a m => by
    refine Eq.trans ?_ (doubleLeftDual_rep M a m)
    rw [hS]
    rfl
  let c : ∀ M : FDRep k A, M ≅ T.obj M := fun M =>
    { hom := ⟨Module.Dual.eval k M.V,
        FDRep.mem_intertwiners fun a => LinearMap.ext fun m => (hρ M a m).symm⟩
      inv := ⟨(Module.evalEquiv k M.V).symm.toLinearMap,
        FDRep.mem_intertwiners fun a => LinearMap.ext fun F => by
          obtain ⟨m, rfl⟩ := (Module.evalEquiv k M.V).surjective F
          exact ((congrArg (Module.evalEquiv k M.V).symm (hρ M a m)).trans
            ((Module.evalEquiv k M.V).symm_apply_apply _)).trans
              (congrArg (M.ρ a) ((Module.evalEquiv k M.V).symm_apply_apply m)).symm⟩
      hom_inv_id := FDRep.hom_ext (LinearMap.ext fun m =>
        (Module.evalEquiv k M.V).symm_apply_apply m)
      inv_hom_id := FDRep.hom_ext (LinearMap.ext fun F =>
        (Module.evalEquiv k M.V).apply_symm_apply F) }
  let f : 𝟭 (FDRep k A) ≅ T :=
    NatIso.ofComponents c fun {M N} g => FDRep.hom_ext (LinearMap.ext fun m => by
      refine LinearMap.ext fun φ => ?_
      have h₁ := congrArg (fun t : M ⊗ (ᘁN : FDRep k A) ⟶ 𝟙_ (FDRep k A) => t.1 (m ⊗ₜ[k] φ))
        (leftAdjointMate_comp_evaluation g)
      have h₂ := congrArg (fun t : (ᘁN : FDRep k A) ⊗ (ᘁ(ᘁM : FDRep k A) : FDRep k A) ⟶
        𝟙_ (FDRep k A) => t.1 (φ ⊗ₜ[k] Module.Dual.eval k M.V m))
        (leftAdjointMate_comp_evaluation (ᘁg))
      exact h₁.symm.trans h₂.symm)
  have hμ : ∀ M N : FDRep k A, μ (𝟭 (FDRep k A)) M N ≫ f.hom.app (M ⊗ N) =
      (f.hom.app M ⊗ₘ f.hom.app N) ≫ μ T M N := fun M N =>
    FDRep.hom_ext (TensorProduct.ext' fun x y =>
      (doubleLeftDual_rep_comparison M N x y).symm)
  exact ⟨@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ (.of (𝟭 (FDRep k A)))
    (doubleLeftDual (FDRep k A)) f ⟨unit_comp_app_eq_of_tensor f (hμ _ _), hμ⟩, fun _ _ => rfl⟩

end Involutive

section Groups

variable (k : Type) [Field k] (G : Type) [Group G] [Fintype G] [DecidableEq G]

attribute [local instance 2000] RightRigidCategory.rightDual

/-- Example. `Vec`, `Rep G` and `Vec_G`, as representations of `k`, of `k[G]` and of the functions
on `G`, have the canonical pivotal structure `V → V**`. -/
theorem doubleRightDual_groups :
    (∃ e : LaxMonoidalFunctor.of (𝟭 (FDRep k k)) ≅ doubleRightDual (FDRep k k),
      ∀ (M : FDRep k k) (m : M.V), (e.hom.hom.app M).1 m = Module.Dual.eval k M.V m) ∧
    (∃ e : LaxMonoidalFunctor.of (𝟭 (FDRep k (MonoidAlgebra k G))) ≅
        doubleRightDual (FDRep k (MonoidAlgebra k G)),
      ∀ (M : FDRep k (MonoidAlgebra k G)) (m : M.V),
        (e.hom.hom.app M).1 m = Module.Dual.eval k M.V m) ∧
    (letI := Hadic.FunctionMonoid.hopfAlgebra k G
      ∃ e : LaxMonoidalFunctor.of (𝟭 (FDRep k (G → k))) ≅ doubleRightDual (FDRep k (G → k)),
        ∀ (M : FDRep k (G → k)) (m : M.V), (e.hom.hom.app M).1 m = Module.Dual.eval k M.V m) := by
  refine ⟨doubleRightDual_eval fun _ => rfl,
    doubleRightDual_eval Hopf.monoidAlgebra_antipode_antipode, ?_⟩
  let := Hadic.FunctionMonoid.hopfAlgebra k G
  refine doubleRightDual_eval fun f => funext fun x => ?_
  change f x⁻¹⁻¹ = f x
  rw [inv_inv]

end Groups

section Algebras

open scoped MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual

open FurtherTheory.DualBimodule in
/-- Property (Lemma 2.4.13). The double right dual `B**` of an algebra object `B` is one, the dual
`M*` of an `A`-`B`-bimodule `M` is a `B**`-`A`-bimodule, its actions being the transposes of the
duals of those of `M`, and `M ↦ M*` is an equivalence of the two categories. -/
theorem doubleRightDual_bimodules (A B : Mon C) :
    ∃ F : (Bimod A B)ᵒᵖ ⥤ Bimod ((doubleRightDual C).toFunctor.mapMon.obj B) A,
      F.IsEquivalence ∧ ∀ M : Bimod A B, ∃ e : (F.obj (op M)).X ≅ (M.Xᘁ : C),
        (F.obj (op M)).actLeft ≫ e.hom = _ ◁ e.hom ≫
            (tensorLeftHomEquiv _ (B.Xᘁ : C) ((B.Xᘁ : C)ᘁ : C) _).symm
              (rightAdjointMate M.actRight ≫ (rightDualTensorIso M.X B.X).hom) ∧
          (F.obj (op M)).actRight ≫ e.hom = e.hom ▷ A.X ≫
            (tensorRightHomEquiv _ A.X (A.Xᘁ : C) _).symm
              (rightAdjointMate M.actLeft ≫ (rightDualTensorIso A.X M.X).hom) := by
  let B'' := (doubleRightDual C).toFunctor.mapMon.obj B
  let _ : ExactPairing (B.Xᘁ : C) B''.X := HasRightDual.exact (X := (B.Xᘁ : C))
  have hB : IsDoubleDual B B'' (B.Xᘁ : C) :=
    ⟨FurtherTheory.exists_mul_mates B, FurtherTheory.exists_one_mates B⟩
  refine ⟨dual (A.Xᘁ : C) (B.Xᘁ : C) hB, isEquivalence_dual hB, fun M => ⟨Iso.refl _, ?_, ?_⟩⟩
  · have h : mateEquiv (M.X ⊗ B.X) ((B.Xᘁ : C) ⊗ (M.Xᘁ : C)) M.X (M.Xᘁ : C) M.actRight =
        rightAdjointMate M.actRight ≫ (rightDualTensorIso M.X B.X).hom :=
      (areMates_mateEquiv M.actRight).ext_right
        ((areMates_rightDualIso_hom _ _).comp (areMates_rightAdjointMate M.actRight))
        (Category.id_comp _).symm
    refine (Category.comp_id _).trans (Eq.trans ?_ ((congrArg (· ≫ _)
      (MonoidalCategory.whiskerLeft_id B''.X (M.Xᘁ : C))).trans (Category.id_comp _)).symm)
    exact congrArg (tensorLeftHomEquiv _ _ _ _).symm h
  · have h : mateEquiv (A.X ⊗ M.X) ((M.Xᘁ : C) ⊗ (A.Xᘁ : C)) M.X (M.Xᘁ : C) M.actLeft =
        rightAdjointMate M.actLeft ≫ (rightDualTensorIso A.X M.X).hom :=
      (areMates_mateEquiv M.actLeft).ext_right
        ((areMates_rightDualIso_hom _ _).comp (areMates_rightAdjointMate M.actLeft))
        (Category.id_comp _).symm
    refine (Category.comp_id _).trans (Eq.trans ?_ ((congrArg (· ≫ _)
      (id_whiskerRight (M.Xᘁ : C) A.X)).trans (Category.id_comp _)).symm)
    exact congrArg (tensorRightHomEquiv _ _ _ _).symm h

open FurtherTheory.DualBimodule in
/-- Property (Lemma 2.4.13). The double left dual `**A` of an algebra object `A` is one, the dual
`*M` of an `A`-`B`-bimodule `M` is a `B`-`**A`-bimodule, its actions being the mates of those of
`M` transposed, and `M ↦ *M` is an equivalence of the two categories, acting on morphisms by the
mate. -/
theorem doubleLeftDual_bimodules (A B : Mon C) :
    ∃ F : (Bimod A B)ᵒᵖ ⥤ Bimod B ((doubleLeftDual C).toFunctor.mapMon.obj A),
      F.IsEquivalence ∧ ∃ e : ∀ M : Bimod A B, (F.obj (op M)).X ≅ (ᘁM.X : C),
        (∀ {M N : Bimod A B} (f : M ⟶ N),
          (F.map f.op).hom ≫ (e M).hom = (e N).hom ≫ (ᘁf.hom)) ∧
        ∀ M : Bimod A B,
          AreMates (X₁ := B.X ⊗ (ᘁM.X : C)) (Y₁ := M.X ⊗ (B.Xᘁ : C))
              (B.X ◁ (e M).inv ≫ (F.obj (op M)).actLeft ≫ (e M).hom)
              (tensorRightHomEquiv M.X B.X (B.Xᘁ : C) M.X M.actRight) ∧
            AreMates (X₁ := (ᘁM.X : C) ⊗ (ᘁ(ᘁA.X : C) : C)) (Y₁ := (ᘁA.X : C) ⊗ M.X)
              ((e M).inv ▷ (ᘁ(ᘁA.X : C) : C) ≫ (F.obj (op M)).actRight ≫ (e M).hom)
              (tensorLeftHomEquiv M.X (ᘁA.X : C) A.X M.X M.actLeft) := by
  let A₂ := (doubleLeftDual C).toFunctor.mapMon.obj A
  let _ : ExactPairing A₂.X (ᘁA.X : C) := HasLeftDual.exact (Y := (ᘁA.X : C))
  have hA : IsDoubleDual A₂ A (ᘁA.X : C) := by
    refine ⟨⟨(ᘁμ[A.X]) ≫ (leftDualTensorIso A.X A.X).hom, ?_, ?_⟩,
      ⟨(ᘁη[A.X]) ≫ (leftDualUnitIso C).hom, ?_, ?_⟩⟩
    · exact (areMates_doubleLeftDualTensorIso_hom A.X A.X).comp
        (areMates_leftAdjointMate (ᘁμ[A.X]))
    · simpa using (areMates_leftAdjointMate μ[A.X]).comp (areMates_leftDualTensorIso_hom A.X A.X)
    · exact areMates_doubleLeftDualUnitIso_hom.comp (areMates_leftAdjointMate (ᘁη[A.X]))
    · simpa using (areMates_leftAdjointMate η[A.X]).comp areMates_leftDualUnitIso_hom
  refine ⟨undual (B.Xᘁ : C) (ᘁA.X : C) hA, isEquivalence_undual hA, fun M => Iso.refl _,
    fun f => (Category.comp_id _).trans (Category.id_comp _).symm, fun M => ⟨?_, ?_⟩⟩
  · have h := areMates_mateEquiv_symm (X₁ := B.X ⊗ (ᘁM.X : C)) (X₂ := (ᘁM.X : C))
      (tensorRightHomEquiv M.X B.X (B.Xᘁ : C) M.X M.actRight)
    simpa [undual, undualBimod] using h
  · have h := areMates_mateEquiv_symm (X₁ := (ᘁM.X : C) ⊗ (ᘁ(ᘁA.X : C) : C)) (X₂ := (ᘁM.X : C))
      (tensorLeftHomEquiv M.X (ᘁA.X : C) A.X M.X M.actLeft)
    change AreMates (𝟙 (ᘁM.X : C) ▷ _ ≫ _ ≫ 𝟙 (ᘁM.X : C)) _
    rw [id_whiskerRight, Category.id_comp]
    exact (congrArg (AreMates · _) (Category.comp_id _)).mpr h

end Algebras

section Pointed

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual

/-- For pairings with evaluations of scalar one, mates have the same scalar. -/
theorem scalar_eq_of_areMates {X₁ Y₁ X₂ Y₂ : Pointed b} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]
    {f : X₁ ⟶ X₂} {g : Y₂ ⟶ Y₁} (h : AreMates f g) (h₁ : Pointed.scalar (ε_ X₁ Y₁) = 1)
    (h₂ : Pointed.scalar (ε_ X₂ Y₂) = 1) : Pointed.scalar f = Pointed.scalar g := by
  have e := congrArg Pointed.scalar h
  rwa [Pointed.scalar_comp, Pointed.scalar_comp, Pointed.scalar_whiskerLeft,
    Pointed.scalar_whiskerRight, h₁, h₂, mul_one, mul_one] at e

/-- Value. In the pointed category of a bicharacter, whatever its braiding scalars, the comparisons
of the double right dual have scalar one: neither a sign nor a double braiding occurs. -/
theorem doubleRightDual_pointed (x y : Pointed b) :
    Pointed.scalar (μ (doubleRightDual (Pointed b)).toFunctor x y) = 1 ∧
      Pointed.scalar (ε (doubleRightDual (Pointed b)).toFunctor) = 1 := by
  refine ⟨?_, ?_⟩
  · have h := congrArg Pointed.scalar
      (asIso (doubleDualTensorHom x y)).inv_hom_id
    rwa [Pointed.scalar_comp, asIso_hom, Pointed.scalar_doubleDualTensorHom, mul_one,
      Pointed.scalar_id] at h
  · have hu : Pointed.scalar (unitIsoRightDual (C := Pointed b)).hom = 1 :=
      ((scalar_eq_of_areMates (areMates_rightDualIso_hom exactPairingUnit
        (@HasRightDual.exact _ _ _ (𝟙_ (Pointed b)) (RightRigidCategory.rightDual _)))
          rfl rfl).symm).trans (Pointed.scalar_id _)
    have hu' : Pointed.scalar (unitIsoRightDual (C := Pointed b)).inv = 1 := by
      have h := congrArg Pointed.scalar (unitIsoRightDual (C := Pointed b)).hom_inv_id
      rwa [Pointed.scalar_comp, hu, one_mul, Pointed.scalar_id] at h
    change Pointed.scalar ((unitIsoRightDual (C := Pointed b)).hom ≫
      (unitIsoRightDual (C := Pointed b)).invᘁ) = 1
    rw [Pointed.scalar_comp, Pointed.scalar_rightAdjointMate, hu, hu', mul_one]

/-- Value. In the pointed category the comparisons of the double left dual have scalar one. -/
theorem doubleLeftDual_pointed (x y : Pointed b) :
    letI := (Pointed.rigidCategory (b := b)).toLeftRigidCategory
    Pointed.scalar (μ (doubleLeftDual (Pointed b)).toFunctor x y) = 1 ∧
      Pointed.scalar (ε (doubleLeftDual (Pointed b)).toFunctor) = 1 := by
  let := (Pointed.rigidCategory (b := b)).toLeftRigidCategory
  refine ⟨?_, ?_⟩
  · have e₁ : Pointed.scalar (leftDualTensorIso x y).hom = 1 :=
      (scalar_eq_of_areMates (areMates_leftDualTensorIso_hom x y) rfl
        (by simp [ExactPairing.tensor_evaluation, monoidalComp])).trans (Pointed.scalar_id _)
    exact (scalar_eq_of_areMates (areMates_doubleLeftDualTensorIso_hom x y)
      (by simp [ExactPairing.tensor_evaluation, monoidalComp]) rfl).trans e₁
  · have e₁ : Pointed.scalar (leftDualUnitIso (Pointed b)).hom = 1 :=
      (scalar_eq_of_areMates areMates_leftDualUnitIso_hom rfl rfl).trans (Pointed.scalar_id _)
    exact (scalar_eq_of_areMates areMates_doubleLeftDualUnitIso_hom rfl rfl).trans e₁

/-- Value. In the pointed category the comparisons of conjugation by an object have scalar one:
the unit comparison is the coevaluation, not minus it. -/
theorem conjugationFunctor_pointed (d x y : Pointed b) :
    Pointed.scalar (μ (conjugationFunctor d (dᘁ : Pointed b)).toFunctor x y) = 1 ∧
      Pointed.scalar (ε (conjugationFunctor d (dᘁ : Pointed b)).toFunctor) = 1 := by
  obtain ⟨h1, h2⟩ := conjugationFunctor_comparisons d (dᘁ : Pointed b) x y
  let p : Pointed b := (dᘁ : Pointed b)
  have e₁ : Pointed.scalar ((α_ (d ⊗ x) p ((d ⊗ y) ⊗ p)).hom ≫
      (d ⊗ x) ◁ ((α_ p (d ⊗ y) p).inv ≫ ((α_ p d y).inv ≫ ε_ d (dᘁ : Pointed b) ▷ y ≫
        (λ_ y).hom) ▷ p) ≫ (α_ (d ⊗ x) y p).inv ≫ (α_ d x y).hom ▷ p) = 1 := by simp [p]
  have e₂ : Pointed.scalar (η_ d (dᘁ : Pointed b) ≫ (ρ_ d).inv ▷ (dᘁ : Pointed b)) = 1 := by simp
  exact ⟨(congrArg Pointed.scalar h1).trans e₁, (congrArg Pointed.scalar h2).trans e₂⟩

attribute [local instance 3000] Pointed.rigidCategory in
/-- Value. For the bicharacter `2 ^ (x y)` on `ℤ/3` over `ℤ/7` the comparisons of the unit for
both double duals and for conjugation by the object `1` have scalar `1`, which is not `-1`. -/
theorem units_bicharThree :
    Pointed.scalar (ε (doubleRightDual (Pointed Pointed.bicharThree)).toFunctor) = 1 ∧
      Pointed.scalar (ε (doubleLeftDual (Pointed Pointed.bicharThree)).toFunctor) = 1 ∧
      Pointed.scalar (ε (conjugationFunctor (C := Pointed Pointed.bicharThree) ⟨1⟩
        ((⟨1⟩ : Pointed Pointed.bicharThree)ᘁ)).toFunctor) = 1 :=
  ⟨rfl, rfl, rfl⟩

end Pointed

section Equivalences

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual

/-- Property. In a rigid category both double duals are equivalences of categories. -/
theorem doubleDuals_isEquivalence [RigidCategory C] :
    (doubleRightDual C).toFunctor.IsEquivalence ∧ (doubleLeftDual C).toFunctor.IsEquivalence := by
  have hR : (doubleDualFunctor C).IsEquivalence :=
    doubleDualFunctor_isEquivalence (C := C) fun _ => ⟨inferInstance⟩
  obtain ⟨e⟩ := doubleLeftDual_comp_doubleRightDual (C := C)
  let c : doubleLeftDualFunctor C ⋙ doubleDualFunctor C ≅ 𝟭 C :=
    { hom := e.hom.hom
      inv := e.inv.hom
      hom_inv_id := congrArg LaxMonoidalFunctor.Hom.hom e.hom_inv_id
      inv_hom_id := congrArg LaxMonoidalFunctor.Hom.hom e.inv_hom_id }
  have : (doubleLeftDualFunctor C ⋙ doubleDualFunctor C).IsEquivalence :=
    Functor.isEquivalence_of_iso c.symm
  exact ⟨hR, Functor.isEquivalence_of_comp_right (doubleLeftDualFunctor C) (doubleDualFunctor C)⟩

end Equivalences

section Modules

open scoped MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual

open FurtherTheory.DualBimodule in
/-- Property (Corollary 2.4.14). `L ↦ L*` is an equivalence from the opposite of the right
`A`-modules to the left `A**`-modules, and it is one of module categories: the dual of the
`A`-module `X ⊗ L` is the `A**`-module `L* ⊗ X*`. -/
theorem doubleRightDual_modules (A : Mon C) :
    (∃ F : (Bimod (Mon.trivial C) A)ᵒᵖ ⥤
          Bimod ((doubleRightDual C).toFunctor.mapMon.obj A) (Mon.trivial C),
      F.IsEquivalence ∧ ∀ L : Bimod (Mon.trivial C) A, ∃ e : (F.obj (op L)).X ≅ (L.Xᘁ : C),
        (F.obj (op L)).actLeft ≫ e.hom = _ ◁ e.hom ≫
          (tensorLeftHomEquiv _ (A.Xᘁ : C) ((A.Xᘁ : C)ᘁ : C) _).symm
            (rightAdjointMate L.actRight ≫ (rightDualTensorIso L.X A.X).hom)) ∧
      ∀ (L : Bimod (Mon.trivial C) A) (X : C),
        (tensorLeftHomEquiv _ (A.Xᘁ : C) ((A.Xᘁ : C)ᘁ : C) _).symm
            (rightAdjointMate ((α_ X L.X A.X).hom ≫ X ◁ L.actRight) ≫
              (rightDualTensorIso (X ⊗ L.X) A.X).hom) ≫ (rightDualTensorIso X L.X).hom =
          ((A.Xᘁ : C)ᘁ : C) ◁ (rightDualTensorIso X L.X).hom ≫ (α_ _ _ _).inv ≫
            (tensorLeftHomEquiv _ (A.Xᘁ : C) ((A.Xᘁ : C)ᘁ : C) _).symm
              (rightAdjointMate L.actRight ≫ (rightDualTensorIso L.X A.X).hom) ▷ (Xᘁ : C) := by
  refine ⟨?_, fun L X => ?_⟩
  · obtain ⟨F, hF, h⟩ := doubleRightDual_bimodules (Mon.trivial C) A
    exact ⟨F, hF, fun L => (h L).imp fun _ he => he.1⟩
  let A'' := (doubleRightDual C).toFunctor.mapMon.obj A
  let _ : ExactPairing (A.Xᘁ : C) A''.X := HasRightDual.exact (X := (A.Xᘁ : C))
  have hm : ∀ (N : C) (r : N ⊗ A.X ⟶ N),
      mateEquiv (N ⊗ A.X) ((A.Xᘁ : C) ⊗ (Nᘁ : C)) N (Nᘁ : C) r =
        rightAdjointMate r ≫ (rightDualTensorIso N A.X).hom := fun N r =>
    (areMates_mateEquiv r).ext_right
      ((areMates_rightDualIso_hom _ _).comp (areMates_rightAdjointMate r)) (Category.id_comp _).symm
  let r := (α_ X L.X A.X).hom ≫ X ◁ L.actRight
  have ht : AreMates (X₁ := X ⊗ L.X) (Y₁ := (L.Xᘁ : C) ⊗ (Xᘁ : C)) (X₂ := X ⊗ L.X)
      (Y₂ := ((X ⊗ L.X)ᘁ : C)) (𝟙 (X ⊗ L.X)) (rightDualTensorIso X L.X).hom :=
    areMates_rightDualIso_hom _ _
  have h := (hom_right_iff (B' := (A.Xᘁ : C)) (B'' := A'') ht (r₁ := r) (r₂ := r)).1
    ((Category.comp_id _).trans
      ((congrArg (· ≫ _) (id_whiskerRight _ A.X)).trans (Category.id_comp _)).symm)
  rw [leftOnDual_whiskerLeft, leftOnDual, leftOnDual, hm, hm] at h
  exact h

end Modules

end TensorCat.QuadrupleDualSanity
