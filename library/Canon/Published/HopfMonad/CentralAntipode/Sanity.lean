/-
Tests for the antipodes of the central Hopf monad.
-/
import Canon.Lemmas.CategoryTheory.CentralMonad.GroupAlgebraExample
import Canon.Published.HopfMonad.CentralAntipode

/-!
# Tests for the antipodes of the central Hopf monad

* They satisfy the axioms of a left and of a right antipode, and are the only ones.
* For the representations of the group of order two they tell the dual of the unit object, with the
  generator of the group as half-braiding, from the dual of the trivial module.
-/

noncomputable section

namespace Published.HopfMonad.CentralAntipodeSanity

open CategoryTheory MonoidalCategory

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {Z : Centralizer C}
  (s : Z.Structure)

/-- Morphisms from `Z(V)` are determined by the universal natural transformation. -/
theorem hom_ext_universalMap {V W : C} {f g : Z.functor.obj V ⟶ W}
    (h : ∀ Y, universalMap Z V Y ≫ Y ◁ f = universalMap Z V Y ≫ Y ◁ g) : f = g :=
  (Z.conjCoend V).hom_ext₀ _ _ fun Y => by
    have h' := h Y
    rwa [universalMap_eq] at h'

/-- Property. Every left antipode of the central Hopf monad is the given family. -/
theorem leftAntipode_unique (t : s.toMonad.LeftAntipode) : t.app = leftAntipode Z := by
  funext X
  exact hom_ext_universalMap fun Y => (universalMap_leftAntipode s t X Y).trans
    (universalMap_universalLift Z _ (leftTranspose_universalMap_naturality Z X) Y).symm

/-- Property. Every right antipode of the central Hopf monad is the given family. -/
theorem rightAntipode_unique (t : s.toMonad.RightAntipode) : t.app = rightAntipode Z := by
  funext X
  exact hom_ext_universalMap fun Y => (universalMap_rightAntipode s t X Y).trans
    (universalMap_universalLift Z _ (rightTranspose_universalMap_naturality Z X) Y).symm

/-- Property. The given family is a left antipode of the central Hopf monad. -/
theorem exists_leftAntipode : ∃ t : s.toMonad.LeftAntipode, t.app = leftAntipode Z := by
  have := isHopfMonad_toMonad s
  obtain ⟨t⟩ := Monad.nonempty_leftAntipode (T := s.toMonad) Monad.IsHopfMonad.isIso_leftFusion
  exact ⟨t, leftAntipode_unique s t⟩

/-- Property. The given family is a right antipode of the central Hopf monad. -/
theorem exists_rightAntipode : ∃ t : s.toMonad.RightAntipode, t.app = rightAntipode Z := by
  have := isHopfMonad_toMonad s
  obtain ⟨t⟩ := Monad.nonempty_rightAntipode (T := s.toMonad) Monad.IsHopfMonad.isIso_rightFusion
  exact ⟨t, rightAntipode_unique s t⟩

/-- Property. With the left antipode, the action of `Z` on the dual of an object of the centre has
the dual of the half-braiding as its family. -/
theorem leftAntipode_dual (M : Center C) (Y : C) :
    universalMap Z (M.1ᘁ : C) Y ≫
        Y ◁ (Z.functor.map (rightAdjointMate (Z.centerAction M)) ≫ leftAntipode Z M.1) =
      leftTranspose (M.2.β (ᘁY : C)).hom := by
  obtain ⟨t, ht⟩ := exists_leftAntipode Z.centralStructure
  rw [← ht, ← u_centerAction Z M, ← universalMap_eq]
  exact universalMap_dualAction Z.centralStructure t ((centerToModules Z.centralStructure).obj M) Y

/-- Property. With the right antipode, the action of `Z` on the dual of an object of the centre has
the dual of the half-braiding as its family. -/
theorem rightAntipode_dual (M : Center C) (Y : C) :
    universalMap Z (ᘁM.1 : C) Y ≫
        Y ◁ (Z.functor.map (leftAdjointMate (Z.centerAction M)) ≫ rightAntipode Z M.1) =
      rightTranspose (M.2.β (Yᘁ : C)).hom := by
  obtain ⟨t, ht⟩ := exists_rightAntipode Z.centralStructure
  rw [← ht, ← u_centerAction Z M, ← universalMap_eq]
  exact universalMap_rightDualAction Z.centralStructure t
    ((centerToModules Z.centralStructure).obj M) Y

omit [RigidCategory C] in
/-- Half-braidings that agree at an object agree at an isomorphic one. -/
theorem halfBraiding_eq_of_iso {V X Y : C} {b b' : HalfBraiding V} (e : X ≅ Y)
    (h : (b.β X).hom = (b'.β X).hom) : (b.β Y).hom = (b'.β Y).hom := by
  rw [← cancel_epi (V ◁ e.hom), b.naturality, b'.naturality, h]

/-- Property. The action that the left antipode gives on the dual determines the half-braiding. -/
theorem leftAntipode_injective (Z : Centralizer C) {V : C} {b b' : HalfBraiding V}
    (h : Z.functor.map (rightAdjointMate (Z.centerAction ⟨V, b⟩)) ≫ leftAntipode Z V =
      Z.functor.map (rightAdjointMate (Z.centerAction ⟨V, b'⟩)) ≫ leftAntipode Z V) (X : C) :
    (b.β X).hom = (b'.β X).hom := by
  have key (Y : C) : (b.β (ᘁY : C)).hom = (b'.β (ᘁY : C)).hom := leftTranspose_injective <|
    (leftAntipode_dual (Z := Z) ⟨V, b⟩ Y).symm.trans
      ((congrArg (fun f => universalMap Z (Vᘁ : C) Y ≫ Y ◁ f) h).trans
        (leftAntipode_dual ⟨V, b'⟩ Y))
  exact halfBraiding_eq_of_iso
    (leftDualIso (LeftRigidCategory.leftDual (Xᘁ : C)).exact inferInstance) (key (Xᘁ : C))

/-- Property. The action that the right antipode gives on the dual determines the half-braiding. -/
theorem rightAntipode_injective (Z : Centralizer C) {V : C} {b b' : HalfBraiding V}
    (h : Z.functor.map (leftAdjointMate (Z.centerAction ⟨V, b⟩)) ≫ rightAntipode Z V =
      Z.functor.map (leftAdjointMate (Z.centerAction ⟨V, b'⟩)) ≫ rightAntipode Z V) (X : C) :
    (b.β X).hom = (b'.β X).hom := by
  have key (Y : C) : (b.β (Yᘁ : C)).hom = (b'.β (Yᘁ : C)).hom := rightTranspose_injective <|
    (rightAntipode_dual (Z := Z) ⟨V, b⟩ Y).symm.trans
      ((congrArg (fun f => universalMap Z (ᘁV : C) Y ≫ Y ◁ f) h).trans
        (rightAntipode_dual ⟨V, b'⟩ Y))
  exact halfBraiding_eq_of_iso
    (rightDualIso (RightRigidCategory.rightDual (ᘁX : C)).exact inferInstance) (key (ᘁX : C))

end General

section GroupAlgebra

open GroupAlgebraExample

attribute [local instance] rigid

/-- The generator of the group is another half-braiding on the unit object than the trivial one. -/
theorem signUnit_β_ne :
    (signUnit.2.β regular).hom ≠ ((𝟙_ (Center R) : Center R).2.β regular).hom := fun e =>
  signIso_regular_ne <| by
    change (λ_ regular).hom ≫ (signIso regular.unmop).mop.hom ≫ (ρ_ regular).inv =
      (λ_ regular).hom ≫ (ρ_ regular).inv at e
    rw [cancel_epi, ← Category.id_comp (ρ_ regular).inv, ← Category.assoc, cancel_mono] at e
    exact (Category.comp_id _).symm.trans e

/-- Value. The left antipode tells the duals of the unit object with its two half-braidings
apart. -/
theorem leftAntipode_signUnit :
    sample.functor.map (rightAdjointMate (sample.centerAction signUnit)) ≫
        leftAntipode sample (𝟙_ R) ≠
      sample.functor.map (rightAdjointMate (sample.centerAction (𝟙_ (Center R)))) ≫
        leftAntipode sample (𝟙_ R) := fun h =>
  signUnit_β_ne (leftAntipode_injective sample (b := signUnit.2)
    (b' := (𝟙_ (Center R) : Center R).2) h regular)

/-- Value. The right antipode tells the duals of the unit object with its two half-braidings
apart. -/
theorem rightAntipode_signUnit :
    sample.functor.map (leftAdjointMate (sample.centerAction signUnit)) ≫
        rightAntipode sample (𝟙_ R) ≠
      sample.functor.map (leftAdjointMate (sample.centerAction (𝟙_ (Center R)))) ≫
        rightAntipode sample (𝟙_ R) := fun h =>
  signUnit_β_ne (rightAntipode_injective sample (b := signUnit.2)
    (b' := (𝟙_ (Center R) : Center R).2) h regular)

end GroupAlgebra

end Published.HopfMonad.CentralAntipodeSanity

end
