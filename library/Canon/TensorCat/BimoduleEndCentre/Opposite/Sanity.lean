/-
Tests for the canonical functor to the centre of the reversed category of bimodule endofunctors.
-/
import Canon.Lemmas.FurtherTheory.CentrePairBraiding
import Canon.Lemmas.TensorCat.KongZheng.Identity.Tensorator
import Canon.TensorCat.BimoduleCentreFactors.Sanity
import Canon.TensorCat.BimoduleEndBimodule
import Canon.TensorCat.BimoduleEndCentre.Opposite
import Canon.TensorCat.DrinfeldCenter.MonoidalOpposite.Sanity
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for the canonical functor with `F ⊗ G = G ∘ F`

* It sends `(z, w)` to `m ↦ (z ⊙ₗ m) ⊙ᵣ w`, with bimodule structure from the half-braiding of
  `z`, the inverse half-braiding of `w` and the middle associator; the half-braiding of the
  image at a bimodule functor is made of that functor's two lineators.
* It is the functor of a monoidal bimodule, linear and right exact in each variable, and on pairs
  with a unit entry the functor of the other centre.
* It is braided for the braiding of the first centre and the reversed one of the second; for
  the toric code the second cannot be left unreversed, and the semion, of self-braiding `i`, has
  `i` in the first factor and `-i` in the second, so that the two centres cannot be exchanged.
* On the identity bimodule category evaluation at the unit gives `a ⊗ b`; for vector spaces the
  pair of two planes sends the line to a space of dimension four.
-/

noncomputable section

namespace TensorCat.BimoduleEndCentreSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction
open FinBimodCat Functor.LaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear

universe w v u

section General

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

theorem oppositeEndCentreFunctor_obj (z : DrinfeldCenter C.carrier)
    (w : DrinfeldCenter D.carrier) (m : M.carrier) :
    (endo M (M.oppositeEndCentreFunctor.obj (z, w))).toFunctor.obj m =
      (((DrinfeldCenter.forget C.carrier).obj z ⊙ₗ m) ⊙ᵣ (DrinfeldCenter.forget D.carrier).obj w :
        M.carrier) :=
  rfl

theorem oppositeEndCentreFunctor_tensorator (a a' : Center C.carrier) (b b' : Center D.carrier)
    (m : M.carrier) :
    ((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget _).map
        (μ M.oppositeEndCentreFunctor (a, b) (a', b')))).1.app m =
      (BimoduleCategory.middleAssocIso a'.1 (a.1 ⊙ₗ m) b.1).inv ⊵ᵣ b'.1 ≫
        (((αₗ a'.1 a.1 m).inv ≫ (a'.2.β a.1).hom ⊵ₗ m) ⊵ᵣ b.1) ⊵ᵣ b'.1 ≫
          (αᵣ ((a.1 ⊗ a'.1) ⊙ₗ m) b.1 b'.1).inv := by
  change (((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget _).map
      (tensorμ (M.leftCentreFunctor.obj a) (M.rightCentreFunctor.obj b)
        (M.leftCentreFunctor.obj a') (M.rightCentreFunctor.obj b') ≫
        (μ M.leftCentreFunctor a a' ⊗ₘ μ M.rightCentreFunctor b b'))))).1.app m = _
  simp only [tensorμ, MonoidalCategory.tensorHom_def, Functor.map_comp,
    DrinfeldCenter.forget_map_associator_inv, DrinfeldCenter.forget_map_associator_hom,
    DrinfeldCenter.forget_map_whiskerLeft, DrinfeldCenter.forget_map_whiskerRight,
    DrinfeldCenter.forget_map_braiding_hom, oppositeEndCat.toHom]
  change (𝟙 _ ≫ 𝟙 _ ≫ (BimoduleCategory.middleAssocIso a'.1 (a.1 ⊙ₗ m) b.1).inv ⊵ᵣ b'.1 ≫
      𝟙 _ ≫ 𝟙 _) ≫ (((αₗ a'.1 a.1 m).inv ≫ (a'.2.β a.1).hom ⊵ₗ m) ⊵ᵣ b.1) ⊵ᵣ b'.1 ≫
        (αᵣ ((a.1 ⊗ a'.1) ⊙ₗ m) b.1 b'.1).inv = _
  simp only [Category.id_comp, Category.comp_id]

theorem oppositeEndCentreFunctor_braided (X X' : DrinfeldCenter C.carrier)
    (Y Y' : DrinfeldCenter D.carrier) :
    μ M.oppositeEndCentreFunctor (X, Y) (X', Y') ≫
        M.oppositeEndCentreFunctor.map (Prod.mkHom (β_ X X').hom (β_ Y' Y).inv) =
      (β_ (M.oppositeEndCentreFunctor.obj (X, Y)) (M.oppositeEndCentreFunctor.obj (X', Y'))).hom ≫
        μ M.oppositeEndCentreFunctor (X', Y') (X, Y) :=
  M.isProdBraided_oppositeEndCentreFunctor X X' Y Y'

/-- In each variable the functor is additive, linear on morphisms and right exact. -/
theorem oppositeEndCentreFunctor_bilinear :
    (∀ w : DrinfeldCenter D.carrier,
      letI F := Prod.sectL (DrinfeldCenter C.carrier) w ⋙ M.oppositeEndCentreFunctor
      F.Additive ∧ F.Linear k ∧ PreservesFiniteColimits F) ∧
    ∀ z : DrinfeldCenter C.carrier,
      letI F := Prod.sectR z (DrinfeldCenter D.carrier) ⋙ M.oppositeEndCentreFunctor
      F.Additive ∧ F.Linear k ∧ PreservesFiniteColimits F :=
  letI := reverseBraiding (DrinfeldCenter C.carrier)
  letI := reverseBraiding (DrinfeldCenter D.carrier)
  let P := (FurtherTheory.rightCentreModule M).toCentralBimodule
  ⟨fun w => ⟨P.additive_left w, P.linear_left w, P.preservesFiniteColimits_left w⟩,
    fun z => ⟨P.additive_right z, P.linear_right z, P.preservesFiniteColimits_right z⟩⟩

/-- The functor and its monoidal structure are those of the monoidal bimodule of bimodule
endofunctors with `F ⊗ G = G ∘ F`. -/
theorem oppositeEndCentreFunctor_eq_oppositeEndBimodule :
    letI := reverseBraidedCategory (DrinfeldCenter.linearMonoidalCat k C.carrier)
    letI := reverseBraidedCategory (DrinfeldCenter.linearMonoidalCat k D.carrier)
    letI P : CentralBimodule k (DrinfeldCenter.linearMonoidalCat k C.carrier)
      (DrinfeldCenter.linearMonoidalCat k D.carrier) := M.oppositeEndBimodule
    P.functor = M.oppositeEndCentreFunctor ∧ P.monoidal = M.oppositeEndCentreFunctorMonoidal :=
  ⟨rfl, rfl⟩

/-- With `F ⊗ G = F ∘ G` it is `endCentreFunctor M`: the same bimodule functors, each with the
inverse half-braiding. -/
theorem oppositeEndCentreFunctor_toMonoidalOpposite :
    M.oppositeEndCentreFunctor ⋙ DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat =
        M.endCentreFunctor ∧
      ∀ (x : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier) (G : M.oppositeEndCat),
        (DrinfeldCenter.halfBraiding (M.endCentreFunctor.obj x)
            (MonoidalOpposite.mop G : M.endCat)).hom.unmop =
          (DrinfeldCenter.halfBraiding (M.oppositeEndCentreFunctor.obj x) G).inv :=
  ⟨rfl, fun _ _ => rfl⟩

/-- The unit constraint is made of the unitors of the two actions. -/
theorem oppositeEndCentreFunctor_unitor (m : M.carrier) :
    ((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget _).map
        (ε M.oppositeEndCentreFunctor))).1.app m =
      (λₗ m).inv ≫ (ρᵣ (𝟙_ C.carrier ⊙ₗ m : M.carrier)).inv := by
  change (((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget _).map
      ((λ_ _).inv ≫ (ε M.leftCentreFunctor ⊗ₘ ε M.rightCentreFunctor))))).1.app m = _
  simp only [MonoidalCategory.tensorHom_def, Functor.map_comp,
    DrinfeldCenter.forget_map_whiskerLeft, DrinfeldCenter.forget_map_whiskerRight,
    DrinfeldCenter.forget_map_leftUnitor_inv, oppositeEndCat.toHom]
  change 𝟙 m ≫ _ ≫ _ = _
  exact Category.id_comp _

/-- On pairs with the unit as one entry it is the functor of the other centre alone. -/
theorem oppositeEndCentreFunctor_factors :
    Nonempty (Prod.sectL _ (𝟙_ (DrinfeldCenter D.carrier)) ⋙ M.oppositeEndCentreFunctor ≅
      M.leftCentreFunctor) ∧
    Nonempty (Prod.sectR (𝟙_ (DrinfeldCenter C.carrier)) _ ⋙ M.oppositeEndCentreFunctor ≅
      M.rightCentreFunctor) := by
  let e := (Functor.Monoidal.εIso M.rightCentreFunctor).inv
  let e' := (Functor.Monoidal.εIso M.leftCentreFunctor).inv
  refine ⟨⟨NatIso.ofComponents (FurtherTheory.CentrePairBraiding.leftPairIso M)
      fun {z z'} f => ?_⟩,
    ⟨NatIso.ofComponents (FurtherTheory.CentrePairBraiding.rightPairIso M)
      fun {w w'} f => ?_⟩⟩
  · refine (congrArg (· ≫ M.leftCentreFunctor.obj z' ◁ e ≫ (ρ_ _).hom)
      ((congrArg (M.leftCentreFunctor.map f ⊗ₘ ·) (M.rightCentreFunctor.map_id _)).trans
        (tensorHom_id _ _))).trans ?_
    rw [← whisker_exchange_assoc, rightUnitor_naturality]
    exact (Category.assoc _ _ _).symm
  · refine (congrArg (· ≫ e' ▷ M.rightCentreFunctor.obj w' ≫ (λ_ _).hom)
      ((congrArg (· ⊗ₘ M.rightCentreFunctor.map f) (M.leftCentreFunctor.map_id _)).trans
        (id_tensorHom _ _))).trans ?_
    rw [whisker_exchange_assoc, leftUnitor_naturality]
    exact (Category.assoc _ _ _).symm

/-- The bimodule structure of the image of `(z, w)`: `c ⊙ₗ -` passes the middle associator and
then the half-braiding of `z`, and `- ⊙ᵣ d` passes the inverse half-braiding of `w` and then the
middle associator. -/
theorem oppositeEndCentreFunctor_lineators (z : DrinfeldCenter C.carrier)
    (w : DrinfeldCenter D.carrier) (c : C.carrier) (m : M.carrier) (d : D.carrier) :
    δₗ (endo M (M.oppositeEndCentreFunctor.obj (z, w))).toFunctor c m =
        ((αₗ ((DrinfeldCenter.forget C.carrier).obj z) c m).inv ≫
            (DrinfeldCenter.halfBraiding z c).hom ⊵ₗ m ≫
              (αₗ c ((DrinfeldCenter.forget C.carrier).obj z) m).hom) ⊵ᵣ
            (DrinfeldCenter.forget D.carrier).obj w ≫
          (BimoduleCategory.middleAssocIso c ((DrinfeldCenter.forget C.carrier).obj z ⊙ₗ m)
            ((DrinfeldCenter.forget D.carrier).obj w)).hom ∧
      δᵣ (endo M (M.oppositeEndCentreFunctor.obj (z, w))).toFunctor m d =
        (BimoduleCategory.middleAssocIso ((DrinfeldCenter.forget C.carrier).obj z) m d).inv ⊵ᵣ
            (DrinfeldCenter.forget D.carrier).obj w ≫
          (αᵣ ((DrinfeldCenter.forget C.carrier).obj z ⊙ₗ m : M.carrier) d
              ((DrinfeldCenter.forget D.carrier).obj w)).inv ≫
            ((DrinfeldCenter.forget C.carrier).obj z ⊙ₗ m : M.carrier) ⊴ᵣ
                (DrinfeldCenter.halfBraiding w d).inv ≫
              (αᵣ ((DrinfeldCenter.forget C.carrier).obj z ⊙ₗ m : M.carrier)
                ((DrinfeldCenter.forget D.carrier).obj w) d).hom :=
  ⟨rfl, rfl⟩

theorem oppositeEndCentreFunctor_halfBraiding_inv (z : DrinfeldCenter C.carrier)
    (w : DrinfeldCenter D.carrier) (G : M.oppositeEndCat) (m : M.carrier) :
    ((oppositeEndCat.toHom M).map
        (DrinfeldCenter.halfBraiding (M.oppositeEndCentreFunctor.obj (z, w)) G).inv).1.app m =
      μₗ ((oppositeEndCat.toHom M).obj G).toFunctor ((DrinfeldCenter.forget C.carrier).obj z) m ⊵ᵣ
          (DrinfeldCenter.forget D.carrier).obj w ≫
        μᵣ ((oppositeEndCat.toHom M).obj G).toFunctor
          ((DrinfeldCenter.forget C.carrier).obj z ⊙ₗ m)
          ((DrinfeldCenter.forget D.carrier).obj w) :=
  M.halfBraiding_oppositeEndCentreFunctor_inv_app z w m G

theorem oppositeEndCentreFunctor_selfBraiding_left (a : DrinfeldCenter C.carrier) (q : k)
    (h : (β_ a a).hom = q • 𝟙 (a ⊗ a)) :
    (β_ (M.oppositeEndCentreFunctor.obj (a, 𝟙_ _))
        (M.oppositeEndCentreFunctor.obj (a, 𝟙_ _))).hom =
      q • 𝟙 (M.oppositeEndCentreFunctor.obj (a, 𝟙_ _) ⊗
        M.oppositeEndCentreFunctor.obj (a, 𝟙_ _)) :=
  FurtherTheory.CentrePairBraiding.braiding_self_of_iso
    (FurtherTheory.CentrePairBraiding.leftPairIso M a)
    (FurtherTheory.CentrePairBraiding.selfBraiding_leftCentreFunctor M a q h)

theorem oppositeEndCentreFunctor_selfBraiding_right (b : DrinfeldCenter D.carrier) (q : kˣ)
    (h : (β_ b b).hom = (q : k) • 𝟙 (b ⊗ b)) :
    (β_ (M.oppositeEndCentreFunctor.obj (𝟙_ _, b))
        (M.oppositeEndCentreFunctor.obj (𝟙_ _, b))).hom =
      ((q⁻¹ : kˣ) : k) • 𝟙 (M.oppositeEndCentreFunctor.obj (𝟙_ _, b) ⊗
        M.oppositeEndCentreFunctor.obj (𝟙_ _, b)) :=
  FurtherTheory.CentrePairBraiding.braiding_self_of_iso
    (FurtherTheory.CentrePairBraiding.rightPairIso M b)
    (FurtherTheory.CentrePairBraiding.selfBraiding_rightCentreFunctor M b q h)

section Regular

variable (C : FinTensorCat.{w, v, u} k)

/-- On the identity bimodule category evaluation at the unit sends `(a, b)` to `a ⊗ b` and the
tensorator only braids `a'` past `a`; the two entries on the right are not braided. -/
theorem oppositeEndCentreFunctor_regular_value (a a' b b' : Center C.carrier) :
    ((oppositeEndCat.toHom (regular C)).map ((DrinfeldCenter.forget _).map
        (μ (regular C).oppositeEndCentreFunctor (a, b) (a', b')))).1.app (𝟙_ C.carrier) ≫
        (ρ_ (a.1 ⊗ a'.1)).hom ▷ (b.1 ⊗ b'.1) =
      (a'.1 ◁ (ρ_ a.1).hom ▷ b.1) ▷ b'.1 ≫ (α_ a'.1 a.1 b.1).inv ▷ b'.1 ≫
        (α_ (a'.1 ⊗ a.1) b.1 b'.1).hom ≫ (β_ a' a).hom.f ▷ (b.1 ⊗ b'.1) := by
  rw [(regular C).μ_oppositeEndCentreFunctor_app a a' b b' (𝟙_ C.carrier)]
  change ((α_ a'.1 (a.1 ⊗ 𝟙_ C.carrier) b.1).inv ▷ b'.1 ≫
      (((α_ a'.1 a.1 (𝟙_ C.carrier)).inv ≫ (a'.2.β a.1).hom ▷ 𝟙_ C.carrier) ▷ b.1) ▷ b'.1 ≫
        (α_ ((a.1 ⊗ a'.1) ⊗ 𝟙_ C.carrier) b.1 b'.1).hom) ≫ _ =
    _ ≫ _ ≫ _ ≫ (a'.2.β a.1).hom ▷ (b.1 ⊗ b'.1)
  simp only [Category.assoc, associator_naturality_left, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight, rightUnitor_naturality]
  monoidal

end Regular

end General

/-- For the toric code the functor on pairs is not braided for the unreversed braidings of both
centres. -/
theorem oppositeEndCentreFunctor_toric_reversed :
    ∃ a b : DrinfeldCenter toric.carrier,
      μ (regular toric).oppositeEndCentreFunctor (𝟙_ _, a) (𝟙_ _, b) ≫
          (regular toric).oppositeEndCentreFunctor.map (Prod.mkHom (β_ _ _).hom (β_ a b).hom) ≠
        (β_ ((regular toric).oppositeEndCentreFunctor.obj (𝟙_ _, a))
          ((regular toric).oppositeEndCentreFunctor.obj (𝟙_ _, b))).hom ≫
          μ (regular toric).oppositeEndCentreFunctor (𝟙_ _, b) (𝟙_ _, a) := by
  obtain ⟨a, b, hab⟩ := toric_braiding_ne_reversed
  refine ⟨a, b, fun e => hab ?_⟩
  have e' := (cancel_epi _).1 (e.trans
    ((regular toric).isProdBraided_oppositeEndCentreFunctor (𝟙_ _) (𝟙_ _) a b).symm)
  have h' := congrArg (fun t => ((oppositeEndCat.toHom _).map
    ((DrinfeldCenter.forget _).map t)).1.app (𝟙_ toric.carrier)) e'
  change ((β_ (𝟙_ (Center toric.carrier)) (𝟙_ (Center toric.carrier))).hom.f ▷
      𝟙_ toric.carrier) ▷ (a ⊗ b).1 ≫ _ ◁ (β_ a b).hom.f =
    ((β_ (𝟙_ (Center toric.carrier)) (𝟙_ (Center toric.carrier))).hom.f ▷
      𝟙_ toric.carrier) ▷ (a ⊗ b).1 ≫ _ ◁ (β_ b a).inv.f at h'
  have hI : IsIso (β_ (𝟙_ (Center toric.carrier)) (𝟙_ (Center toric.carrier))).hom.f :=
    ((Center.forget toric.carrier).mapIso (β_ (𝟙_ _) (𝟙_ _))).isIso_hom
  have h'' := (cancel_epi _).1 h'
  let j : ((𝟙_ (Center toric.carrier) ⊗ 𝟙_ (Center toric.carrier)).1 ⊗ 𝟙_ toric.carrier) ≅
      𝟙_ toric.carrier := ρ_ _ ≪≫ λ_ _
  exact DrinfeldCenter.hom_ext ((MonoidalCategory.whiskerLeft_iff _ _).1 ((cancel_epi
    (j.hom ▷ _)).1 ((whisker_exchange _ _).symm.trans ((congrArg (· ≫ _) h'').trans
      (whisker_exchange _ _)))))

/-- For the semion, with `F ⊗ G = G ∘ F`, a self-braiding `i` stays `i` in the first centre and
becomes `-i` in the second. -/
theorem semion_oppositeEndCentreFunctor_selfBraiding (b : DrinfeldCenter semion.carrier)
    (hb : (β_ b b).hom = Complex.I • 𝟙 (b ⊗ b)) :
    (β_ ((regular semion).oppositeEndCentreFunctor.obj (b, 𝟙_ _))
        ((regular semion).oppositeEndCentreFunctor.obj (b, 𝟙_ _))).hom =
        Complex.I • 𝟙 ((regular semion).oppositeEndCentreFunctor.obj (b, 𝟙_ _) ⊗
          (regular semion).oppositeEndCentreFunctor.obj (b, 𝟙_ _)) ∧
      (β_ ((regular semion).oppositeEndCentreFunctor.obj (𝟙_ _, b))
          ((regular semion).oppositeEndCentreFunctor.obj (𝟙_ _, b))).hom =
        (-Complex.I) • 𝟙 ((regular semion).oppositeEndCentreFunctor.obj (𝟙_ _, b) ⊗
          (regular semion).oppositeEndCentreFunctor.obj (𝟙_ _, b)) := by
  have hi : ((VecG.imagUnit⁻¹ : ℂˣ) : ℂ) = -Complex.I := by simp [VecG.imagUnit]
  refine ⟨oppositeEndCentreFunctor_selfBraiding_left (regular semion) b _ hb, ?_⟩
  rw [← hi]
  exact oppositeEndCentreFunctor_selfBraiding_right (regular semion) b VecG.imagUnit hb

/-- On the identity bimodule category evaluation at the unit makes the functor the tensor
product of the two underlying objects. -/
theorem oppositeEndCentreFunctor_regular_identity {k : Type w} [Field k]
    (C : FinTensorCat.{w, v, u} k) :
    ∃ e : ∀ (a b : DrinfeldCenter C.carrier),
        @Iso C.carrier _
          ((endo (regular C) ((regular C).oppositeEndCentreFunctor.obj (a, b))).toFunctor.obj
            (𝟙_ C.carrier))
          ((DrinfeldCenter.forget C.carrier).obj a ⊗ (DrinfeldCenter.forget C.carrier).obj b),
      ∀ {a a' b b' : DrinfeldCenter C.carrier} (f : a ⟶ a') (g : b ⟶ b'),
        ((oppositeEndCat.toHom (regular C)).map ((DrinfeldCenter.forget _).map
            ((regular C).oppositeEndCentreFunctor.map (Prod.mkHom f g)))).1.app (𝟙_ C.carrier) ≫
            (e a' b').hom =
          (e a b).hom ≫ ((DrinfeldCenter.forget C.carrier).map f ⊗ₘ
            (DrinfeldCenter.forget C.carrier).map g) := by
  refine ⟨fun a b => whiskerRightIso (ρ_ _) _, fun {a a' b b'} f g => ?_⟩
  let F := (DrinfeldCenter.forget C.carrier).map f
  let G := (DrinfeldCenter.forget C.carrier).map g
  change ((F ▷ 𝟙_ C.carrier) ▷ _ ≫ _ ◁ G) ≫ (ρ_ _).hom ▷ _ = (ρ_ _).hom ▷ _ ≫ (F ⊗ₘ G)
  rw [MonoidalCategory.tensorHom_def, Category.assoc, whisker_exchange, ← comp_whiskerRight_assoc,
    rightUnitor_naturality, comp_whiskerRight_assoc]

/-- The plane, as an object of rational vector spaces. -/
abbrev vectPlane : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)

/-- The plane with the exchange of tensor factors as half-braiding. -/
abbrev vectCentralPlane : DrinfeldCenter (FGModuleCat.{0} ℚ) :=
  DrinfeldCenter.mk vectPlane
    { β := fun U => β_ vectPlane U
      monoidal := fun U V => by simp
      naturality := fun {U V} f => BraidedCategory.braiding_naturality_right vectPlane f }

/-- On vector spaces the pair (plane, plane) sends the line to a space of dimension `2 * 2`
for `F ⊗ G = G ∘ F` too. -/
theorem vect_oppositeEndCentreFunctor_plane :
    letI line : (regular (FinTensorCat.vect ℚ)).carrier := 𝟙_ (FGModuleCat.{0} ℚ)
    letI image : FGModuleCat.{0} ℚ := (endo (regular (FinTensorCat.vect ℚ))
      ((regular (FinTensorCat.vect ℚ)).oppositeEndCentreFunctor.obj
        (vectCentralPlane, vectCentralPlane))).toFunctor.obj line
    Module.finrank ℚ image = 4 := by
  change Module.finrank ℚ
    (TensorProduct ℚ (TensorProduct ℚ (Fin 2 → ℚ) ℚ) (Fin 2 → ℚ)) = 4
  simp

/-- There is a semion to test with: a nonzero central object of self-braiding `i`, whose images
in the two factors have self-braidings `i` and `-i` and are nonzero. -/
theorem semion_oppositeEndCentreFunctor :
    ∃ b : DrinfeldCenter semion.carrier, (β_ b b).hom = Complex.I • 𝟙 (b ⊗ b) ∧
      (β_ ((regular semion).oppositeEndCentreFunctor.obj (b, 𝟙_ _))
          ((regular semion).oppositeEndCentreFunctor.obj (b, 𝟙_ _))).hom =
        Complex.I • 𝟙 ((regular semion).oppositeEndCentreFunctor.obj (b, 𝟙_ _) ⊗
          (regular semion).oppositeEndCentreFunctor.obj (b, 𝟙_ _)) ∧
      (β_ ((regular semion).oppositeEndCentreFunctor.obj (𝟙_ _, b))
          ((regular semion).oppositeEndCentreFunctor.obj (𝟙_ _, b))).hom =
        (-Complex.I) • 𝟙 ((regular semion).oppositeEndCentreFunctor.obj (𝟙_ _, b) ⊗
          (regular semion).oppositeEndCentreFunctor.obj (𝟙_ _, b)) ∧
      ¬ IsZero ((endo (regular semion) ((regular semion).oppositeEndCentreFunctor.obj
        (b, 𝟙_ _))).toFunctor.obj (𝟙_ semion.carrier)) := by
  obtain ⟨b, hb, hne⟩ := exists_semion
  obtain ⟨hl, hr⟩ := semion_oppositeEndCentreFunctor_selfBraiding b hb
  refine ⟨b, hb, hl, hr, fun h => hne (h.of_iso ?_)⟩
  let X : semion.carrier := (DrinfeldCenter.forget semion.carrier).obj b
  exact (ρ_ X).symm ≪≫ (ρ_ (X ⊗ 𝟙_ semion.carrier)).symm

end TensorCat.BimoduleEndCentreSanity

end
