/-
Tests for the canonical functors to the centre of the bimodule endofunctors.
-/
import Canon.Lemmas.FurtherTheory.CentrePairBraiding
import Canon.Lemmas.TensorCat.CentreFunctor.Linear
import Canon.Lemmas.TensorCat.KongZheng.DualCentre
import Canon.Lemmas.TensorCat.KongZheng.EndBimoduleClosed
import Canon.Lemmas.TensorCat.KongZheng.Identity.CentralMonoidal
import Canon.Lemmas.TensorCat.KongZheng.Identity.Tensorator
import Canon.Lemmas.TensorCat.KongZheng.InvertibleCentre
import Canon.TensorCat.BimoduleCentreFactors.Sanity
import Canon.TensorCat.BimoduleEndCentre
import Canon.TensorCat.BimoduleEndCentre.Opposite.Sanity
import Canon.TensorCat.DrinfeldCenter.MonoidalOpposite.Sanity
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for the canonical functors to the centre

* With `F ⊗ G = F ∘ G` the tensorator moves the two factors of `Z(D)` past each other by the
  inverse braiding `c_{b,b'}⁻¹`.
* The functor on pairs sends `(z, w)` to `m ↦ (z ⊙ₗ m) ⊙ᵣ w`, in both orders of composition, and
  depends on both: it kills a pair with a zero entry. Its sections at the units are the two
  factors followed, for `F ⊗ G = F ∘ G`, by `toMonoidalOpposite`.
* On the identity bimodule category evaluation at the unit
  gives `a ⊗ b`, with the braiding only between entries of the first centre in the tensorator.
  For the toric code the second centre is reversed and cannot be left unreversed, and with
  `F ⊗ G = F ∘ G` it is the first centre that is reversed.
* On the identity bimodule category of a finite tensor category the two sections of the functor,
  with `F ⊗ G = F ∘ G`, are equivalences onto the bimodule endofunctors and induce the identity
  of the centre. The first section is such an equivalence also for every bimodule category
  equivalent to the identity one. For indecomposable multifusion categories the functor is a
  Deligne product.
* For an invertible bimodule category over a fusion category both sections are equivalences onto
  the bimodule endofunctors; on a module category the left factor is an equivalence of the two
  centres.
* For vector spaces the pair of two planes sends the line to a space of dimension four.
* The semion, with self-braiding `i`, has `-i` in the first factor, and `i` in the second; with
  `F ⊗ G = G ∘ F` it is `i` in the first and `-i` in the second. So the two centres cannot be
  exchanged, and the half-braidings are inverted between the two orders of composition.
* With `F ⊗ G = G ∘ F` the image of `(z, w)` commutes with `c ⊙ₗ -` by the half-braiding of `z`
  and the middle associator, and with `- ⊙ᵣ d` by the inverse half-braiding of `w`; its half-braiding
  at a bimodule functor is made of that functor's two lineators.
-/

noncomputable section

namespace TensorCat.BimoduleEndCentreSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction
open FinBimodCat Functor.LaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

/-- The bimodule functor under a central object of `endCat`. -/
abbrev endo' (X : DrinfeldCenter M.endCat) : M ⟶ M :=
  (endCat.toHom M).obj ((DrinfeldCenter.forget _).obj X)

theorem endCentreFunctor_obj (z : DrinfeldCenter C.carrier)
    (w : DrinfeldCenter D.carrier) (m : M.carrier) :
    (endo' M (M.endCentreFunctor.obj (z, w))).toFunctor.obj m =
      (((DrinfeldCenter.forget C.carrier).obj z ⊙ₗ m) ⊙ᵣ (DrinfeldCenter.forget D.carrier).obj w :
        M.carrier) :=
  rfl

theorem endCentreFunctor_map_app {z z' : DrinfeldCenter C.carrier}
    {w w' : DrinfeldCenter D.carrier} (f : z ⟶ z') (g : w ⟶ w') (m : M.carrier) :
    ((endCat.toHom M).map ((DrinfeldCenter.forget _).map
        (M.endCentreFunctor.map (Prod.mkHom f g)))).1.app m =
      ((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget _).map
        (M.oppositeEndCentreFunctor.map (Prod.mkHom f g)))).1.app m :=
  rfl

theorem endCentreFunctor_braided (X X' : DrinfeldCenter C.carrier)
    (Y Y' : DrinfeldCenter D.carrier) :
    μ M.endCentreFunctor (X, Y) (X', Y') ≫
        M.endCentreFunctor.map (Prod.mkHom (β_ X' X).inv (β_ Y Y').hom) =
      (β_ (M.endCentreFunctor.obj (X, Y)) (M.endCentreFunctor.obj (X', Y'))).hom ≫
        μ M.endCentreFunctor (X', Y') (X, Y) :=
  M.isProdBraided_endCentreFunctor X X' Y Y'

theorem endCentreFunctor_tensorator (a a' : Center C.carrier) (b b' : Center D.carrier)
    (m : M.carrier) :
    ((endCat.toHom M).map ((DrinfeldCenter.forget M.endCat).map
        (μ M.endCentreFunctor (a, b) (a', b')))).1.app m =
      (BimoduleCategory.middleAssocIso a.1 (a'.1 ⊙ₗ m) b'.1).inv ⊵ᵣ b.1 ≫
        ((αₗ a.1 a'.1 m).inv ⊵ᵣ b'.1) ⊵ᵣ b.1 ≫ (αᵣ ((a.1 ⊗ a'.1) ⊙ₗ m) b'.1 b.1).inv ≫
          ((a.1 ⊗ a'.1) ⊙ₗ m) ⊴ᵣ (b.2.β b'.1).inv :=
  M.μ_endCentreFunctor_app a a' b b' m

/-- With `F ⊗ G = F ∘ G` the second factor of the canonical functor is `rightCentreFunctor`
followed by the identification of the centre of the reversed category. -/
theorem nonempty_endCentreFunctor_sectR_iso :
    Nonempty (Prod.sectR (𝟙_ (DrinfeldCenter C.carrier)) (DrinfeldCenter D.carrier) ⋙
        M.endCentreFunctor ≅
      M.rightCentreFunctor ⋙ DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat) := by
  refine ⟨Functor.isoWhiskerRight (?_ : Prod.sectR (𝟙_ (DrinfeldCenter C.carrier))
    (DrinfeldCenter D.carrier) ⋙ M.oppositeEndCentreFunctor ≅ M.rightCentreFunctor)
    (DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat)⟩
  refine NatIso.ofComponents (fun w => whiskerRightIso
    (Functor.Monoidal.εIso M.leftCentreFunctor).symm (M.rightCentreFunctor.obj w) ≪≫
      λ_ (M.rightCentreFunctor.obj w)) fun {w w'} f => ?_
  have e : ∀ {X Y Y' : DrinfeldCenter M.oppositeEndCat} (i : X ⟶ 𝟙_ _) (g : Y ⟶ Y'),
      (𝟙 X ⊗ₘ g) ≫ i ▷ Y' ≫ (λ_ Y').hom = (i ▷ Y ≫ (λ_ Y).hom) ≫ g := fun i g => by
    rw [id_tensorHom, whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]
  change (M.leftCentreFunctor.map (𝟙 (𝟙_ (DrinfeldCenter C.carrier))) ⊗ₘ
    M.rightCentreFunctor.map f) ≫ _ = _
  rw [CategoryTheory.Functor.map_id]
  exact e _ _

theorem isZero_of_left (z : DrinfeldCenter C.carrier) (w : DrinfeldCenter D.carrier)
    (hz : IsZero ((DrinfeldCenter.forget C.carrier).obj z)) (m : M.carrier) :
    IsZero ((endo' M (M.endCentreFunctor.obj (z, w))).toFunctor.obj m) :=
  haveI := (M.leftAction_bilinear.2 m).1
  haveI := (M.rightAction_bilinear.1 ((DrinfeldCenter.forget D.carrier).obj w)).1
  (actionRight M.carrier ((DrinfeldCenter.forget D.carrier).obj w)).map_isZero
    (((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m).map_isZero hz)

theorem isZero_of_right (z : DrinfeldCenter C.carrier) (w : DrinfeldCenter D.carrier)
    (hw : IsZero ((DrinfeldCenter.forget D.carrier).obj w)) (m : M.carrier) :
    IsZero ((endo' M (M.endCentreFunctor.obj (z, w))).toFunctor.obj m) :=
  haveI := (M.rightAction_bilinear.2 ((DrinfeldCenter.forget C.carrier).obj z ⊙ₗ m)).1
  ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj
    ((DrinfeldCenter.forget C.carrier).obj z ⊙ₗ m)).map_isZero hw

theorem endCentreFunctor_unit_ne_zero (m : M.carrier) (hm : ¬ IsZero m) :
    ¬ IsZero ((endo' M (M.endCentreFunctor.obj (𝟙_ _, 𝟙_ _))).toFunctor.obj m) := fun h =>
  hm (h.of_iso ((λₗ m).symm ≪≫ (ρᵣ (𝟙_ C.carrier ⊙ₗ m : M.carrier)).symm))

section General

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

theorem endCentreFunctor_halfBraiding_inv (z : DrinfeldCenter C.carrier)
    (w : DrinfeldCenter D.carrier) (G : M.endCat) (m : M.carrier) :
    ((endCat.toHom M).map
        (DrinfeldCenter.halfBraiding (M.endCentreFunctor.obj (z, w)) G).hom).1.app m =
      μₗ ((endCat.toHom M).obj G).toFunctor ((DrinfeldCenter.forget C.carrier).obj z) m ⊵ᵣ
          (DrinfeldCenter.forget D.carrier).obj w ≫
        μᵣ ((endCat.toHom M).obj G).toFunctor
          ((DrinfeldCenter.forget C.carrier).obj z ⊙ₗ m) ((DrinfeldCenter.forget D.carrier).obj w) :=
  M.halfBraiding_oppositeEndCentreFunctor_inv_app z w m G.unmop

theorem endCentreFunctor_selfBraiding_left (a : DrinfeldCenter C.carrier) (q : kˣ)
    (h : (β_ a a).hom = (q : k) • 𝟙 (a ⊗ a)) :
    (β_ (M.endCentreFunctor.obj (a, 𝟙_ _)) (M.endCentreFunctor.obj (a, 𝟙_ _))).hom =
      ((q⁻¹ : kˣ) : k) • 𝟙 (M.endCentreFunctor.obj (a, 𝟙_ _) ⊗
        M.endCentreFunctor.obj (a, 𝟙_ _)) := by
  let F := M.endCentreFunctor
  let I := 𝟙_ (DrinfeldCenter D.carrier)
  change (β_ (F.obj (a, I)) (F.obj (a, I))).hom =
    ((q⁻¹ : kˣ) : k) • 𝟙 (F.obj (a, I) ⊗ F.obj (a, I))
  have h1 : μ F (a, I) (a, I) ≫ F.map (Prod.mkHom (β_ a a).inv (β_ I I).hom) =
      (β_ (F.obj (a, I)) (F.obj (a, I))).hom ≫ μ F (a, I) (a, I) :=
    M.isProdBraided_endCentreFunctor a a I I
  have hI : (β_ I I).hom = 𝟙 (I ⊗ I) := by
    simp [I, ← unitors_equal]
  have ha : (β_ a a).inv = ((q⁻¹ : kˣ) : k) • 𝟙 (a ⊗ a) := by
    rw [← cancel_epi (β_ a a).hom, Iso.hom_inv_id, h, Linear.smul_comp, Category.id_comp,
      smul_smul, Units.mul_inv, one_smul]
  have hF : F.map (Prod.mkHom (β_ a a).inv (β_ I I).hom) =
      ((q⁻¹ : kˣ) : k) • 𝟙 (F.obj (a ⊗ a, I ⊗ I)) := by
    rw [hI, ha]
    have := M.linear_sectL_endCentreFunctor (I ⊗ I)
    exact ((Prod.sectL _ (I ⊗ I) ⋙ F).map_smul ((q⁻¹ : kˣ) : k) (𝟙 (a ⊗ a))).trans
      (congrArg _ ((Prod.sectL _ (I ⊗ I) ⋙ F).map_id _))
  rw [← cancel_mono (μ F (a, I) (a, I)), ← h1, hF]
  simp

theorem endCentreFunctor_selfBraiding_right (b : DrinfeldCenter D.carrier) (q : k)
    (h : (β_ b b).hom = q • 𝟙 (b ⊗ b)) :
    (β_ (M.endCentreFunctor.obj (𝟙_ _, b)) (M.endCentreFunctor.obj (𝟙_ _, b))).hom =
      q • 𝟙 (M.endCentreFunctor.obj (𝟙_ _, b) ⊗ M.endCentreFunctor.obj (𝟙_ _, b)) := by
  let F := M.endCentreFunctor
  let I := 𝟙_ (DrinfeldCenter C.carrier)
  change (β_ (F.obj (I, b)) (F.obj (I, b))).hom = q • 𝟙 (F.obj (I, b) ⊗ F.obj (I, b))
  have h1 : μ F (I, b) (I, b) ≫ F.map (Prod.mkHom (β_ I I).inv (β_ b b).hom) =
      (β_ (F.obj (I, b)) (F.obj (I, b))).hom ≫ μ F (I, b) (I, b) :=
    M.isProdBraided_endCentreFunctor I I b b
  have hI : (β_ I I).inv = 𝟙 (I ⊗ I) := by
    rw [← cancel_epi (β_ I I).hom, Iso.hom_inv_id]
    simp [I, ← unitors_equal]
  have hF : F.map (Prod.mkHom (β_ I I).inv (β_ b b).hom) = q • 𝟙 (F.obj (I ⊗ I, b ⊗ b)) := by
    rw [hI, h]
    have := M.linear_sectR_endCentreFunctor (I ⊗ I)
    exact ((Prod.sectR (I ⊗ I) _ ⋙ F).map_smul q (𝟙 (b ⊗ b))).trans
      (congrArg _ ((Prod.sectR (I ⊗ I) _ ⋙ F).map_id _))
  rw [← cancel_mono (μ F (I, b) (I, b)), ← h1, hF]
  simp

theorem nonempty_endCentreFunctor_sectL_iso :
    Nonempty (Prod.sectL (DrinfeldCenter C.carrier) (𝟙_ (DrinfeldCenter D.carrier)) ⋙
        M.endCentreFunctor ≅
      M.leftCentreFunctor ⋙ DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat) := by
  refine ⟨Functor.isoWhiskerRight (?_ : Prod.sectL (DrinfeldCenter C.carrier)
    (𝟙_ (DrinfeldCenter D.carrier)) ⋙ M.oppositeEndCentreFunctor ≅ M.leftCentreFunctor)
    (DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat)⟩
  refine NatIso.ofComponents (fun z => whiskerLeftIso (M.leftCentreFunctor.obj z)
    (Functor.Monoidal.εIso M.rightCentreFunctor).symm ≪≫
      ρ_ (M.leftCentreFunctor.obj z)) fun {z z'} f => ?_
  have e : ∀ {X Y Y' : DrinfeldCenter M.oppositeEndCat} (i : X ⟶ 𝟙_ _) (g : Y ⟶ Y'),
      (g ⊗ₘ 𝟙 X) ≫ Y' ◁ i ≫ (ρ_ Y').hom = (Y ◁ i ≫ (ρ_ Y).hom) ≫ g := fun i g => by
    rw [tensorHom_id, ← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]
  change (M.leftCentreFunctor.map f ⊗ₘ
    M.rightCentreFunctor.map (𝟙 (𝟙_ (DrinfeldCenter D.carrier)))) ≫ _ = _
  rw [CategoryTheory.Functor.map_id]
  exact e _ _

/-- The first section, with `F ⊗ G = F ∘ G`, read as bimodule functors. -/
abbrev leftFun : DrinfeldCenter C.carrier ⥤ (M ⟶ M) :=
  Prod.sectL (DrinfeldCenter C.carrier) (𝟙_ (DrinfeldCenter D.carrier)) ⋙
    M.endCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙ endCat.toHom M

/-- The second section, with `F ⊗ G = F ∘ G`, read as bimodule functors. -/
abbrev rightFun : DrinfeldCenter D.carrier ⥤ (M ⟶ M) :=
  Prod.sectR (𝟙_ (DrinfeldCenter C.carrier)) (DrinfeldCenter D.carrier) ⋙
    M.endCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙ endCat.toHom M

end General

theorem endCentreFunctor_regular_equivalences {k : Type w} [Field k]
    (C : FinTensorCat.{w, v, u} k) :
    (leftFun (regular C)).IsEquivalence ∧ (rightFun (regular C)).IsEquivalence ∧
      Nonempty (leftFun (regular C) ≅ rightFun (regular C)) := by
  obtain ⟨l⟩ := nonempty_endCentreFunctor_sectL_iso (regular C)
  obtain ⟨r⟩ := nonempty_endCentreFunctor_sectR_iso (regular C)
  let el : leftFun (regular C) ≅ (regular C).leftCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙
      oppositeEndCat.toHom (regular C) :=
    Functor.isoWhiskerRight l (DrinfeldCenter.forget _ ⋙ endCat.toHom (regular C))
  let er : rightFun (regular C) ≅ (regular C).rightCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙
      oppositeEndCat.toHom (regular C) :=
    Functor.isoWhiskerRight r (DrinfeldCenter.forget _ ⋙ endCat.toHom (regular C))
  let e : (regular C).leftCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙
        oppositeEndCat.toHom (regular C) ≅
      (regular C).rightCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙
        oppositeEndCat.toHom (regular C) :=
    NatIso.ofComponents (fun z => regularActCenterIso C z)
      (fun f => regularActCenterIso_hom_naturality C f)
  exact ⟨@Functor.isEquivalence_of_iso _ _ _ _ _ _ el.symm
      (leftCentreFunctor_regular_isEquivalence C),
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ er.symm
      (rightCentreFunctor_regular_isEquivalence C),
    ⟨el ≪≫ e ≪≫ er.symm⟩⟩

theorem endCentreFunctor_equivalence_of_equivalence {k : Type w} [Field k]
    {C : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C C)
    (Φ : Bicategory.Equivalence M (regular C)) : (leftFun M).IsEquivalence := by
  obtain ⟨l⟩ := nonempty_endCentreFunctor_sectL_iso M
  let el : leftFun M ≅ M.leftCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙ oppositeEndCat.toHom M :=
    Functor.isoWhiskerRight l (DrinfeldCenter.forget _ ⋙ endCat.toHom M)
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ el.symm
    (leftCentreFunctor_isEquivalence_of_equivalence M Φ)

/-- The source's proposition on invertible bimodule categories: both functors from the centre,
followed by forgetting the half-braidings, are equivalences onto the bimodule endofunctors, and
so, with `F ⊗ G = F ∘ G`, are the two sections of the functor on pairs. -/
theorem endCentreFunctor_invertible {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : FinTensorCat.{w, w, w + 1} k} [IsFusion k C.carrier] {M : FinBimodCat k C C}
    (hM : M.IsInvertible) :
    (M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat).IsEquivalence ∧
      (M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat).IsEquivalence ∧
      (leftFun M).IsEquivalence ∧ (rightFun M).IsEquivalence := by
  have hl := hM.isEquivalence_leftCentreFunctor
  have hr := hM.isEquivalence_rightCentreFunctor
  have ht : (oppositeEndCat.toHom M).IsEquivalence := inferInstanceAs (𝟭 (M ⟶ M)).IsEquivalence
  obtain ⟨l⟩ := nonempty_endCentreFunctor_sectL_iso M
  obtain ⟨r⟩ := nonempty_endCentreFunctor_sectR_iso M
  let el : leftFun M ≅ (M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat) ⋙
      oppositeEndCat.toHom M :=
    Functor.isoWhiskerRight l (DrinfeldCenter.forget _ ⋙ endCat.toHom M)
  let er : rightFun M ≅ (M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat) ⋙
      oppositeEndCat.toHom M :=
    Functor.isoWhiskerRight r (DrinfeldCenter.forget _ ⋙ endCat.toHom M)
  exact ⟨hl, hr, Functor.isEquivalence_of_iso el.symm, Functor.isEquivalence_of_iso er.symm⟩

/-- With `F ⊗ G = G ∘ F` too the two sections are equivalences onto the bimodule endofunctors
of an invertible bimodule category. -/
theorem oppositeEndCentreFunctor_invertible {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : FinTensorCat.{w, w, w + 1} k} [IsFusion k C.carrier] {M : FinBimodCat k C C}
    (hM : M.IsInvertible) :
    (Prod.sectL (DrinfeldCenter C.carrier) (𝟙_ (DrinfeldCenter C.carrier)) ⋙
        M.oppositeEndCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙
          oppositeEndCat.toHom M).IsEquivalence ∧
      (Prod.sectR (𝟙_ (DrinfeldCenter C.carrier)) (DrinfeldCenter C.carrier) ⋙
        M.oppositeEndCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙
          oppositeEndCat.toHom M).IsEquivalence :=
  ⟨(endCentreFunctor_invertible hM).2.2.1, (endCentreFunctor_invertible hM).2.2.2⟩

theorem endCentreFunctor_regular_identity {k : Type w} [Field k]
    (C : FinTensorCat.{w, v, v} k) :
    Nonempty ((regular C).endCentreFunctor ⋙ DrinfeldCenter.forget (regular C).endCat ⋙
        regularEval C ≅ tensor (DrinfeldCenter C.carrier)) :=
  ⟨regularCentralIso C ≪≫ NatIso.ofComponents (fun x => Iso.refl _) (fun f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    rfl)⟩

theorem endCentreFunctor_isDeligneProduct {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : FinTensorCat.{w, v, v} k} [IsMultifusion k C.carrier] [IsMultifusion k D.carrier]
    (M : FinBimodCat k C D) [IsSemisimple M.carrier]
    (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hD : MonoidalCategory.IsIndecomposable D.carrier) (hM : ∃ n : M.carrier, ¬ IsZero n) :
    IsDeligneProduct k M.endCentreFunctor :=
  M.isDeligneProduct_endCentreFunctor hC hD hM

theorem semion_endCentreFunctor :
    ∃ b : DrinfeldCenter semion.carrier, (β_ b b).hom = Complex.I • 𝟙 (b ⊗ b) ∧
      (β_ ((regular semion).endCentreFunctor.obj (b, 𝟙_ _))
          ((regular semion).endCentreFunctor.obj (b, 𝟙_ _))).hom =
        (-Complex.I) • 𝟙 ((regular semion).endCentreFunctor.obj (b, 𝟙_ _) ⊗
          (regular semion).endCentreFunctor.obj (b, 𝟙_ _)) ∧
      (β_ ((regular semion).endCentreFunctor.obj (𝟙_ _, b))
          ((regular semion).endCentreFunctor.obj (𝟙_ _, b))).hom =
        Complex.I • 𝟙 ((regular semion).endCentreFunctor.obj (𝟙_ _, b) ⊗
          (regular semion).endCentreFunctor.obj (𝟙_ _, b)) ∧
      ¬ IsZero ((endo' (regular semion) ((regular semion).endCentreFunctor.obj
        (b, 𝟙_ _))).toFunctor.obj (𝟙_ semion.carrier)) ∧
      ¬ IsZero ((endo' (regular semion) ((regular semion).endCentreFunctor.obj
        (𝟙_ _, b))).toFunctor.obj (𝟙_ semion.carrier)) := by
  obtain ⟨b, hb, hne⟩ := exists_semion
  have hi : ((VecG.imagUnit⁻¹ : ℂˣ) : ℂ) = -Complex.I := by simp [VecG.imagUnit]
  refine ⟨b, hb, ?_, endCentreFunctor_selfBraiding_right (regular semion) b _ hb,
    fun h => hne (h.of_iso ?_), fun h => hne (h.of_iso ?_)⟩
  · rw [← hi]
    exact endCentreFunctor_selfBraiding_left (regular semion) b VecG.imagUnit hb
  · let X : semion.carrier := (DrinfeldCenter.forget semion.carrier).obj b
    exact (ρ_ X).symm ≪≫ (ρ_ (X ⊗ 𝟙_ semion.carrier)).symm
  · let X : semion.carrier := (DrinfeldCenter.forget semion.carrier).obj b
    exact (λ_ X).symm ≪≫ whiskerRightIso (ρ_ (𝟙_ semion.carrier)).symm X

/-- For the semion the flip of the example is on the first centre: with `F ⊗ G = F ∘ G` a
self-braiding `i` becomes `-i` there and stays `i` in the second centre. -/
theorem semion_endCentreFunctor_selfBraiding (b : DrinfeldCenter semion.carrier)
    (hb : (β_ b b).hom = Complex.I • 𝟙 (b ⊗ b)) :
    (β_ ((regular semion).endCentreFunctor.obj (b, 𝟙_ _))
        ((regular semion).endCentreFunctor.obj (b, 𝟙_ _))).hom =
        (-Complex.I) • 𝟙 ((regular semion).endCentreFunctor.obj (b, 𝟙_ _) ⊗
          (regular semion).endCentreFunctor.obj (b, 𝟙_ _)) ∧
      (β_ ((regular semion).endCentreFunctor.obj (𝟙_ _, b))
          ((regular semion).endCentreFunctor.obj (𝟙_ _, b))).hom =
        Complex.I • 𝟙 ((regular semion).endCentreFunctor.obj (𝟙_ _, b) ⊗
          (regular semion).endCentreFunctor.obj (𝟙_ _, b)) := by
  have hi : ((VecG.imagUnit⁻¹ : ℂˣ) : ℂ) = -Complex.I := by simp [VecG.imagUnit]
  refine ⟨?_, endCentreFunctor_selfBraiding_right (regular semion) b _ hb⟩
  rw [← hi]
  exact endCentreFunctor_selfBraiding_left (regular semion) b VecG.imagUnit hb

/-- On vector spaces the pair (plane, plane) gives a functor sending the line to a space of
dimension `2 * 2`: each factor acts once. -/
theorem vect_endCentreFunctor_plane :
    letI line : (regular (FinTensorCat.vect ℚ)).carrier := 𝟙_ (FGModuleCat.{0} ℚ)
    letI image : FGModuleCat.{0} ℚ := (endo' (regular (FinTensorCat.vect ℚ))
      ((regular (FinTensorCat.vect ℚ)).endCentreFunctor.obj
        (vectCentralPlane, vectCentralPlane))).toFunctor.obj line
    Module.finrank ℚ image = 4 := by
  change Module.finrank ℚ
    (TensorProduct ℚ (TensorProduct ℚ (Fin 2 → ℚ) ℚ) (Fin 2 → ℚ)) = 4
  simp

/-- For the semion `b` of self-braiding `i`: the image of `(b, 𝟙)` has at itself a half-braiding
whose component at the unit object is `-i`, that of `(𝟙, b)` one whose component is `i`. -/
theorem semion_endCentreFunctor_halfBraiding :
    ∃ b : DrinfeldCenter semion.carrier, (β_ b b).hom = Complex.I • 𝟙 (b ⊗ b) ∧
      ∀ (X : DrinfeldCenter (regular semion).endCat) (q : ℂ),
        (X = (regular semion).endCentreFunctor.obj (b, 𝟙_ _) ∧ q = -Complex.I ∨
          X = (regular semion).endCentreFunctor.obj (𝟙_ _, b) ∧ q = Complex.I) →
        (DrinfeldCenter.halfBraiding X ((DrinfeldCenter.forget _).obj X)).hom =
          q • 𝟙 ((DrinfeldCenter.forget _).obj X ⊗ (DrinfeldCenter.forget _).obj X) := by
  obtain ⟨b, hb, hl, hr, -, -⟩ := semion_endCentreFunctor
  refine ⟨b, hb, fun X q h => ?_⟩
  have key : ∀ (Y : DrinfeldCenter (regular semion).endCat) (r : ℂ),
      (β_ Y Y).hom = r • 𝟙 (Y ⊗ Y) →
      (DrinfeldCenter.halfBraiding Y ((DrinfeldCenter.forget _).obj Y)).hom =
        r • 𝟙 ((DrinfeldCenter.forget _).obj Y ⊗ (DrinfeldCenter.forget _).obj Y) := fun Y r e => by
    have e' := congrArg (DrinfeldCenter.forget _).map e
    rw [DrinfeldCenter.forget_map_braiding_hom, Functor.map_smul,
      CategoryTheory.Functor.map_id] at e'
    exact e'
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key _ _ hl
  · exact key _ _ hr

/-- For a nonzero semisimple module category `M` of an indecomposable multifusion category `C`
(the other category being vector spaces) the left functor identifies the centre of `C` with the
centre of the module endofunctors of `M`. -/
theorem leftCentreFunctor_moduleCategory {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C (FinTensorCat.vect k))
    [IsSemisimple M.carrier] [IsMultifusion k C.carrier]
    (hC : MonoidalCategory.IsIndecomposable C.carrier) (hM : ∃ n : M.carrier, ¬ IsZero n) :
    M.leftCentreFunctor.IsEquivalence :=
  isEquivalence_leftCentreFunctor_vect M hC hM

end TensorCat.BimoduleEndCentreSanity

end
