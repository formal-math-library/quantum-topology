/-
Tests for the monoidal bimodules of bimodule endofunctors.
-/
import Canon.Lemmas.DrinfeldCenter.Forget
import Canon.Lemmas.TensorCat.KongZheng.Identity.CentralMonoidal
import Canon.Lemmas.TensorCat.KongZheng.Identity.Tensorator
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Opposite
import Canon.Lemmas.TensorCat.KongZheng.Invariance.Equivalent
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.ToricCenter
import Canon.Lemmas.TensorCat.ZeroBimodule
import Canon.TensorCat.BimoduleEndBimodule
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.TensorCat.TC.Vect

/-!
# Tests for the monoidal bimodules of bimodule endofunctors

* The functor to the centre sends `(z, w)` to `m ↦ (z ⊙ₗ m) ⊙ᵣ w`; in `endBimodule` the product
  of two objects applies the second first and the braiding of `Z(C)` enters reversed, in
  `oppositeEndBimodule` the product applies the first object first and the braiding of `Z(D)`
  enters reversed.
* The tensorators in terms of the actions. For the spaces graded by the group with two elements,
  whose centre is the toric code, the double braiding of two images in the centre of the carrier
  is `-1`.
* In `oppositeEndBimodule` a scalar self-braiding in `Z(C)` is kept and one in `Z(D)` is inverted;
  for the semion in the centre of its category the scalar `i` becomes `-i`.
* In the toric code the tensorator of `endBimodule` at the two generators is minus the composite
  of the associators with the other crossing.
* Equivalent bimodule categories give equivalent monoidal bimodules, in both conventions.
* The identity bimodule category gives the identity monoidal bimodule of the centre, and in the
  other order of composition a category monoidally equivalent to the centre.
* For the identity bimodule category of vector spaces the carrier has two objects that are not
  isomorphic, the unit and the image of a pair with a zero entry.
-/

noncomputable section

namespace TensorCat.BimoduleEndBimoduleSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction
open FinBimodCat Functor.LaxMonoidal

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

theorem endBimodule_functor_obj (z : DrinfeldCenter C.carrier) (w : DrinfeldCenter D.carrier)
    (m : M.carrier) :
    ((endCat.toHom M).obj ((DrinfeldCenter.forget M.endBimodule.carrier).obj
        (M.endBimodule.functor.obj (z, w)))).toFunctor.obj m =
      (((DrinfeldCenter.forget C.carrier).obj z ⊙ₗ m) ⊙ᵣ
        (DrinfeldCenter.forget D.carrier).obj w : M.carrier) :=
  rfl

theorem oppositeEndBimodule_functor_obj (z : DrinfeldCenter C.carrier)
    (w : DrinfeldCenter D.carrier) (m : M.carrier) :
    letI := reverseBraidedCategory (DrinfeldCenter.linearMonoidalCat k C.carrier)
    letI := reverseBraidedCategory (DrinfeldCenter.linearMonoidalCat k D.carrier)
    ((oppositeEndCat.toHom M).obj ((DrinfeldCenter.forget M.oppositeEndBimodule.carrier).obj
        (M.oppositeEndBimodule.functor.obj (z, w)))).toFunctor.obj m =
      (((DrinfeldCenter.forget C.carrier).obj z ⊙ₗ m) ⊙ᵣ
        (DrinfeldCenter.forget D.carrier).obj w : M.carrier) :=
  rfl

theorem endBimodule_tensor_obj (F G : M.endBimodule.carrier) (m : M.carrier) :
    ((endCat.toHom M).obj (F ⊗ G)).toFunctor.obj m =
      ((endCat.toHom M).obj F).toFunctor.obj (((endCat.toHom M).obj G).toFunctor.obj m) :=
  rfl

theorem oppositeEndBimodule_tensor_obj :
    letI := reverseBraidedCategory (DrinfeldCenter.linearMonoidalCat k C.carrier)
    letI := reverseBraidedCategory (DrinfeldCenter.linearMonoidalCat k D.carrier)
    ∀ (F G : M.oppositeEndBimodule.carrier) (m : M.carrier),
      ((oppositeEndCat.toHom M).obj (F ⊗ G)).toFunctor.obj m =
        ((oppositeEndCat.toHom M).obj G).toFunctor.obj
          (((oppositeEndCat.toHom M).obj F).toFunctor.obj m) :=
  fun _ _ _ => rfl

theorem endBimodule_braided (X X' : DrinfeldCenter C.carrier) (Y Y' : DrinfeldCenter D.carrier) :
    μ M.endCentreFunctor (X, Y) (X', Y') ≫
        M.endCentreFunctor.map (Prod.mkHom (β_ X' X).inv (β_ Y Y').hom) =
      (β_ (M.endCentreFunctor.obj (X, Y)) (M.endCentreFunctor.obj (X', Y'))).hom ≫
        μ M.endCentreFunctor (X', Y') (X, Y) :=
  M.endBimodule.isProdBraided X X' Y Y'

theorem reverse_forget_map_braiding (X Y : DrinfeldCenter C.carrier) :
    letI := reverseBraidedCategory (DrinfeldCenter C.carrier)
    (DrinfeldCenter.forget C.carrier).map (β_ X Y).hom =
      (DrinfeldCenter.halfBraiding Y ((DrinfeldCenter.forget C.carrier).obj X)).inv := by
  refine (IsIso.eq_inv_of_hom_inv_id
    (f := (DrinfeldCenter.halfBraiding Y ((DrinfeldCenter.forget C.carrier).obj X)).hom) ?_).trans
      (IsIso.Iso.inv_hom _)
  change (DrinfeldCenter.forget C.carrier).map (DrinfeldCenter.instBraidedCategory.braiding Y X).hom ≫
    (DrinfeldCenter.forget C.carrier).map
      (DrinfeldCenter.instBraidedCategory.braiding Y X).inv = 𝟙 _
  rw [← Functor.map_comp, Iso.hom_inv_id]
  exact (DrinfeldCenter.forget C.carrier).map_id _

theorem oppositeEndBimodule_braided (X X' : DrinfeldCenter C.carrier)
    (Y Y' : DrinfeldCenter D.carrier) :
    μ M.oppositeEndCentreFunctor (X, Y) (X', Y') ≫
        M.oppositeEndCentreFunctor.map (Prod.mkHom (β_ X X').hom (β_ Y' Y).inv) =
      (β_ (M.oppositeEndCentreFunctor.obj (X, Y)) (M.oppositeEndCentreFunctor.obj (X', Y'))).hom ≫
        μ M.oppositeEndCentreFunctor (X', Y') (X, Y) :=
  M.isProdBraided_oppositeEndCentreFunctor X X' Y Y'

theorem isEquivalent_endBimodule {N : FinBimodCat k C D} (h : M.IsEquivalent N) :
    M.endBimodule.IsEquivalent N.endBimodule :=
  h.endBimodule

theorem isEquivalent_oppositeEndBimodule {N : FinBimodCat k C D} (h : M.IsEquivalent N) :
    M.oppositeEndBimodule.IsEquivalent N.oppositeEndBimodule :=
  h.oppositeEndBimodule

theorem isEquivalent_endBimodule_regular (C : FinTensorCat.{w, v, v} k) :
    (regular C).endBimodule.IsEquivalent
      (CentralBimodule.identity (DrinfeldCenter.linearMonoidalCat k C.carrier)) :=
  FinBimodCat.isEquivalent_endBimodule_regular C

theorem oppositeEndBimodule_tensorator (a a' : Center C.carrier) (b b' : Center D.carrier)
    (m : M.carrier) :
    letI := reverseBraidedCategory (DrinfeldCenter.linearMonoidalCat k C.carrier)
    letI := reverseBraidedCategory (DrinfeldCenter.linearMonoidalCat k D.carrier)
    ((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget _).map
        (μ M.oppositeEndBimodule.functor (a, b) (a', b')))).1.app m =
      (BimoduleCategory.middleAssocIso a'.1 (a.1 ⊙ₗ m) b.1).inv ⊵ᵣ b'.1 ≫
        (((αₗ a'.1 a.1 m).inv ≫ (a'.2.β a.1).hom ⊵ₗ m) ⊵ᵣ b.1) ⊵ᵣ b'.1 ≫
          (αᵣ ((a.1 ⊗ a'.1) ⊙ₗ m) b.1 b'.1).inv :=
  μ_oppositeEndCentreFunctor_app M a a' b b' m

theorem endBimodule_tensorator (a a' : Center C.carrier) (b b' : Center D.carrier)
    (m : M.carrier) :
    ((endCat.toHom M).map ((DrinfeldCenter.forget M.endCat).map
        (μ M.endBimodule.functor (a, b) (a', b')))).1.app m =
      (BimoduleCategory.middleAssocIso a.1 (a'.1 ⊙ₗ m) b'.1).inv ⊵ᵣ b.1 ≫
        ((αₗ a.1 a'.1 m).inv ⊵ᵣ b'.1) ⊵ᵣ b.1 ≫ (αᵣ ((a.1 ⊗ a'.1) ⊙ₗ m) b'.1 b.1).inv ≫
          ((a.1 ⊗ a'.1) ⊙ₗ m) ⊴ᵣ (b.2.β b'.1).inv :=
  M.μ_endCentreFunctor_app a a' b b' m

/-- The toric code: the spaces graded by the group with two elements. -/
abbrev toric : FinTensorCat.{0, 0, 1} ℚ :=
  FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ)

theorem toric_oppositeEndBimodule_monodromy :
    letI := reverseBraidedCategory (DrinfeldCenter.linearMonoidalCat ℚ toric.carrier)
    ∃ b b' : DrinfeldCenter toric.carrier,
      (β_ ((regular toric).oppositeEndBimodule.functor.obj (𝟙_ _, b))
          ((regular toric).oppositeEndBimodule.functor.obj (𝟙_ _, b'))).hom ≫
        (β_ ((regular toric).oppositeEndBimodule.functor.obj (𝟙_ _, b'))
          ((regular toric).oppositeEndBimodule.functor.obj (𝟙_ _, b))).hom =
        (-1 : ℚ) • 𝟙 ((regular toric).oppositeEndBimodule.functor.obj (𝟙_ _, b) ⊗
          (regular toric).oppositeEndBimodule.functor.obj (𝟙_ _, b')) ∧
      𝟙 ((regular toric).oppositeEndBimodule.functor.obj (𝟙_ _, b) ⊗
          (regular toric).oppositeEndBimodule.functor.obj (𝟙_ _, b')) ≠ 0 := by
  obtain ⟨X, hs, -, hm, -, -, h⟩ := VecG.exists_toric_simples_drinfeldCenter ℚ two_ne_zero
  let b : DrinfeldCenter toric.carrier := X (1, 0)
  let b' : DrinfeldCenter toric.carrier := X (0, 1)
  let F := (regular toric).oppositeEndCentreFunctor
  let I := 𝟙_ (DrinfeldCenter toric.carrier)
  refine ⟨b, b', ?_, ?_⟩
  · change (β_ (F.obj (I, b)) (F.obj (I, b'))).hom ≫ (β_ (F.obj (I, b')) (F.obj (I, b))).hom =
      (-1 : ℚ) • 𝟙 (F.obj (I, b) ⊗ F.obj (I, b'))
    have h1 : μ F (I, b) (I, b') ≫ F.map (Prod.mkHom (β_ I I).hom (β_ b' b).inv) =
        (β_ (F.obj (I, b)) (F.obj (I, b'))).hom ≫ μ F (I, b') (I, b) :=
      (regular toric).isProdBraided_oppositeEndCentreFunctor I I b b'
    have h2 : μ F (I, b') (I, b) ≫ F.map (Prod.mkHom (β_ I I).hom (β_ b b').inv) =
        (β_ (F.obj (I, b')) (F.obj (I, b))).hom ≫ μ F (I, b) (I, b') :=
      (regular toric).isProdBraided_oppositeEndCentreFunctor I I b' b
    have hI : (β_ I I).hom ≫ (β_ I I).hom = 𝟙 (I ⊗ I) := by
      simp [I, ← unitors_equal]
    have hb : (β_ b' b).inv ≫ (β_ b b').inv = (-1 : ℚ) • 𝟙 (b ⊗ b') := by
      have hh : (β_ b b').hom ≫ (β_ b' b).hom = (-1 : ℚ) • 𝟙 (b ⊗ b') := h
      rw [← cancel_epi ((β_ b b').hom ≫ (β_ b' b).hom)]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
      rw [reassoc_of% hh, Linear.comp_smul, Category.comp_id, smul_smul, neg_one_mul, neg_neg, one_smul]
    have hF : F.map (Prod.mkHom ((β_ I I).hom ≫ (β_ I I).hom) ((β_ b' b).inv ≫ (β_ b b').inv)) =
        (-1 : ℚ) • 𝟙 (F.obj (I ⊗ I, b ⊗ b')) := by
      rw [hI, hb]
      have := (regular toric).linear_sectR_oppositeEndCentreFunctor (I ⊗ I)
      exact ((Prod.sectR (I ⊗ I) _ ⋙ F).map_smul (R := ℚ) (-1) (𝟙 (b ⊗ b'))).trans
        (congrArg _ ((Prod.sectR (I ⊗ I) _ ⋙ F).map_id _))
    rw [← cancel_mono (μ F (I, b) (I, b')), Category.assoc, ← h2, ← reassoc_of% h1,
      ← Functor.map_comp]
    exact (congrArg (μ F (I, b) (I, b') ≫ ·) hF).trans (by simp)
  · intro hz
    change 𝟙 (F.obj (I, b) ⊗ F.obj (I, b')) = 0 at hz
    have hz' : 𝟙 (F.obj (I ⊗ I, b ⊗ b')) = 0 := by
      change 𝟙 (F.obj ((I, b) ⊗ (I, b'))) = 0
      rw [← (Functor.Monoidal.μIso F (I, b) (I, b')).inv_hom_id]
      have e : (Functor.Monoidal.μIso F (I, b) (I, b')).hom = 0 := by
        rw [← Category.id_comp (Functor.Monoidal.μIso F (I, b) (I, b')).hom, hz, zero_comp]
      rw [e, comp_zero]
    have he := congrArg (fun t => ((oppositeEndCat.toHom (regular toric)).map
      ((DrinfeldCenter.forget _).map t)).1.app (𝟙_ toric.carrier)) hz'
    simp only [Functor.map_zero] at he
    let T := (DrinfeldCenter.forget toric.carrier).obj (b ⊗ b')
    let U := (DrinfeldCenter.forget toric.carrier).obj (I ⊗ I) ⊗ 𝟙_ toric.carrier
    have hT : IsZero (U ⊗ T) := (IsZero.iff_id_eq_zero _).2 he
    let e : U ⊗ T ≅ T :=
      whiskerRightIso (ρ_ _ ≪≫ λ_ (𝟙_ toric.carrier)) T ≪≫ λ_ T
    obtain ⟨i⟩ := hm (1, 0) (0, 1)
    have := hs ((1, 0) + (0, 1))
    have : Simple (X (1, 0) ⊗ X (0, 1)) := Simple.of_iso i.symm
    exact id_nonzero (X (1, 0) ⊗ X (0, 1))
      (DrinfeldCenter.hom_ext ((hT.of_iso e.symm).eq_of_src _ _))

/-- For the regular bimodule category the bimodule endofunctors, in either order of composition,
recover the centre as a monoidal category. -/
theorem oppositeEndBimodule_regular_carrier (C : FinTensorCat.{w, v, v} k) :
    letI := reverseBraidedCategory (DrinfeldCenter.linearMonoidalCat k C.carrier)
    ∃ (F : (regular C).oppositeEndBimodule.carrier ⥤ DrinfeldCenter C.carrier)
      (_ : F.Monoidal), F.IsEquivalence := by
  let Z : Type v := (DrinfeldCenter.linearMonoidalCat k C.carrier).carrier
  let R : ((regular C).oppositeEndCat.carrier)ᴹᵒᵖ ⥤
      (DrinfeldCenter.linearMonoidalCat k C.carrier).carrierᴹᵒᵖ :=
    regularEval C ⋙ mopFunctor (DrinfeldCenter.linearMonoidalCat k C.carrier).carrier
  let _ := regularEvalMonoidal C
  let E := regularEval C
  let T := mopFunctor (DrinfeldCenter.linearMonoidalCat k C.carrier).carrier
  let _ : R.Monoidal := @Functor.Monoidal.instComp _ _ _ _ _ _ _ _ _ E T inferInstance inferInstance
  have : T.IsEquivalence := (MonoidalOpposite.mopEquiv _).isEquivalence_functor
  have : R.IsEquivalence := @Functor.isEquivalence_trans _ _ _ _ _ _ E T inferInstance inferInstance
  exact ⟨R.unmopLift, R.unmopLiftMonoidal, inferInstanceAs R.unmopLift.IsEquivalence⟩

/-- The factor `Z(D)` of `oppositeEndBimodule` inverts a scalar self-braiding. -/
theorem oppositeEndBimodule_selfBraiding_right (b : DrinfeldCenter D.carrier) (q : kˣ)
    (h : (β_ b b).hom = (q : k) • 𝟙 (b ⊗ b)) :
    letI := reverseBraidedCategory (DrinfeldCenter.linearMonoidalCat k C.carrier)
    letI := reverseBraidedCategory (DrinfeldCenter.linearMonoidalCat k D.carrier)
    (β_ (M.oppositeEndBimodule.functor.obj (𝟙_ _, b))
        (M.oppositeEndBimodule.functor.obj (𝟙_ _, b))).hom =
      ((q⁻¹ : kˣ) : k) • 𝟙 (M.oppositeEndBimodule.functor.obj (𝟙_ _, b) ⊗
        M.oppositeEndBimodule.functor.obj (𝟙_ _, b)) := by
  let F := M.oppositeEndCentreFunctor
  let I := 𝟙_ (DrinfeldCenter C.carrier)
  change (β_ (F.obj (I, b)) (F.obj (I, b))).hom =
    ((q⁻¹ : kˣ) : k) • 𝟙 (F.obj (I, b) ⊗ F.obj (I, b))
  have h1 : μ F (I, b) (I, b) ≫ F.map (Prod.mkHom (β_ I I).hom (β_ b b).inv) =
      (β_ (F.obj (I, b)) (F.obj (I, b))).hom ≫ μ F (I, b) (I, b) :=
    M.isProdBraided_oppositeEndCentreFunctor I I b b
  have hI : (β_ I I).hom = 𝟙 (I ⊗ I) := by
    simp [I, ← unitors_equal]
  have hb : (β_ b b).inv = ((q⁻¹ : kˣ) : k) • 𝟙 (b ⊗ b) := by
    rw [← cancel_epi (β_ b b).hom, Iso.hom_inv_id, h, Linear.smul_comp, Category.id_comp,
      smul_smul, Units.mul_inv, one_smul]
  have hF : F.map (Prod.mkHom (β_ I I).hom (β_ b b).inv) =
      ((q⁻¹ : kˣ) : k) • 𝟙 (F.obj (I ⊗ I, b ⊗ b)) := by
    rw [hI, hb]
    have := M.linear_sectR_oppositeEndCentreFunctor (I ⊗ I)
    exact ((Prod.sectR (I ⊗ I) _ ⋙ F).map_smul ((q⁻¹ : kˣ) : k) (𝟙 (b ⊗ b))).trans
      (congrArg _ ((Prod.sectR (I ⊗ I) _ ⋙ F).map_id _))
  rw [← cancel_mono (μ F (I, b) (I, b)), ← h1, hF]
  simp

/-- The factor `Z(C)` of `oppositeEndBimodule` keeps a scalar self-braiding. -/
theorem oppositeEndBimodule_selfBraiding_left (a : DrinfeldCenter C.carrier) (q : k)
    (h : (β_ a a).hom = q • 𝟙 (a ⊗ a)) :
    letI := reverseBraidedCategory (DrinfeldCenter.linearMonoidalCat k C.carrier)
    letI := reverseBraidedCategory (DrinfeldCenter.linearMonoidalCat k D.carrier)
    (β_ (M.oppositeEndBimodule.functor.obj (a, 𝟙_ _))
        (M.oppositeEndBimodule.functor.obj (a, 𝟙_ _))).hom =
      q • 𝟙 (M.oppositeEndBimodule.functor.obj (a, 𝟙_ _) ⊗
        M.oppositeEndBimodule.functor.obj (a, 𝟙_ _)) := by
  let F := M.oppositeEndCentreFunctor
  let I := 𝟙_ (DrinfeldCenter D.carrier)
  change (β_ (F.obj (a, I)) (F.obj (a, I))).hom = q • 𝟙 (F.obj (a, I) ⊗ F.obj (a, I))
  have h1 : μ F (a, I) (a, I) ≫ F.map (Prod.mkHom (β_ a a).hom (β_ I I).inv) =
      (β_ (F.obj (a, I)) (F.obj (a, I))).hom ≫ μ F (a, I) (a, I) :=
    M.isProdBraided_oppositeEndCentreFunctor a a I I
  have hI : (β_ I I).inv = 𝟙 (I ⊗ I) := by
    rw [← cancel_epi (β_ I I).hom, Iso.hom_inv_id]
    simp [I, ← unitors_equal]
  have hF : F.map (Prod.mkHom (β_ a a).hom (β_ I I).inv) =
      q • 𝟙 (F.obj (a ⊗ a, I ⊗ I)) := by
    rw [hI, h]
    have := M.linear_sectL_oppositeEndCentreFunctor (I ⊗ I)
    exact ((Prod.sectL _ (I ⊗ I) ⋙ F).map_smul q (𝟙 (a ⊗ a))).trans
      (congrArg _ ((Prod.sectL _ (I ⊗ I) ⋙ F).map_id _))
  rw [← cancel_mono (μ F (a, I) (a, I)), ← h1, hF]
  simp

/-- The two orders of composition on the factor `Z(D)`: the tensorator of `endBimodule` at
`b`, `b'` is that of `oppositeEndBimodule` at `b'`, `b` followed by the inverse braiding. -/
theorem endBimodule_tensorator_opposite (b b' : Center D.carrier) (m : M.carrier) :
    ((endCat.toHom M).map ((DrinfeldCenter.forget M.endCat).map
        (μ M.endBimodule.functor (𝟙_ (Center C.carrier), b) (𝟙_ _, b')))).1.app m =
      (letI := reverseBraidedCategory (DrinfeldCenter.linearMonoidalCat k C.carrier);
        letI := reverseBraidedCategory (DrinfeldCenter.linearMonoidalCat k D.carrier);
        ((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget _).map
          (μ M.oppositeEndBimodule.functor (𝟙_ (Center C.carrier), b') (𝟙_ _, b)))).1.app m) ≫
        (((𝟙_ (Center C.carrier)).1 ⊗ (𝟙_ (Center C.carrier)).1) ⊙ₗ m) ⊴ᵣ (b.2.β b'.1).inv := by
  refine (endBimodule_tensorator M _ _ b b' m).trans (Eq.trans ?_
    (congrArg (· ≫ _) (oppositeEndBimodule_tensorator M _ _ b' b m)).symm)
  have h : ((𝟙_ (Center C.carrier)).2.β (𝟙_ (Center C.carrier)).1).hom = 𝟙 _ := by
    change (λ_ (𝟙_ C.carrier)).hom ≫ (ρ_ (𝟙_ C.carrier)).inv = _
    rw [unitors_equal, Iso.hom_inv_id]
    rfl
  refine Eq.trans ?_
    (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm)
  refine congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·) (congrArg (fun t => (t ⊵ᵣ b'.1) ⊵ᵣ b.1) ?_) rfl)
  exact ((congrArg (fun t => _ ≫ t ⊵ₗ m) h).trans
    ((congrArg (_ ≫ ·) (MonoidalLeftAction.id_actionHomLeft _ _)).trans (Category.comp_id _))).symm

/-- The semion category. -/
abbrev semionFin : FinTensorCat.{0, 0, 1} ℂ :=
  FinTensorCat.vecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)

/-- The semion, whose self-braiding is `i`, has in the second factor of `oppositeEndBimodule`
the self-braiding `-i`. -/
theorem semion_oppositeEndBimodule :
    letI := reverseBraidedCategory (DrinfeldCenter.linearMonoidalCat ℂ semionFin.carrier)
    ∃ b : DrinfeldCenter semionFin.carrier,
      (β_ b b).hom = Complex.I • 𝟙 (b ⊗ b) ∧
      (β_ ((regular semionFin).oppositeEndBimodule.functor.obj (𝟙_ _, b))
          ((regular semionFin).oppositeEndBimodule.functor.obj (𝟙_ _, b))).hom =
        (-Complex.I) • 𝟙 ((regular semionFin).oppositeEndBimodule.functor.obj (𝟙_ _, b) ⊗
          (regular semionFin).oppositeEndBimodule.functor.obj (𝟙_ _, b)) := by
  let V := VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)
  let g : V := VecG.single ℂ _ VecG.genTwo
  let b : DrinfeldCenter semionFin.carrier := (DrinfeldCenter.ofBraided V).obj g
  have hb : (β_ b b).hom = Complex.I • 𝟙 (b ⊗ b) := by
    apply DrinfeldCenter.hom_ext
    rw [DrinfeldCenter.forget_map_braiding_hom]
    change (β_ g g).hom = Complex.I • 𝟙 (g ⊗ g)
    apply VecG.hom_ext
    intro i j
    rw [VecG.mat_smul, Matrix.smul_apply, VecG.mat_id, Matrix.one_apply, smul_eq_mul]
    obtain ⟨⟨⟩, ⟨⟩⟩ := i
    obtain ⟨⟨⟩, ⟨⟩⟩ := j
    change VecG.mat (VecG.braidingIso _ g g).hom _ _ = _
    rw [VecG.braidingIso_hom]
    simp [g, VecG.mat_mono_apply, VecG.semion_braid, VecG.imagUnit, Equiv.prodComm]
  refine ⟨b, hb, ?_⟩
  have hi : ((VecG.imagUnit⁻¹ : ℂˣ) : ℂ) = -Complex.I := by simp [VecG.imagUnit]
  rw [← hi]
  exact oppositeEndBimodule_selfBraiding_right (regular semionFin) b VecG.imagUnit hb

/-- Value. For the spaces graded by the group with two elements, at two central objects with
double braiding `-1` the tensorator of `endBimodule` is minus the composite of the associators
with the other crossing. -/
theorem toric_endBimodule_tensorator :
    ∃ b b' : Center toric.carrier, 𝟙 (b'.1 ⊗ b.1) ≠ 0 ∧
      ((endCat.toHom (regular toric)).map ((DrinfeldCenter.forget _).map
          (μ (regular toric).endBimodule.functor (𝟙_ _, b) (𝟙_ _, b')))).1.app (𝟙_ toric.carrier) =
        (-1 : ℚ) • ((BimoduleCategory.middleAssocIso (𝟙_ (Center toric.carrier)).1
            ((𝟙_ (Center toric.carrier)).1 ⊙ₗ 𝟙_ toric.carrier) b'.1).inv ⊵ᵣ b.1 ≫
          ((αₗ (𝟙_ (Center toric.carrier)).1 (𝟙_ (Center toric.carrier)).1
              (𝟙_ toric.carrier)).inv ⊵ᵣ b'.1) ⊵ᵣ b.1 ≫
            (αᵣ (((𝟙_ (Center toric.carrier)).1 ⊗ (𝟙_ (Center toric.carrier)).1) ⊙ₗ
              𝟙_ toric.carrier) b'.1 b.1).inv ≫
              (((𝟙_ (Center toric.carrier)).1 ⊗ (𝟙_ (Center toric.carrier)).1) ⊙ₗ
                𝟙_ toric.carrier) ⊴ᵣ (b'.2.β b.1).hom) := by
  obtain ⟨X, hs, -, hm, -, -, h⟩ := VecG.exists_toric_simples_drinfeldCenter ℚ two_ne_zero
  obtain ⟨i⟩ := hm (0, 1) (1, 0)
  have := hs ((0, 1) + (1, 0))
  have : Simple (X (0, 1) ⊗ X (1, 0)) := Simple.of_iso i.symm
  refine ⟨X (1, 0), X (0, 1), fun h0 => id_nonzero (X (0, 1) ⊗ X (1, 0))
    (DrinfeldCenter.hom_ext h0), ?_⟩
  refine (endBimodule_tensorator (regular toric) _ _ _ _ _).trans ?_
  have hc : (β_ (X (1, 0)) (X (0, 1))).inv =
      (-1 : ℚ) • (β_ (X (0, 1)) (X (1, 0))).hom := by
    rw [← cancel_epi (β_ (X (1, 0)) (X (0, 1))).hom, Iso.hom_inv_id, Linear.comp_smul, h,
      smul_smul, neg_one_mul, neg_neg, one_smul]
  have hc' : ((X (1, 0)).2.β (X (0, 1)).1).inv =
      (-1 : ℚ) • ((X (0, 1)).2.β (X (1, 0)).1).hom :=
    (DrinfeldCenter.forget_map_braiding_inv _ _).symm.trans
      ((congrArg (DrinfeldCenter.forget _).map hc).trans (Functor.map_smul _ _ _))
  simp only [← Linear.comp_smul]
  congr 3
  change _ ◁ _ = (-1 : ℚ) • _ ◁ _
  exact (congrArg (_ ◁ ·) hc').trans (MonoidalLinear.whiskerLeft_smul _ _ _)

theorem not_isZero_unit_vect : ¬ IsZero (𝟙_ (FinTensorCat.vect ℚ).carrier) := fun h =>
  (one_ne_zero : (1 : ℚ) ≠ 0)
    (congrArg (fun f => f.hom.hom (1 : ℚ)) ((IsZero.iff_id_eq_zero (𝟙_ (FGModuleCat ℚ))).1 h))

/-- The zero space as a central object. -/
def zeroCentral : DrinfeldCenter (FinTensorCat.vect ℚ).carrier :=
  let O : (FinTensorCat.vect ℚ).carrier := FGModuleCat.of ℚ PUnit
  have hO : IsZero O := (IsZero.iff_id_eq_zero _).2 (FGModuleCat.hom_ext (Subsingleton.elim _ _))
  have hl : ∀ U : (FinTensorCat.vect ℚ).carrier, IsZero (O ⊗ U) := fun U =>
    have := ((FinTensorCat.vect ℚ).tensor_bilinear.2 U).1
    ((curriedTensor (FinTensorCat.vect ℚ).carrier).flip.obj U).map_isZero hO
  have hr : ∀ U : (FinTensorCat.vect ℚ).carrier, IsZero (U ⊗ O) := fun U =>
    have := ((FinTensorCat.vect ℚ).tensor_bilinear.1 U).1
    (tensorLeft U).map_isZero hO
  DrinfeldCenter.mk O
    { β := fun U => (hl U).iso (hr U)
      monoidal := fun _ _ => (hl _).eq_of_src _ _
      naturality := fun _ => (hl _).eq_of_src _ _ }

theorem isZero_zeroCentral :
    IsZero ((DrinfeldCenter.forget (FinTensorCat.vect ℚ).carrier).obj zeroCentral) := by
  change IsZero (FGModuleCat.of ℚ PUnit)
  exact (IsZero.iff_id_eq_zero _).2 (FGModuleCat.hom_ext (Subsingleton.elim _ _))

theorem vect_endBimodule_carrier :
    ∃ X Y : (regular (FinTensorCat.vect ℚ)).endBimodule.carrier, IsEmpty (X ≅ Y) := by
  refine ⟨𝟙_ _, (DrinfeldCenter.forget _).obj
    ((regular (FinTensorCat.vect ℚ)).endBimodule.functor.obj (zeroCentral, 𝟙_ _)), ⟨fun i => ?_⟩⟩
  let j := (endCat.toHom _).mapIso i
  have := ((regular (FinTensorCat.vect ℚ)).leftAction_bilinear.2 (𝟙_ (FGModuleCat ℚ))).1
  have := ((regular (FinTensorCat.vect ℚ)).rightAction_bilinear.1
    ((DrinfeldCenter.forget (FinTensorCat.vect ℚ).carrier).obj (𝟙_ _))).1
  refine not_isZero_unit_vect (IsZero.of_iso ?_ (⟨j.hom.1.app (𝟙_ (FGModuleCat ℚ)),
    j.inv.1.app (𝟙_ (FGModuleCat ℚ)),
    congrArg (fun t => t.1.app (𝟙_ (FGModuleCat ℚ))) j.hom_inv_id,
    congrArg (fun t => t.1.app (𝟙_ (FGModuleCat ℚ))) j.inv_hom_id⟩ :
      ((endCat.toHom _).obj (𝟙_ (regular (FinTensorCat.vect ℚ)).endCat)).toFunctor.obj
        (𝟙_ (FGModuleCat ℚ)) ≅ _))
  exact (actionRight (regular (FinTensorCat.vect ℚ)).carrier _).map_isZero
    (((MonoidalLeftAction.curriedAction _ (regular (FinTensorCat.vect ℚ)).carrier).flip.obj
      (𝟙_ (FGModuleCat ℚ))).map_isZero isZero_zeroCentral)

theorem vect_oppositeEndBimodule_carrier :
    letI := reverseBraidedCategory
      (DrinfeldCenter.linearMonoidalCat ℚ (FinTensorCat.vect ℚ).carrier)
    ∃ X Y : (regular (FinTensorCat.vect ℚ)).oppositeEndBimodule.carrier, IsEmpty (X ≅ Y) := by
  letI := reverseBraidedCategory
    (DrinfeldCenter.linearMonoidalCat ℚ (FinTensorCat.vect ℚ).carrier)
  refine ⟨𝟙_ _, (DrinfeldCenter.forget _).obj
    ((regular (FinTensorCat.vect ℚ)).oppositeEndBimodule.functor.obj (zeroCentral, 𝟙_ _)),
      ⟨fun i => ?_⟩⟩
  let j := (oppositeEndCat.toHom _).mapIso i
  have := ((regular (FinTensorCat.vect ℚ)).leftAction_bilinear.2 (𝟙_ (FGModuleCat ℚ))).1
  have := ((regular (FinTensorCat.vect ℚ)).rightAction_bilinear.1
    ((DrinfeldCenter.forget (FinTensorCat.vect ℚ).carrier).obj (𝟙_ _))).1
  refine not_isZero_unit_vect (IsZero.of_iso ?_ (⟨j.hom.1.app (𝟙_ (FGModuleCat ℚ)),
    j.inv.1.app (𝟙_ (FGModuleCat ℚ)),
    congrArg (fun t => t.1.app (𝟙_ (FGModuleCat ℚ))) j.hom_inv_id,
    congrArg (fun t => t.1.app (𝟙_ (FGModuleCat ℚ))) j.inv_hom_id⟩ :
      ((oppositeEndCat.toHom _).obj
        (𝟙_ (regular (FinTensorCat.vect ℚ)).oppositeEndCat)).toFunctor.obj
        (𝟙_ (FGModuleCat ℚ)) ≅ _))
  exact (actionRight (regular (FinTensorCat.vect ℚ)).carrier _).map_isZero
    (((MonoidalLeftAction.curriedAction _ (regular (FinTensorCat.vect ℚ)).carrier).flip.obj
      (𝟙_ (FGModuleCat ℚ))).map_isZero isZero_zeroCentral)

end TensorCat.BimoduleEndBimoduleSanity

end
