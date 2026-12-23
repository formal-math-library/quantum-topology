/-
Tests for the functor to the centre of the monoidal opposite.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.DrinfeldCenter.Forget
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.RegularEndEquiv
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.ToricCenter
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.TensorCat.DrinfeldCenter.MonoidalOpposite
import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.TensorCat.TC.Bicategory
import Canon.TensorCat.TC.Vect

/-!
# Tests for the functor to the centre of the monoidal opposite

* `toMonoidalOpposite` keeps objects and morphisms, inverts the half-braidings and has the
  inverse braiding as tensorator; for the toric code this is not the braiding. It is an
  equivalence and carries the reversed braiding to the braiding. A braiding used as half-braiding
  goes to the inverse braiding, which is not the braiding of the monoidal opposite. (In the
  opposite a half-braiding of `X` at `U` runs from `U ⊗ X` to `X ⊗ U`, so it has to be inverted.)
* It carries duals to duals: the centre of a finite tensor category is rigid, and so are the
  images. The centre is also the category of bimodule endofunctors of the category.
* The semion, with self-braiding `i`, has `-i` in the centre of the opposite.
-/

noncomputable section

namespace TensorCat.BimoduleEndCentreSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal

universe w v u

section Opposite

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

theorem toMonoidalOpposite_obj (X : DrinfeldCenter A) :
    ((DrinfeldCenter.forget Aᴹᵒᵖ).obj ((DrinfeldCenter.toMonoidalOpposite A).obj X)).unmop =
      (DrinfeldCenter.forget A).obj X :=
  rfl

theorem toMonoidalOpposite_map {X Y : DrinfeldCenter A} (f : X ⟶ Y) :
    ((DrinfeldCenter.forget Aᴹᵒᵖ).map ((DrinfeldCenter.toMonoidalOpposite A).map f)).unmop =
      (DrinfeldCenter.forget A).map f :=
  rfl

theorem toMonoidalOpposite_halfBraiding (X : DrinfeldCenter A) (U : A) :
    (DrinfeldCenter.halfBraiding ((DrinfeldCenter.toMonoidalOpposite A).obj X)
        (MonoidalOpposite.mop U)).hom.unmop =
      (DrinfeldCenter.halfBraiding X U).inv :=
  rfl

theorem toMonoidalOpposite_tensorator (X Y : DrinfeldCenter A) :
    ((DrinfeldCenter.forget Aᴹᵒᵖ).map (μ (DrinfeldCenter.toMonoidalOpposite A) X Y)).unmop =
      (DrinfeldCenter.forget A).map (β_ X Y).inv :=
  Category.id_comp _

theorem toMonoidalOpposite_faithful : (DrinfeldCenter.toMonoidalOpposite A).Faithful where
  map_injective {X Y} f g h := DrinfeldCenter.hom_ext (by
    rw [← toMonoidalOpposite_map f, ← toMonoidalOpposite_map g, h])

theorem toMonoidalOpposite_isEquivalence : (DrinfeldCenter.toMonoidalOpposite A).IsEquivalence :=
  (DrinfeldCenter.mopEquivalence A).isEquivalence_functor

theorem toMonoidalOpposite_braided (X Y : DrinfeldCenter A) :
    μ (DrinfeldCenter.toMonoidalOpposite A) X Y ≫
        (DrinfeldCenter.toMonoidalOpposite A).map (β_ Y X).inv =
      (β_ ((DrinfeldCenter.toMonoidalOpposite A).obj X)
          ((DrinfeldCenter.toMonoidalOpposite A).obj Y)).hom ≫
        μ (DrinfeldCenter.toMonoidalOpposite A) Y X :=
  DrinfeldCenter.μ_toMonoidalOpposite_map_braiding A X Y

theorem toMonoidalOpposite_tensorator_not_braiding :
    ∃ X Y : DrinfeldCenter
        (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ)),
      ((DrinfeldCenter.forget _).map (μ (DrinfeldCenter.toMonoidalOpposite _) X Y)).unmop ≠
        (DrinfeldCenter.forget _).map (β_ Y X).hom := by
  obtain ⟨X, hs, -, hm, -, -, h⟩ := VecG.exists_toric_simples_drinfeldCenter ℚ two_ne_zero
  refine ⟨X (1, 0), X (0, 1), fun e => ?_⟩
  have e₂ : (β_ (X (1, 0)) (X (0, 1))).inv = (β_ (X (0, 1)) (X (1, 0))).hom :=
    DrinfeldCenter.hom_ext ((toMonoidalOpposite_tensorator _ _).symm.trans e)
  rw [← e₂, Iso.hom_inv_id] at h
  obtain ⟨i⟩ := hm (1, 0) (0, 1)
  have := hs ((1, 0) + (0, 1))
  have : Simple (X (1, 0) ⊗ X (0, 1)) := Simple.of_iso i.symm
  have e' : (2 : ℚ) • 𝟙 (X (1, 0) ⊗ X (0, 1)) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    rw [neg_one_smul, neg_add_cancel]
  exact id_nonzero _ ((smul_eq_zero.1 e').resolve_left two_ne_zero)

/-- The data determine `toMonoidalOpposite`: a functor to the centre of the opposite that keeps
the underlying objects and inverts the half-braidings is isomorphic to it. -/
theorem nonempty_iso_toMonoidalOpposite (F : DrinfeldCenter A ⥤ DrinfeldCenter Aᴹᵒᵖ)
    (e : F ⋙ DrinfeldCenter.forget Aᴹᵒᵖ ≅
      DrinfeldCenter.toMonoidalOpposite A ⋙ DrinfeldCenter.forget Aᴹᵒᵖ)
    (h : ∀ (X : DrinfeldCenter A) (U : A),
      (DrinfeldCenter.halfBraiding (F.obj X) (MonoidalOpposite.mop U)).hom.unmop ≫
          (e.hom.app X).unmop ▷ U =
        U ◁ (e.hom.app X).unmop ≫ (DrinfeldCenter.halfBraiding X U).inv) :
    Nonempty (F ≅ DrinfeldCenter.toMonoidalOpposite A) := by
  let f : ∀ X, F.obj X ⟶ (DrinfeldCenter.toMonoidalOpposite A).obj X := fun X =>
    DrinfeldCenter.homMk (e.hom.app X) fun U => Quiver.Hom.unmop_inj (h X U.unmop).symm
  have : ∀ X, IsIso (f X) := fun X =>
    haveI : IsIso ((DrinfeldCenter.forget _).map (f X)) :=
      inferInstanceAs (IsIso (e.app X).hom)
    isIso_of_reflects_iso (f X) (DrinfeldCenter.forget _)
  exact ⟨NatIso.ofComponents (fun X => asIso (f X)) fun g =>
    DrinfeldCenter.hom_ext (by
      rw [Functor.map_comp, Functor.map_comp]
      exact e.hom.naturality g)⟩

theorem toMonoidalOpposite_exactPairing
    (X Y : DrinfeldCenter A) [ExactPairing X Y] :
    Nonempty (ExactPairing ((DrinfeldCenter.toMonoidalOpposite A).obj X)
      ((DrinfeldCenter.toMonoidalOpposite A).obj Y)) :=
  ⟨Functor.Monoidal.mapExactPairing (DrinfeldCenter.toMonoidalOpposite A) X Y⟩

end Opposite

/-- The toric code. -/
abbrev toric : FinTensorCat.{0, 0, 1} ℚ :=
  FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ)

/-- The braiding of the toric code is not its reverse. -/
theorem toric_braiding_ne_reversed :
    ∃ a b : DrinfeldCenter toric.carrier, (β_ a b).hom ≠ (β_ b a).inv := by
  obtain ⟨X, hs, -, hm, -, -, h⟩ := VecG.exists_toric_simples_drinfeldCenter ℚ two_ne_zero
  refine ⟨X (1, 0), X (0, 1), fun e => ?_⟩
  replace h := ((congrArg (· ≫ (β_ (X (0, 1)) (X (1, 0))).hom) e).trans
    (Iso.inv_hom_id _)).symm.trans h
  obtain ⟨i⟩ := hm (1, 0) (0, 1)
  have := hs ((1, 0) + (0, 1))
  have : Simple (X (1, 0) ⊗ X (0, 1)) := Simple.of_iso i.symm
  have e₃ : (2 : ℚ) • 𝟙 (X (1, 0) ⊗ X (0, 1)) = 0 :=
    ((two_smul _ _).trans (congrArg (· + 𝟙 (X (1, 0) ⊗ X (0, 1))) h)).trans (by simp)
  exact id_nonzero _ ((smul_eq_zero.1 e₃).resolve_left two_ne_zero)

/-- For a braided category, here the toric code, the central object `X` with its braiding goes to
`X` with the inverse braiding `c_{X,U}⁻¹`, which is not the braiding `c_{U,X}` of the monoidal
opposite. -/
theorem toMonoidalOpposite_ofBraided_toric :
    (∀ X U : DrinfeldCenter toric.carrier,
      (DrinfeldCenter.halfBraiding ((DrinfeldCenter.toMonoidalOpposite _).obj
          ((Center.ofBraided _).obj X)) (MonoidalOpposite.mop U)).hom.unmop = (β_ X U).inv) ∧
    ∃ X U : DrinfeldCenter toric.carrier,
      (DrinfeldCenter.halfBraiding ((DrinfeldCenter.toMonoidalOpposite _).obj
          ((Center.ofBraided _).obj X)) (MonoidalOpposite.mop U)).hom.unmop ≠ (β_ U X).hom := by
  refine ⟨fun X U => rfl, ?_⟩
  obtain ⟨a, b, hab⟩ := toric_braiding_ne_reversed
  refine ⟨a, b, fun e => hab ?_⟩
  change (β_ a b).inv = (β_ b a).hom at e
  rw [← cancel_mono (β_ b a).hom, Iso.inv_hom_id, ← e, Iso.hom_inv_id]

/-- The graded spaces of the semion. -/
abbrev semion : FinTensorCat.{0, 0, 1} ℂ :=
  FinTensorCat.vecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)

theorem exists_semion : ∃ b : DrinfeldCenter semion.carrier,
    (β_ b b).hom = Complex.I • 𝟙 (b ⊗ b) ∧
      ¬ IsZero ((DrinfeldCenter.forget semion.carrier).obj b) := by
  let V := VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)
  let g : V := VecG.single ℂ _ VecG.genTwo
  let b : DrinfeldCenter semion.carrier := (DrinfeldCenter.ofBraided V).obj g
  refine ⟨b, ?_, fun h => ?_⟩
  · apply DrinfeldCenter.hom_ext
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
  · have hg : IsZero g := h
    have e := congrArg (fun f => VecG.mat f PUnit.unit PUnit.unit) (hg.eq_of_src (𝟙 g) 0)
    rw [VecG.mat_id, VecG.mat_zero] at e
    simp at e

/-- Each object of the centre with self-braiding `i` has tensorator `-i`. -/
theorem semion_tensorator (b : DrinfeldCenter semion.carrier)
    (hb : (β_ b b).hom = Complex.I • 𝟙 (b ⊗ b)) :
    ((DrinfeldCenter.forget _).map (μ (DrinfeldCenter.toMonoidalOpposite _) b b)).unmop =
      (-Complex.I) • 𝟙 ((DrinfeldCenter.forget semion.carrier).obj b ⊗
        (DrinfeldCenter.forget semion.carrier).obj b) := by
  have hi : (β_ b b).inv = (-Complex.I) • 𝟙 (b ⊗ b) := by
    rw [← cancel_epi (β_ b b).hom, Iso.hom_inv_id, hb, Linear.smul_comp, Category.id_comp,
      smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hi' := congrArg (DrinfeldCenter.forget semion.carrier).map hi
  rw [Functor.map_smul, CategoryTheory.Functor.map_id] at hi'
  exact (toMonoidalOpposite_tensorator b b).trans hi'

theorem semion_toMonoidalOpposite :
    ∃ b : DrinfeldCenter semion.carrier, (β_ b b).hom = Complex.I • 𝟙 (b ⊗ b) ∧
      ¬ IsZero ((DrinfeldCenter.forget semion.carrier).obj b) ∧
      ((DrinfeldCenter.forget _).map (β_ ((DrinfeldCenter.toMonoidalOpposite _).obj b)
          ((DrinfeldCenter.toMonoidalOpposite _).obj b)).hom).unmop =
        (-Complex.I) • 𝟙 ((DrinfeldCenter.forget semion.carrier).obj b ⊗
          (DrinfeldCenter.forget semion.carrier).obj b) := by
  obtain ⟨b, hb, hne⟩ := exists_semion
  exact ⟨b, hb, hne, (DrinfeldCenter.forget_map_braiding_inv _ _).symm.trans
    ((toMonoidalOpposite_tensorator b b).symm.trans (semion_tensorator b hb))⟩

/-- The centre of a finite tensor category is rigid, and so its image in the centre of the
opposite is. -/
theorem toMonoidalOpposite_rigid {k : Type w} [Field k] (C : FinTensorCat.{w, v, u} k)
    (X : DrinfeldCenter C.carrier) :
    ∃ Y Z : DrinfeldCenter C.carrier,
      Nonempty (ExactPairing X Y) ∧ Nonempty (ExactPairing Z X) ∧
      Nonempty (ExactPairing ((DrinfeldCenter.toMonoidalOpposite C.carrier).obj X)
        ((DrinfeldCenter.toMonoidalOpposite C.carrier).obj Y)) ∧
      Nonempty (ExactPairing ((DrinfeldCenter.toMonoidalOpposite C.carrier).obj Z)
        ((DrinfeldCenter.toMonoidalOpposite C.carrier).obj X)) := by
  obtain ⟨r⟩ := C.rigid
  let _ := r
  exact ⟨Xᘁ, ᘁX, ⟨inferInstance⟩, ⟨inferInstance⟩, toMonoidalOpposite_exactPairing X _, toMonoidalOpposite_exactPairing _ X⟩

/-- The centre of the opposite is, through `toMonoidalOpposite`, the category of bimodule
endofunctors of `C` as the centre of `C` is. -/
theorem toMonoidalOpposite_endofunctors {k : Type w} [Field k] (C : FinTensorCat.{w, v, u} k) :
    (DrinfeldCenter.toMonoidalOpposite C.carrier).IsEquivalence ∧
      Nonempty (DrinfeldCenter C.carrierᴹᵒᵖ ≌
        (FinBimodCat.regular C ⟶ FinBimodCat.regular C)) := by
  have : ∀ X : C.carrier, PreservesFiniteColimits (tensorLeft X) := fun X =>
    (C.tensor_bilinear.1 X).2.2
  have := toMonoidalOpposite_isEquivalence (A := C.carrier)
  exact ⟨this, ⟨(DrinfeldCenter.toMonoidalOpposite C.carrier).asEquivalence.symm.trans
    (RegularEnd.equivalence (k := k) (C := C.carrier))⟩⟩

end TensorCat.BimoduleEndCentreSanity

end
