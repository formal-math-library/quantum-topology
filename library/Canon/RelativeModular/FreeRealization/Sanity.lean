/-
Tests of free realisations of abelian groups.
-/
import Canon.Lemmas.ComplementaryLemmas.RelativeModular.GradedLines
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.ModifiedTrace.BraidClosure
import Canon.Lemmas.FurtherNotions.InvertibleObject
import Canon.Lemmas.FurtherNotions.TwistTrace
import Canon.Lemmas.FurtherNotions.UnrolledPeriodicity
import Canon.Lemmas.RelativeModular.Pointed
import Canon.RelativeModular.FreeRealization

/-!
# Tests of `RelativeModular.IsFreeRealization`

* The objects `ε t` are multiplicative, and their braidings with themselves are trivial. Tensoring
  with one of them is fully faithful and keeps simple objects simple, which is Lemma 4.1 of the
  source, and the group acts freely on the isomorphism classes of simple objects. An element of
  finite order cannot move every direct sum of simple objects.
* In every ribbon category the unit object realises the trivial group.
* Lines: all the free realisations by lines, for any bicharacter and any twist.
* Every abelian group, with torsion or without, has a free realisation in a category with direct
  sums: the one-dimensional graded vector spaces.
* The source's example: the one-dimensional weight modules of the unrolled quantum group of `sl(2)`.
-/

namespace RelativeModular.FreeRealizationSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

noncomputable section

section General

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Z : Type*}
  [AddCommGroup Z] {ε : Z → C}

/-- Property. The object `ε 0` is the unit object and `ε s ⊗ ε t` is `ε (s + t)`. -/
theorem nonempty_iso (h : IsFreeRealization k θ ε) :
    Nonempty (ε 0 ≅ 𝟙_ C) ∧ ∀ s t, Nonempty (ε s ⊗ ε t ≅ ε (s + t)) := by
  obtain ⟨_⟩ := h.monoidal
  exact ⟨⟨(Functor.Monoidal.εIso (Discrete.functor ε)).symm⟩,
    fun s t => ⟨Functor.Monoidal.μIso (Discrete.functor ε) ⟨s⟩ ⟨t⟩⟩⟩

/-- The objects `ε t` are invertible. -/
theorem nonempty_neg_iso (h : IsFreeRealization k θ ε) (t : Z) :
    Nonempty (ε t ⊗ ε (-t) ≅ 𝟙_ C) := by
  obtain ⟨⟨e⟩, hadd⟩ := nonempty_iso h
  exact ⟨(hadd t (-t)).some ≪≫ eqToIso (congrArg ε (add_neg_cancel t)) ≪≫ e⟩

/-- Property, Lemma 4.1 of the source. The morphisms between two objects are those between their
tensor products with `ε t`. -/
theorem bijective_whiskerRight (h : IsFreeRealization k θ ε) (t : Z) (V W : C) :
    Function.Bijective fun f : V ⟶ W => f ▷ ε t := by
  obtain ⟨e⟩ := nonempty_neg_iso h t
  have := FurtherNotions.isEquivalence_tensorRight e (β_ _ _ ≪≫ e)
  exact ⟨(tensorRight (ε t)).map_injective, (tensorRight (ε t)).map_surjective⟩

/-- Property. The braidings of the objects `ε t` with themselves are identities. -/
theorem self_braiding (h : IsFreeRealization k θ ε) (t : Z) :
    (β_ (ε t) (ε t)).hom = 𝟙 (ε t ⊗ ε t) := by
  obtain ⟨e⟩ := nonempty_neg_iso h t
  have := FurtherNotions.isEquivalence_tensorRight e (β_ _ _ ≪≫ e)
  obtain ⟨g, hg⟩ := (tensorRight (ε t)).map_surjective (β_ (ε t) (ε t)).hom
  change g ▷ ε t = _ at hg
  have h1 : η_ (ε t) ((ε t)ᘁ : C) ≫ ModifiedTrace.twistedEvaluation θ (ε t) = 𝟙 (𝟙_ C) := by
    rw [← h.dim_eq t, ribbonDim, ribbonTrace_eq_braiding_comp_evaluation, Category.id_comp]
    rfl
  have h2 := FurtherNotions.rightPartialTrace_braiding θ (ε t)
  rw [h.twist_eq, ← hg, ← Category.comp_id (g ▷ _),
    ModifiedTrace.rightPartialTrace_whiskerRight_comp, ModifiedTrace.rightPartialTrace_id_eq_loop,
    h1, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id] at h2
  rw [← hg, h2, id_whiskerRight]

/-- Property. The group acts freely on the isomorphism classes of simple objects. -/
theorem eq_of_iso (h : IsFreeRealization k θ ε) {s t : Z} {V : C} (hV : ModifiedTrace.IsSimple k V)
    (e : Nonempty (V ⊗ ε s ≅ V ⊗ ε t)) : s = t := by
  obtain ⟨e⟩ := e
  obtain ⟨f⟩ := nonempty_neg_iso h t
  have h0 : ¬IsZero V := fun h => one_ne_zero (hV.1 (h.eq_of_src _ _) : (1 : k) = 0)
  refine sub_eq_zero.1 (by_contra fun hst => (h.isEmpty_iso (s - t) hst V h0 fun _ => hV).false ?_)
  rw [sub_eq_add_neg]
  exact whiskerLeftIso V ((nonempty_iso h).2 s (-t)).some.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso e _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso V f ≪≫ ρ_ V

/-- Property, Lemma 4.1 of the source. The objects `ε t` are simple, and the tensor product of a
simple object with `ε t` is simple. -/
theorem isSimple [MonoidalPreadditive C] [MonoidalLinear k C] (h : IsFreeRealization k θ ε)
    (t : Z) : ModifiedTrace.IsSimple k (ε t) ∧
      ∀ V, ModifiedTrace.IsSimple k V → ModifiedTrace.IsSimple k (V ⊗ ε t) := by
  obtain ⟨e⟩ := nonempty_neg_iso h t
  have h1 (V : C) (hV : ModifiedTrace.IsSimple k V) : ModifiedTrace.IsSimple k (ε t ⊗ V) :=
    hV.tensor_of_iso k (β_ _ _ ≪≫ e) e
  exact ⟨(h1 _ h.unit_simple).of_iso (ρ_ _), fun V hV => (h1 V hV).of_iso (β_ _ _)⟩

/-- Example. In every ribbon category the unit object realises the trivial group. -/
theorem isFreeRealization_unit (h : IsRibbon θ) (h1 : ModifiedTrace.IsSimple k (𝟙_ C)) :
    IsFreeRealization k θ fun _ : PUnit.{1} => 𝟙_ C where
  ribbon := h
  unit_simple := h1
  monoidal := Discrete.nonempty_monoidal_functor _ (Iso.refl _) (fun _ _ => λ_ _)
    (fun _ _ _ => by simp only [eqToHom_refl]; monoidal)
    (fun _ => by simp only [eqToHom_refl, Iso.refl_hom]; monoidal)
    fun _ => by simp only [eqToHom_refl, Iso.refl_hom]; monoidal
  braiding_braiding _ _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, Category.id_comp]
  twist_eq _ := h.1.app_unit
  dim_eq _ := ribbonDim_unit θ h.1.app_unit
  isEmpty_iso t ht := (ht (Subsingleton.elim _ _)).elim

end General

/-! ### Lines -/

section Lines

/-- Example and non-example. The lines indexed by the abelian group `A`, with a bicharacter `b` for
the braiding and the scalars `τ` for the twist: those of the degrees `f t` are a free realisation
exactly when `τ` is a ribbon structure, `f` is an injective homomorphism, and the twists and the
braidings of the lines of the degrees `f t` with themselves are trivial. -/
theorem isFreeRealization_line_iff {A R Z : Type*} [AddCommGroup A] [CommRing R] [Nontrivial R]
    [AddCommGroup Z] {b : Bicharacter A R} (τ : A → Rˣ) (f : Z → A) :
    IsFreeRealization R (Pointed.autOfUnits (b := b) τ) (fun t => (⟨f t⟩ : Pointed b)) ↔
      (∀ u v, τ (u + v) = b.toFun u v * b.toFun v u * (τ u * τ v)) ∧ (∀ u, τ (-u) = τ u) ∧
        (∀ s t, f (s + t) = f s + f t) ∧ Function.Injective f ∧ (∀ t, τ (f t) = 1) ∧
          ∀ t, b.toFun (f t) (f t) = 1 := by
  have hdim (g : A) (h : τ g = 1) : b.toFun g g = 1 ↔
      ribbonDim (Pointed.autOfUnits (b := b) τ) ⟨g⟩ = 𝟙 _ := by
    rw [Pointed.hom_ext_iff, Pointed.scalar_ribbonDim, Pointed.scalar_autOfUnits_hom_app, h]
    simp [b.neg_right]
  have h1 : ModifiedTrace.IsSimple R (𝟙_ (Pointed b)) :=
    ⟨fun a c h => by simpa using congrArg Pointed.scalar h,
      fun f => ⟨Pointed.scalar f, (Pointed.eq_scalar_smul_id f).symm⟩⟩
  constructor
  · intro h
    obtain ⟨_⟩ := h.monoidal
    have hadd (s t : Z) : f (s + t) = f s + f t := (Pointed.deg_eq_of_iso (Functor.Monoidal.μIso
      (Discrete.functor fun t : Z => (⟨f t⟩ : Pointed b)) ⟨s⟩ ⟨t⟩)).symm
    have hτ (t : Z) : τ (f t) = 1 := Units.ext (congrArg Pointed.scalar (h.twist_eq t))
    exact ⟨(Pointed.isTwist_autOfUnits_iff τ).1 h.ribbon.1,
      ((Pointed.isRibbon_autOfUnits_iff τ).1 h.ribbon).2, hadd,
      (injective_iff_map_eq_zero (AddMonoidHom.mk' f hadd)).2 fun t ht => by_contra fun ht0 =>
        (h.isEmpty_iso t ht0 _ (fun h => one_ne_zero (h1.1 (h.eq_of_src _ _) : (1 : R) = 0))
          fun _ => h1).false (Pointed.isoOfUnit 1 ((zero_add _).trans ht)), hτ,
      fun t => (hdim _ (hτ t)).2 (h.dim_eq t)⟩
  · rintro ⟨hτ, hτ', hadd, hf, hτf, hb⟩
    refine {
      ribbon := (Pointed.isRibbon_autOfUnits_iff τ).2 ⟨(Pointed.isTwist_autOfUnits_iff τ).2 hτ, hτ'⟩
      unit_simple := h1
      monoidal := Pointed.nonempty_monoidal_discrete (AddMonoidHom.mk' f hadd)
      braiding_braiding := fun s t => Pointed.hom_ext ?_
      twist_eq := fun t => Pointed.hom_ext (congrArg Units.val (hτf t))
      dim_eq := fun t => (hdim _ (hτf t)).1 (hb t)
      isEmpty_iso := fun t ht V _ _ => ⟨fun e => ?_⟩ }
    · have h := hb (s + t)
      rw [hadd, b.map_add_left, b.map_add_right, b.map_add_right, hb, hb, one_mul, mul_one] at h
      exact congrArg Units.val h
    · have h0 : f 0 = 0 := by simpa using hadd 0 0
      have h : V.deg + f t = V.deg := Pointed.deg_eq_of_iso e
      exact ht (hf ((add_eq_left.1 h).trans h0.symm))

end Lines

/-! ### Weight modules -/

section WeightModules

open QuantumGroup.UnrolledSl2

/-- Example. The source's free realisation: the one-dimensional weight modules of the unrolled
quantum group of `sl(2)` at `q = exp (π i / r)`, on which `H` acts by `2 r t`, realise the integers.
-/
theorem isFreeRealization_oneDimModule (r : ℕ) [NeZero r] :
    IsFreeRealization ℂ (WeightModuleB.twist r) fun t : ℤ => oneDimModule r (2 * t) where
  ribbon := WeightModuleB.isRibbon_twist
  unit_simple := WeightModuleB.isSimple_tensorUnit
  monoidal := WeightModuleB.nonempty_monoidal_oneDimModule_two_mul
  braiding_braiding := FurtherNotions.UnrolledSl2.braiding_braiding_oneDimModule_two_mul
  twist_eq t := by
    rw [← FurtherNotions.rightPartialTrace_braiding, ← WeightModuleB.partialTracePlus_eq]
    exact FurtherNotions.UnrolledSl2.partialTracePlus_braiding_oneDimModule_two_mul t
  dim_eq t := by
    rw [← IsRibbon.dim_twistPivotal WeightModuleB.isRibbon_twist,
      ← WeightModuleB.instPivotalCategory_eq_twistPivotal]
    exact WeightModuleB.dim_oneDimModule_two_mul t
  isEmpty_iso t ht V hV _ :=
    ⟨fun e => hV (FurtherNotions.UnrolledSl2.isZero_of_tensor_iso ht ⟨β_ _ _ ≪≫ e⟩)⟩

end WeightModules

end

end RelativeModular.FreeRealizationSanity

namespace ComplementaryLemmas.FreeRealization

open CategoryTheory CategoryTheory.Limits MonoidalCategory RelativeModular TensorCat
open RelativeModular.FreeRealizationSanity

/-- Objects that are not simple have to be left out if `t` has finite order: the sum of the objects
`ε s`, `s` a multiple of `t`, is isomorphic to its product with `ε t`. -/
theorem exists_tensor_iso_of_isOfFinAddOrder {k : Type*} [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [HasFiniteBiproducts C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Z : Type*}
    [AddCommGroup Z] {ε : Z → C} (h : IsFreeRealization k θ ε) {t : Z} (ht : IsOfFinAddOrder t) :
    ∃ V : C, ¬IsZero V ∧ Nonempty (V ⊗ ε t ≅ V) := by
  have : NeZero (addOrderOf t) := ⟨ht.addOrderOf_pos.ne'⟩
  let φ : ZMod (addOrderOf t) →+ Z :=
    ZMod.lift _ ⟨zmultiplesHom Z t, by simp [addOrderOf_nsmul_eq_zero]⟩
  have hφ (i) : φ (i + 1) = φ i + t := by
    rw [map_add, ← Int.cast_one, ZMod.lift_coe]
    simp
  let f (i : ZMod (addOrderOf t)) : C := ε (φ i)
  obtain ⟨⟨e⟩, hadd⟩ := nonempty_iso h
  refine ⟨⨁ f, fun h0 => ?_, ⟨rightDistributor f _ ≪≫ biproduct.whiskerEquiv (g := f)
    (Equiv.addRight 1) fun i => eqToIso (congrArg ε (hφ i)) ≪≫ (hadd _ _).some.symm⟩⟩
  have h1 : IsZero (f 0) := (IsZero.iff_id_eq_zero _).2 (by
    rw [← biproduct.ι_π_self f 0, h0.eq_of_tgt (biproduct.ι f 0) 0, zero_comp])
  have h2 : IsZero (𝟙_ C) := h1.of_iso (e.symm ≪≫ eqToIso (congrArg ε φ.map_zero.symm))
  exact one_ne_zero (h.unit_simple.1 (h2.eq_of_src _ _) : (1 : k) = 0)

/-- Example, with torsion and with direct sums. The one-dimensional graded vector spaces realise
their group of degrees `G`, any abelian group, in the symmetric category of finite-dimensional
`G`-graded vector spaces. -/
theorem isFreeRealization_gradedLine (k : Type*) [Field k] (G : Type*) [CommGroup G] :
    IsFreeRealization k (Iso.refl (𝟭 (GradedLines.GVect k G)))
      fun t : Additive G => GradedLines.line k t where
  ribbon := GradedLines.isRibbon_refl k
  unit_simple := by
    have h1 (a : k) : VecG.mat (a • 𝟙 (𝟙_ (GradedLines.GVect k G))) ⟨⟩ ⟨⟩ = a := by
      rw [VecG.mat_smul, VecG.mat_id, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    refine ⟨fun a b h => ?_, fun f => ⟨VecG.mat f ⟨⟩ ⟨⟩, VecG.hom_ext fun ⟨⟩ ⟨⟩ => h1 _⟩⟩
    rw [← h1 a, ← h1 b]
    exact congrArg (fun f : 𝟙_ (GradedLines.GVect k G) ⟶ 𝟙_ _ => VecG.mat f ⟨⟩ ⟨⟩) h
  monoidal := GradedLines.nonempty_monoidal_line k
  braiding_braiding _ _ := GradedLines.braiding_braiding k _ _
  twist_eq _ := rfl
  dim_eq := GradedLines.ribbonDim_line k
  isEmpty_iso _ ht _ h0 hV := ⟨fun e => ht (GradedLines.eq_zero_of_tensor_iso k
    (hV (GradedLines.isOfFinAddOrder_of_tensor_iso k h0 e)) e)⟩

end ComplementaryLemmas.FreeRealization
