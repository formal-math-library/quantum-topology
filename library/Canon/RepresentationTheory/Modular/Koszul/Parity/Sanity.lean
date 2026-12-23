import Canon.RepresentationTheory.Modular.Koszul.Parity
import Canon.Lemmas.ComplementaryLemmas.BottSamelson.TrivialGroup
import Canon.RT.Witnesses.RepresentationTheory.Modular.Koszul.Parity
import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.Sanity
import Mathlib.CategoryTheory.Monoidal.Multifunctor

open CategoryTheory MonoidalCategory Limits Idempotents

namespace CategoryTheory.ParitySanity

section Datum

variable {B D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D]
  [MonoidalPreadditive D] [HasShift D ℤ] [HasBinaryBiproducts D] {k : Type*} [CommRing k]
  [Linear k D] [MonoidalLinear k D] (P : BottSamelsonDatum B D k)

/-- `E_{(s,s)} ≅ E_s[1] ⊕ E_s[-1]`: the Bott–Samelson complex of `(s, s)` splits with
shift-symmetric summands (the normalisation `E_s = k_{P_s/B}[1]`).
Catalogue: rt-con-bott-samelson-sheaf-complex. -/
theorem bottSamelson_pair (s : B) :
    Nonempty (P.bottSamelson [s, s] ≅ (P.E s)⟦(1 : ℤ)⟧ ⊞ (P.E s)⟦(-1 : ℤ)⟧) :=
  ⟨eqToIso (rfl : P.bottSamelson [s, s] = P.E s ⊗ (P.E s ⊗ 𝟙_ D)) ≪≫
    whiskerLeftIso _ (ρ_ _) ≪≫ P.selfConvolutionIso s⟩

/-- The empty expression gives the unit `E_∅ = k_{B/B}` of `⋆`.
Catalogue: rt-con-bott-samelson-sheaf-complex. -/
theorem bottSamelson_nil : P.bottSamelson [] = 𝟙_ D := rfl

/-- A one-letter expression gives `E_{(s)} ≅ E_s`.
Catalogue: rt-con-bott-samelson-sheaf-complex. -/
theorem bottSamelson_singleton (s : B) : Nonempty (P.bottSamelson [s] ≅ P.E s) :=
  ⟨ρ_ (P.E s)⟩

/-- `E_{(s,t)} ≅ E_s ⋆ E_t`, the letters convolved in the order of the expression.
Catalogue: rt-con-bott-samelson-sheaf-complex. -/
theorem bottSamelson_two (s t : B) : Nonempty (P.bottSamelson [s, t] ≅ P.E s ⊗ P.E t) :=
  ⟨eqToIso (rfl : P.bottSamelson [s, t] = P.E s ⊗ (P.E t ⊗ 𝟙_ D)) ≪≫ whiskerLeftIso _ (ρ_ _)⟩

/-- With no simple reflections (`W` trivial, `G = T`) every Bott–Samelson complex is `k_{B/B}`.
Catalogue: rt-con-bott-samelson-sheaf-complex. -/
theorem bottSamelson_of_isEmpty [IsEmpty B] (w : List B) : P.bottSamelson w = 𝟙_ D := by
  cases w with
  | nil => rfl
  | cons s _ => exact isEmptyElim s

/-- The odd shift `E_s[1]` lies in `ParityBS(B\G/B,k)`.
Catalogue: rt-con-category-bott-samelson-parity-complexes-additive-envelope. -/
theorem parityBS_E_shift_one (s : B) : P.parityBS ((P.E s)⟦(1 : ℤ)⟧) :=
  ⟨[s], 1, ⟨(shiftFunctor D (1 : ℤ)).mapIso (ρ_ (P.E s)).symm⟩⟩

/-- `ParityBS(B\G/B,k)` is strictly full: closed under isomorphisms in `D`.
Catalogue: rt-con-category-bott-samelson-parity-complexes-additive-envelope. -/
theorem parityBS_isClosedUnderIsomorphisms : P.parityBS.IsClosedUnderIsomorphisms :=
  ⟨fun e ⟨w, n, ⟨f⟩⟩ ↦ ⟨w, n, ⟨e.symm ≪≫ f⟩⟩⟩

/-- Every object of the category `ParityBS(B\G/B,k)` is a shift `E_w[n]` up to isomorphism in `D`.
Catalogue: rt-con-category-bott-samelson-parity-complexes-additive-envelope. -/
theorem parityBS_obj (X : P.ParityBS) :
    ∃ (w : List B) (n : ℤ), Nonempty (X.obj ≅ (P.bottSamelson w)⟦n⟧) :=
  X.property

/-- `E_s[1] ⋆ E_t[1]` lies in `ParityBS(B\G/B,k)` (stability under `⋆`).
Catalogue: rt-con-category-bott-samelson-parity-complexes-additive-envelope. -/
theorem parityBS_tensor (s t : B) :
    P.parityBS ((P.E s)⟦(1 : ℤ)⟧ ⊗ (P.E t)⟦(1 : ℤ)⟧) :=
  ObjectProperty.prop_tensor (parityBS_E_shift_one P s) (parityBS_E_shift_one P t)

/-- The additive envelope `Parity^⊕_BS(B\G/B,k)` has finite direct sums.
Catalogue: rt-con-category-bott-samelson-parity-complexes-additive-envelope. -/
theorem parityBSAdditive_hasFiniteBiproducts : HasFiniteBiproducts P.ParityBSAdditive :=
  inferInstance

/-- `Parity^⊕_BS(B\G/B,k)` has a zero object (the empty direct sum).
Catalogue: rt-con-category-bott-samelson-parity-complexes-additive-envelope. -/
theorem parityBSAdditive_hasZeroObject : HasZeroObject P.ParityBSAdditive := inferInstance

/-- In the monoidal category `Parity^⊕_BS(B\G/B,k)` the one-term sums `E_v` and `E_w` tensor to
the one-term sum `E_{vw}`: `⊗` on formal sums extends `⋆`.
Catalogue: rt-con-category-bott-samelson-parity-complexes-additive-envelope. -/
theorem parityBSAdditive_tensor_bottSamelson (v w : List B) :
    Nonempty ((Mat_.embedding P.ParityBS).obj
          ⟨P.bottSamelson v, ⟨v, 0, ⟨((shiftFunctorZero D ℤ).app _).symm⟩⟩⟩ ⊗
        (Mat_.embedding P.ParityBS).obj
          ⟨P.bottSamelson w, ⟨w, 0, ⟨((shiftFunctorZero D ℤ).app _).symm⟩⟩⟩ ≅
      (Mat_.embedding P.ParityBS).obj
        ⟨P.bottSamelson (v ++ w), ⟨v ++ w, 0, ⟨((shiftFunctorZero D ℤ).app _).symm⟩⟩⟩) :=
  letI (X Y : P.ParityBS) : Unique (((Mat_.embedding P.ParityBS).obj X ⊗
      (Mat_.embedding P.ParityBS).obj Y : P.ParityBSAdditive).ι) :=
    { default := ((), ()), uniq := fun _ ↦ Prod.ext rfl rfl }
  ⟨Mat_.isoBiproductEmbedding _ ≪≫ biproductUniqueIso _ ≪≫
    (Mat_.embedding P.ParityBS).mapIso (P.parityBS.fullyFaithfulι.preimageIso (P.concatIso w v))⟩

/-- `Parity(B\G/B,k)` is idempotent complete (Karoubian).
Catalogue: rt-con-karoubian-envelope-parity. -/
theorem parity_isIdempotentComplete : IsIdempotentComplete P.Parity := inferInstance

/-- `Parity(B\G/B,k)` has finite direct sums.
Catalogue: rt-con-karoubian-envelope-parity. -/
theorem parity_hasFiniteBiproducts : HasFiniteBiproducts P.Parity := inferInstance

/-- `Parity(B\G/B,k)` has a zero object (the empty formal sum).
Catalogue: rt-con-karoubian-envelope-parity. -/
theorem parity_hasZeroObject : HasZeroObject P.Parity := inferInstance

/-- Under a `ParityConvolution`, the inclusion of `ParityBS` carries `X ⋆ Y` to `X ⊗ Y`.
Catalogue: rt-con-monoidal-category-b-equivariant-parity-complexes. -/
theorem parityConvolution_tensor (c : P.ParityConvolution) (X Y : P.ParityBS) :
    letI := c.monoidal
    Nonempty ((Mat_.embedding P.ParityBS ⋙ toKaroubi _).obj (X ⊗ Y) ≅
      (Mat_.embedding P.ParityBS ⋙ toKaroubi _).obj X ⊗
        (Mat_.embedding P.ParityBS ⋙ toKaroubi _).obj Y) := by
  let := c.monoidal
  let := c.inclusionMonoidal
  exact ⟨(Functor.Monoidal.μIso _ X Y).symm⟩

/-- Under a `ParityConvolution`, the unit of `Parity(B\G/B,k)` is the image of `E_∅ = k_{B/B}`.
Catalogue: rt-con-monoidal-category-b-equivariant-parity-complexes. -/
theorem parityConvolution_unit (c : P.ParityConvolution) :
    letI := c.monoidal
    Nonempty ((Mat_.embedding P.ParityBS ⋙ toKaroubi _).obj (𝟙_ P.ParityBS) ≅
      𝟙_ (Karoubi (Mat_ P.ParityBS))) := by
  let := c.monoidal
  let := c.inclusionMonoidal
  exact ⟨(Functor.Monoidal.εIso _).symm⟩

/-- Under a `ParityConvolution`, the images of `E_v` and `E_w` in `Parity(B\G/B,k)` tensor to the
image of `E_{vw}`.
Catalogue: rt-con-monoidal-category-b-equivariant-parity-complexes. -/
theorem parityConvolution_tensor_bottSamelson (c : P.ParityConvolution) (v w : List B) :
    letI := c.monoidal
    Nonempty ((Mat_.embedding P.ParityBS ⋙ toKaroubi _).obj
          ⟨P.bottSamelson v, ⟨v, 0, ⟨((shiftFunctorZero D ℤ).app _).symm⟩⟩⟩ ⊗
        (Mat_.embedding P.ParityBS ⋙ toKaroubi _).obj
          ⟨P.bottSamelson w, ⟨w, 0, ⟨((shiftFunctorZero D ℤ).app _).symm⟩⟩⟩ ≅
      (Mat_.embedding P.ParityBS ⋙ toKaroubi _).obj
        ⟨P.bottSamelson (v ++ w), ⟨v ++ w, 0, ⟨((shiftFunctorZero D ℤ).app _).symm⟩⟩⟩) := by
  let := c.monoidal
  let := c.inclusionMonoidal
  exact ⟨Functor.Monoidal.μIso _ _ _ ≪≫
    (Mat_.embedding P.ParityBS ⋙ toKaroubi _).mapIso
      (P.parityBS.fullyFaithfulι.preimageIso (P.concatIso w v))⟩

/-- Under a `ParityConvolution`, `⊗` on `Parity(B\G/B,k)` is additive:
`(f + g) ⋆ Z = f ⋆ Z + g ⋆ Z`.
Catalogue: rt-con-monoidal-category-b-equivariant-parity-complexes. -/
theorem parityConvolution_add_whiskerRight (c : P.ParityConvolution)
    {X Y : Karoubi (Mat_ P.ParityBS)} (f g : X ⟶ Y) (Z : Karoubi (Mat_ P.ParityBS)) :
    letI := c.monoidal
    (f + g) ▷ Z = f ▷ Z + g ▷ Z := by
  let := c.monoidal
  have := c.monoidalPreadditive
  exact MonoidalPreadditive.add_whiskerRight f g

variable {A : Type*} [Category* A] [Preadditive A] (F : P.ForgetToMixed A)

/-- `For(X ⋆ (Y ⋆ Z)) ≅ X ⋆ (Y ⋆ For(Z))`: the compatibility iterates, the action on the left.
Catalogue: rt-con-flag-variety-parity-complexes-mixed-derived-category-g-forge. -/
theorem forgetToMixed_tensor_tensor (X Y Z : P.ParityBS) :
    Nonempty (F.forget.obj (X ⊗ (Y ⊗ Z)) ≅
      (F.act.obj X).obj ((F.act.obj Y).obj (F.forget.obj Z))) :=
  ⟨(F.forgetTensorIso.app X).app (Y ⊗ Z) ≪≫
    (F.act.obj X).mapIso ((F.forgetTensorIso.app Y).app Z)⟩

/-- `For(E_∅ ⋆ Y) ≅ For(Y)` through the unit of the action.
Catalogue: rt-con-flag-variety-parity-complexes-mixed-derived-category-g-forge. -/
theorem forgetToMixed_unit (Y : P.ParityBS) : Nonempty (F.forget.obj (𝟙_ _ ⊗ Y) ≅ F.forget.obj Y) :=
  ⟨(F.forgetTensorIso.app _).app Y ≪≫ F.actUnitIso.app _⟩

/-- `For(X ⋆ Y) ≅ X ⋆ For(Y)` is natural in `X`: for `f : X ⟶ X'`, it intertwines `For(f ⋆ Y)`
and `f ⋆ For(Y)`.
Catalogue: rt-con-flag-variety-parity-complexes-mixed-derived-category-g-forge. -/
theorem forgetToMixed_natural_left {X X' : P.ParityBS} (f : X ⟶ X') (Y : P.ParityBS) :
    F.forget.map (f ▷ Y) ≫ ((F.forgetTensorIso.app X').app Y).hom =
      ((F.forgetTensorIso.app X).app Y).hom ≫ (F.act.map f).app (F.forget.obj Y) :=
  congrArg (fun α ↦ NatTrans.app α Y) (F.forgetTensorIso.hom.naturality f)

/-- `ForFM_RE∨(X)` is a complex concentrated in degree `0`.
Catalogue: rt-con-flag-variety-parity-complexes-mixed-derived-category-g-forge. -/
theorem forgetToMixed_functor_degree_zero [HasZeroObject A] (X : P.ParityBS) :
    CochainComplex.IsStrictlyGE (F.functor.obj X).obj.as 0 ∧
      CochainComplex.IsStrictlyLE (F.functor.obj X).obj.as 0 :=
  ⟨inferInstanceAs (((CochainComplex.singleFunctor A 0).obj (F.forget.obj X)).IsStrictlyGE 0),
    inferInstanceAs (((CochainComplex.singleFunctor A 0).obj (F.forget.obj X)).IsStrictlyLE 0)⟩

/-- `ForFM_RE∨(X ⋆ Y) ≅ (X ⋆ For(Y))[0]` in `D^mix(B∨\G∨/U∨,k)`.
Catalogue: rt-con-flag-variety-parity-complexes-mixed-derived-category-g-forge. -/
theorem forgetToMixed_functor_tensor [HasZeroObject A] (X Y : P.ParityBS) :
    Nonempty (F.functor.obj (X ⊗ Y) ≅
      (MixedDerivedCategory.single A).obj ((F.act.obj X).obj (F.forget.obj Y))) :=
  ⟨(MixedDerivedCategory.single A).mapIso ((F.forgetTensorIso.app X).app Y)⟩

/-- `ForFM_RE∨(X ⋆ Y) ≅ X ⋆ ForFM_RE∨(Y)` in `D^mix(B∨\G∨/U∨,k) = K^b(A)`, the action on `K^b(A)`
being termwise.
Catalogue: rt-con-flag-variety-parity-complexes-mixed-derived-category-g-forge. -/
theorem forgetToMixed_functor_tensor_actMixed [HasZeroObject A] (X Y : P.ParityBS) :
    Nonempty (F.functor.obj (X ⊗ Y) ≅ (F.actMixed X).obj (F.functor.obj Y)) :=
  ⟨(MixedDerivedCategory.single A).mapIso ((F.forgetTensorIso.app X).app Y) ≪≫
    (HomotopyCategory.bounded A).fullyFaithfulι.preimageIso
      ((HomotopyCategory.quotient A _).mapIso
        ((HomologicalComplex.singleMapHomologicalComplex (F.act.obj X) _ 0).app
          (F.forget.obj Y)).symm)⟩

end Datum

section Forgetful

open RT.Witnesses.RepresentationTheory.Modular.Koszul.Parity BottSamelsonDatum

variable {B D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D]
  [MonoidalPreadditive D] [HasShift D ℤ] [HasBinaryBiproducts D] {k : Type*} [CommRing k]
  [Linear k D] [MonoidalLinear k D] (P : BottSamelsonDatum B D k)

/-- The zero functor is not the forgetful functor: `For(E_∅) ≠ 0` when `E_∅ ≠ 0` has no extensions
in negative degrees, as is so for `k_{B/B}`.
Catalogue: rt-con-flag-variety-parity-complexes-mixed-derived-category-g-forge. -/
theorem not_isForgetful_of_isZero {A : Type*} [Category* A] [Preadditive A] (F : P.ForgetToMixed A)
    (h₀ : ¬ IsZero (𝟙_ D)) (h : ∀ n : ℤ, 0 < n → ∀ g : 𝟙_ D ⟶ (𝟙_ D)⟦-n⟧, g = 0)
    (hF : IsZero (F.forget.obj (𝟙_ _))) : ¬ F.IsForgetful := fun H => by
  refine h₀ ((IsZero.iff_id_eq_zero _).2 (AddSubgroup.mem_bot.1 ((AddSubgroup.closure_le _).2 ?_
    ((H.map_eq_zero_iff (𝟙 (𝟙_ P.ParityBS))).1 (hF.eq_of_src _ _)))))
  rintro f ⟨n, hn, r, g, rfl⟩
  have hg : g = 0 := by
    rw [← cancel_mono (λ_ _).hom, zero_comp]
    exact h n hn _
  rw [hg, zero_comp]
  exact AddSubgroup.zero_mem _

/-- The inclusion of `ParityBS` in the formal sums of its objects, with the action by `⋆`. -/
noncomputable def formalSums : P.ForgetToMixed P.ParityBSAdditive where
  act := Mat_.embedding _ ⋙ curriedTensor _
  act_additive F := inferInstanceAs (tensorLeft ((Mat_.embedding P.ParityBS).obj F)).Additive
  actUnitIso := leftUnitorNatIso _
  actTensorIso F G :=
    (curriedTensor _).mapIso (Functor.Monoidal.μIso (Mat_.embedding P.ParityBS) F G).symm ≪≫
      NatIso.ofComponents fun X ↦ α_ _ _ X
  forget := Mat_.embedding _
  forgetTensorIso := (Functor.curriedTensorPreIsoPost (Mat_.embedding P.ParityBS)).symm

/-- When the torus has no cohomology in positive degrees (`R = k`, as for the trivial torus), there
is nothing to forget: the inclusion in the formal sums is the forgetful functor.
Catalogue: rt-con-flag-variety-parity-complexes-mixed-derived-category-g-forge. -/
theorem formalSums_isForgetful (h : ∀ n : ℤ, 0 < n → ∀ r : (𝟙_ D)⟦-n⟧ ⟶ 𝟙_ D, r = 0) :
    (formalSums P).IsForgetful where
  map_surjective X Y := (Mat_.embedding P.ParityBS).map_surjective
  map_eq_zero_iff {X Y} f := by
    have hbot : augmentation X.obj Y.obj = ⊥ := by
      refine AddSubgroup.closure_eq_bot_iff.2 ?_
      rintro f ⟨n, hn, r, g, rfl⟩
      simp [h n hn r]
    rw [hbot, AddSubgroup.mem_bot]
    refine ((Mat_.embedding P.ParityBS).map_eq_zero_iff).trans ⟨fun hf ↦ hf ▸ rfl, fun hf ↦ ?_⟩
    exact ObjectProperty.hom_ext _ hf
  exists_isBilimit Z :=
    let e := Fintype.equivFin Z.ι
    ⟨Fintype.card Z.ι, fun i ↦ Z.X (e.symm i), biproduct.bicone _, ⟨biproduct.isBilimit _⟩,
      ⟨biproduct.reindex e.symm (fun i ↦ (Mat_.embedding P.ParityBS).obj (Z.X i)) ≪≫
        (Mat_.isoBiproductEmbedding Z).symm⟩⟩

/-- Example: for two simple reflections and weight representations of `ℚˣ` in place of sheaves, the
inclusion in the formal sums is the forgetful functor.
Catalogue: rt-con-flag-variety-parity-complexes-mixed-derived-category-g-forge. -/
theorem formalSums_bsDatum_isForgetful : (formalSums bsDatum).IsForgetful := by
  refine formalSums_isForgetful _ fun n hn r ↦ ?_
  ext1
  have h := r.comm (Units.mk0 2 two_ne_zero)
  have h₁ : ((𝟙_ TorusRep)⟦-n⟧).ρ (Units.mk0 2 two_ne_zero) = ((2 : ℚ) ^ (-n)) • 𝟙 _ := by
    have h₂ := smul_id_tensor_smul_id 1 ((2 : ℚ) ^ (-n))
    rw [one_smul, one_mul] at h₂
    exact h₂
  rw [h₁, Linear.smul_comp, Category.id_comp, Action.tensorUnit_ρ] at h
  have h₂ : ((2 : ℚ) ^ (-n) - 1) • r.hom = 0 := by
    rw [sub_smul, one_smul, h]
    exact sub_eq_zero.2 (Category.comp_id r.hom)
  exact (smul_eq_zero.1 h₂).resolve_left
    (sub_ne_zero.2 (zpow_lt_one_of_neg₀ one_lt_two (neg_lt_zero.2 hn)).ne)

end Forgetful
section Semisimple

variable {B D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D]
  [MonoidalPreadditive D] [HasShift D ℤ] [HasBinaryBiproducts D] [Linear ℂ D]
  [MonoidalLinear ℂ D] (P : BottSamelsonDatum B D ℂ) (c : P.ParityConvolution)

/-- `Semis(B\G/B,ℂ)` is idempotent complete: summands of semisimple complexes are semisimple.
Catalogue: rt-con-b-equivariant-semisimple-complexes-g-b-deformed-along-polyno. -/
theorem semisimpleComplexes_isIdempotentComplete :
    IsIdempotentComplete (P.SemisimpleComplexes c) :=
  inferInstance

/-- `Semis(B\G/B,ℂ)` has finite direct sums.
Catalogue: rt-con-b-equivariant-semisimple-complexes-g-b-deformed-along-polyno. -/
theorem semisimpleComplexes_hasFiniteBiproducts :
    HasFiniteBiproducts (P.SemisimpleComplexes c) :=
  inferInstance

/-- In the monoidal category `Semis(B\G/B,ℂ)` the images of `E_v` and `E_w` tensor to the image
of `E_{vw}`.
Catalogue: rt-con-b-equivariant-semisimple-complexes-g-b-deformed-along-polyno. -/
theorem semisimpleComplexes_tensor_bottSamelson (v w : List B) :
    Nonempty (tensorObj (C := P.SemisimpleComplexes c)
        ((Mat_.embedding P.ParityBS ⋙ toKaroubi _).obj
          ⟨P.bottSamelson v, ⟨v, 0, ⟨((shiftFunctorZero D ℤ).app _).symm⟩⟩⟩)
        ((Mat_.embedding P.ParityBS ⋙ toKaroubi _).obj
          ⟨P.bottSamelson w, ⟨w, 0, ⟨((shiftFunctorZero D ℤ).app _).symm⟩⟩⟩) ≅
      (Mat_.embedding P.ParityBS ⋙ toKaroubi _).obj
        ⟨P.bottSamelson (v ++ w), ⟨v ++ w, 0, ⟨((shiftFunctorZero D ℤ).app _).symm⟩⟩⟩) := by
  let := c.monoidal
  let := c.inclusionMonoidal
  exact ⟨Functor.Monoidal.μIso (Mat_.embedding P.ParityBS ⋙ toKaroubi _) _ _ ≪≫
    (Mat_.embedding P.ParityBS ⋙ toKaroubi _).mapIso
      (P.parityBS.fullyFaithfulι.preimageIso (P.concatIso w v))⟩

/-- With no simple reflections (`W` trivial), every `E_w` is the unit of `Semis(B\G/B,ℂ)`.
Catalogue: rt-con-b-equivariant-semisimple-complexes-g-b-deformed-along-polyno. -/
theorem semisimpleComplexes_bottSamelson_of_isEmpty [IsEmpty B] (w : List B) :
    Nonempty ((Mat_.embedding P.ParityBS ⋙ toKaroubi _).obj
        ⟨P.bottSamelson w, ⟨w, 0, ⟨((shiftFunctorZero D ℤ).app _).symm⟩⟩⟩ ≅
      𝟙_ (P.SemisimpleComplexes c)) := by
  let := c.monoidal
  let := c.inclusionMonoidal
  obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (by cases w with
    | nil => rfl
    | cons s _ => exact isEmptyElim s)
  exact ⟨(Functor.Monoidal.εIso (Mat_.embedding P.ParityBS ⋙ toKaroubi _)).symm⟩

end Semisimple

section Diagrammatic

open CoxeterMatrix.Realization CoxeterMatrix.Realization.DiagrammaticHeckeModel

variable {B : Type*} [Finite B] {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W) (hb : P.IsBalanced) (hd : P.IsDemazureSurjective)

/-- `D^⊕_BS(𝔥,W)` has finite direct sums.
Catalogue: rt-con-additive-karoubian-envelopes-dbs. -/
theorem additiveEnvelope_hasFiniteBiproducts :
    HasFiniteBiproducts (AdditiveEnvelope P cs hb hd) :=
  inferInstanceAs (HasFiniteBiproducts (Mat_ (DiagrammaticBottSamelsonCategory P cs hb hd)))

/-- `D^⊕_BS(𝔥,W)` has a zero object (the empty direct sum).
Catalogue: rt-con-additive-karoubian-envelopes-dbs. -/
theorem additiveEnvelope_hasZeroObject : HasZeroObject (AdditiveEnvelope P cs hb hd) :=
  inferInstanceAs (HasZeroObject (Mat_ _))

/-- `D(𝔥,W)` is idempotent complete.
Catalogue: rt-con-additive-karoubian-envelopes-dbs. -/
theorem karoubianEnvelope_isIdempotentComplete :
    IsIdempotentComplete (KaroubianEnvelope P cs hb hd) :=
  inferInstanceAs (IsIdempotentComplete (Karoubi _))

/-- `D(𝔥,W)` has finite direct sums.
Catalogue: rt-con-additive-karoubian-envelopes-dbs. -/
theorem karoubianEnvelope_hasFiniteBiproducts :
    HasFiniteBiproducts (KaroubianEnvelope P cs hb hd) :=
  inferInstanceAs
    (HasFiniteBiproducts (Karoubi (Mat_ (DiagrammaticBottSamelsonCategory P cs hb hd))))

end Diagrammatic

end CategoryTheory.ParitySanity


namespace ComplementaryLemmas

open CoxeterMatrix.Realization CoxeterMatrix.Realization.DiagrammaticHeckeModel
open CoxeterMatrix.Realization.DiagrammaticBottSamelsonCategory

variable {B : Type*} [Finite B] {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W) (hb : P.IsBalanced) (hd : P.IsDemazureSurjective)

/-- A full and faithful functor from `D_BS(𝔥,W)` sends `B_∅` and `B_∅(1)` to non-zero
objects with no non-zero morphism between them. -/
lemma exists_disjoint {E : Type*} [Category* E] [Preadditive E]
    (F : DiagrammaticBottSamelsonCategory P cs hb hd ⥤ E) [F.Full] [F.Faithful] [F.Additive] :
    ∃ X Y : E, ¬ IsZero X ∧ ¬ IsZero Y ∧ (∀ f : X ⟶ Y, f = 0) ∧ ∀ f : Y ⟶ X, f = 0 := by
  have h₀ (X : DiagrammaticBottSamelsonCategory P cs hb hd) : ¬ IsZero (F.obj X) := fun h₁ =>
    BottSamelson.id_ne_zero X (F.map_injective (h₁.eq_of_src _ _))
  have h₁ (m n : ℤ) (hmn : ¬ Even (n - m)) (f : F.obj (mk [] m) ⟶ F.obj (mk [] n)) : f = 0 := by
    obtain ⟨g, rfl⟩ := F.map_surjective f
    rw [hom_eq_zero_of_odd (by simpa using hmn) g, F.map_zero]
  exact ⟨F.obj (mk [] 0), F.obj (mk [] 1), h₀ _, h₀ _, h₁ 0 1 (by decide), h₁ 1 0 (by decide)⟩

/-- For the trivial group, a full and faithful functor from `D_BS(𝔥,1)` sends the unit to an
object with endomorphism ring `k`. -/
lemma exists_end_equiv [IsEmpty B] {E : Type*} [Category* E] [Preadditive E]
    (F : DiagrammaticBottSamelsonCategory P cs hb hd ⥤ E) [F.Full] [F.Faithful] [F.Additive] :
    ∃ X : E, Nonempty (End X ≃+* k) := by
  let φ : k →+* End (F.obj (𝟙_ _)) :=
    { toFun := fun t => F.map (t • 𝟙 _)
      map_one' := by rw [one_smul, F.map_id, End.one_def]
      map_mul' := fun t u => by
        rw [End.mul_def, ← F.map_comp, Linear.comp_smul, Category.comp_id, smul_smul]
      map_zero' := by rw [zero_smul, F.map_zero]
      map_add' := fun t u => by rw [add_smul, F.map_add] }
  refine ⟨_, ⟨(RingEquiv.ofBijective φ ⟨fun t u h₁ => ?_, fun f => ?_⟩).symm⟩⟩
  · exact BottSamelson.smul_id_injective _ (F.map_injective h₁)
  · obtain ⟨g, rfl⟩ := F.map_surjective f
    obtain ⟨t, rfl⟩ := BottSamelson.exists_smul_id_eq g
    exact ⟨t, rfl⟩

/-- The sum of two copies of the unit has endomorphisms that do not commute. -/
lemma exists_comp_ne : ∃ (X : Mat_ (DiagrammaticBottSamelsonCategory P cs hb hd)) (f g : X ⟶ X),
    f ≫ g ≠ g ≫ f := by
  let X : Mat_ (DiagrammaticBottSamelsonCategory P cs hb hd) := ⟨Bool, fun _ => 𝟙_ _⟩
  let f : X ⟶ X := fun i j => if !i && j then 𝟙 _ else 0
  let g : X ⟶ X := fun i j => if i && !j then 𝟙 _ else 0
  refine ⟨X, f, g, fun h₁ =>
    BottSamelson.id_ne_zero (𝟙_ (DiagrammaticBottSamelsonCategory P cs hb hd)) ?_⟩
  have h₂ : (f ≫ g) false false = (g ≫ f) false false := by rw [h₁]
  rw [Mat_.comp_apply, Mat_.comp_apply, Fintype.sum_bool, Fintype.sum_bool] at h₂
  simpa [f, g] using h₂

/-- The unit `B_∅` and its shift `B_∅(1)` are non-zero objects of `D^⊕_BS(𝔥,W)` with no non-zero
morphism between them. Catches an envelope without shifts.
Catalogue: rt-con-additive-karoubian-envelopes-dbs. -/
theorem exists_disjoint_additiveEnvelope : ∃ X Y : AdditiveEnvelope P cs hb hd,
    ¬ IsZero X ∧ ¬ IsZero Y ∧ (∀ f : X ⟶ Y, f = 0) ∧ ∀ f : Y ⟶ X, f = 0 := by
  have h₁ := exists_disjoint P cs hb hd (Mat_.embedding _)
  exact h₁

/-- For the trivial group (`G = T`) some object of `D^⊕_BS(𝔥,1)`, the unit, has endomorphism ring
`k`. Catches morphisms of all degrees, which make that ring contain `R = Sym(𝔥^*)`.
Catalogue: rt-con-additive-karoubian-envelopes-dbs. -/
theorem exists_additiveEnvelope_end_equiv [IsEmpty B] :
    ∃ X : AdditiveEnvelope P cs hb hd, Nonempty (End X ≃+* k) := by
  have h₁ := exists_end_equiv P cs hb hd (Mat_.embedding _)
  exact h₁

/-- Some object of `D^⊕_BS(𝔥,W)`, the sum of two copies of the unit, has endomorphisms that do not
commute. Catches an envelope without direct sums.
Catalogue: rt-con-additive-karoubian-envelopes-dbs. -/
theorem exists_additiveEnvelope_comp_ne : ∃ (X : AdditiveEnvelope P cs hb hd) (f g : X ⟶ X),
    f ≫ g ≠ g ≫ f :=
  exists_comp_ne P cs hb hd

/-- Some object of `D(𝔥,W)`, the sum of two copies of the unit, has endomorphisms that do not
commute. Catches an envelope without direct sums.
Catalogue: rt-con-additive-karoubian-envelopes-dbs. -/
theorem exists_karoubianEnvelope_comp_ne : ∃ (X : KaroubianEnvelope P cs hb hd) (f g : X ⟶ X),
    f ≫ g ≠ g ≫ f := by
  have h₁ : ∃ (X : Karoubi (Mat_ (DiagrammaticBottSamelsonCategory P cs hb hd))) (f g : X ⟶ X),
      f ≫ g ≠ g ≫ f := by
    obtain ⟨X, f, g, h₁⟩ := exists_comp_ne P cs hb hd
    refine ⟨(toKaroubi _).obj X, (toKaroubi _).map f, (toKaroubi _).map g, fun h₂ => h₁ ?_⟩
    rw [← Functor.map_comp, ← Functor.map_comp] at h₂
    exact (toKaroubi _).map_injective h₂
  exact h₁

/-- The unit `B_∅` and its shift `B_∅(1)` are non-zero objects of `D(𝔥,W)` with no non-zero
morphism between them. Catches an envelope without shifts.
Catalogue: rt-con-additive-karoubian-envelopes-dbs. -/
theorem exists_disjoint_karoubianEnvelope : ∃ X Y : KaroubianEnvelope P cs hb hd,
    ¬ IsZero X ∧ ¬ IsZero Y ∧ (∀ f : X ⟶ Y, f = 0) ∧ ∀ f : Y ⟶ X, f = 0 := by
  have h₁ := exists_disjoint P cs hb hd (Mat_.embedding _ ⋙ toKaroubi _)
  exact h₁

/-- For the trivial group (`G = T`) some object of `D(𝔥,1)`, the unit, has endomorphism ring `k`.
Catches morphisms of all degrees, which make that ring contain `R = Sym(𝔥^*)`.
Catalogue: rt-con-additive-karoubian-envelopes-dbs. -/
theorem exists_karoubianEnvelope_end_equiv [IsEmpty B] :
    ∃ X : KaroubianEnvelope P cs hb hd, Nonempty (End X ≃+* k) := by
  have h₁ := exists_end_equiv P cs hb hd (Mat_.embedding _ ⋙ toKaroubi _)
  exact h₁

end ComplementaryLemmas
