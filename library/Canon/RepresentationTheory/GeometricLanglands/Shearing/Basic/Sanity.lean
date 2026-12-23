import Canon.RepresentationTheory.GeometricLanglands.Shearing.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe u

open CategoryTheory Limits TensorProduct

namespace Rep.ShearingSanity

variable (k : Type u) [Field k]

/-- A `ℤ`-graded vector space as a `𝔾_m`-equivariant complex, `V n` in degree `0`. -/
noncomputable abbrev ofGraded (V : ℤ → ModuleCat.{u} k) : GmCochain k :=
  fun n => (HomologicalComplex.single (ModuleCat.{u} k) (ComplexShape.up ℤ) 0).obj (V n)

/-- Unshearing a graded vector space puts its weight-`n` piece in cohomological degree `n`.
Catalogue: rt-def-shearing. -/
theorem unshear_ofGraded_X_self (V : ℤ → ModuleCat.{u} k) (n : ℤ) :
    Nonempty ((((GmCochain.shear k).inverse.obj (ofGraded k V)) n).X n ≅ V n) :=
  ⟨HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (V n) (n + -n) (add_neg_cancel n)⟩

/-- Unshearing a graded vector space leaves its weight-`n` piece zero off degree `n`.
Catalogue: rt-def-shearing. -/
theorem unshear_ofGraded_X_ne (V : ℤ → ModuleCat.{u} k) (n j : ℤ) (h : j ≠ n) :
    IsZero ((((GmCochain.shear k).inverse.obj (ofGraded k V)) n).X j) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (V n) (j + -n) (by omega)

/-- Shearing shifts the weight-one piece by one: `(M♯)_1` in degree `0` is `M_1` in degree `1`.
Catalogue: rt-def-shearing. -/
theorem shear_obj_one_X_zero (M : GmCochain k) :
    (((GmCochain.shear k).functor.obj M) 1).X 0 = (M 1).X 1 := by
  show ((M 1)⟦(1 : ℤ)⟧).X 0 = _
  rw [CochainComplex.shiftFunctor_obj_X', zero_add]

/-- Shearing by an odd amount flips the sign of the differential (Koszul sign of `[1]`).
Catalogue: rt-def-shearing. -/
theorem shear_obj_one_d (M : GmCochain k) (i j : ℤ) :
    (((GmCochain.shear k).functor.obj M) 1).d i j = -(M 1).d (i + 1) (j + 1) := by
  show ((M 1)⟦(1 : ℤ)⟧).d i j = _
  rw [CochainComplex.shiftFunctor_obj_d', Int.negOnePow_one, Units.neg_smul, one_smul]

/-- Parity-corrected shearing in odd weight flips parity: `(M♮)_{1,0} = (M_{1,1})[1]`.
Catalogue: rt-def-parity-corrected-shearing-super-graded-vector-spaces. -/
theorem parityShear_obj_one_zero (M : GmSuperCochain k) :
    (parityShear k).functor.obj M 1 0 = (M 1 1)⟦(1 : ℤ)⟧ := by
  show (M 1 (0 + ((1 : ℤ) : ZMod 2)))⟦(1 : ℤ)⟧ = _
  rw [show (0 : ZMod 2) + ((1 : ℤ) : ZMod 2) = 1 by decide]

/-- Parity-corrected shearing in even weight keeps parity: `(M♮)_{2,1} = (M_{2,1})[2]`.
Catalogue: rt-def-parity-corrected-shearing-super-graded-vector-spaces. -/
theorem parityShear_obj_two_one (M : GmSuperCochain k) :
    (parityShear k).functor.obj M 2 1 = (M 2 1)⟦(2 : ℤ)⟧ := by
  show (M 2 (1 + ((2 : ℤ) : ZMod 2)))⟦(2 : ℤ)⟧ = _
  rw [show (1 : ZMod 2) + ((2 : ℤ) : ZMod 2) = 1 by decide]

/-- The even part of `N♮` in weight one is zero.
Catalogue: rt-con-shearing-graded-complex. -/
theorem shearToSuper_obj_one_zero (N : GmCochain k) : IsZero ((shearToSuper k).obj N 1 0) := by
  show IsZero ((shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)).obj
    ((GradedObject.single (0 : ZMod 2)).obj (N 1) (0 + ((1 : ℤ) : ZMod 2))))
  exact Functor.map_isZero _
    (GradedObject.isInitialSingleObjApply (0 : ZMod 2) (N 1) _ (by decide)).isZero

/-- The odd part of `N♮` in weight one is `N_1[1]`.
Catalogue: rt-con-shearing-graded-complex. -/
theorem shearToSuper_obj_one_one (N : GmCochain k) :
    Nonempty ((shearToSuper k).obj N 1 1 ≅ (N 1)⟦(1 : ℤ)⟧) :=
  ⟨(shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)).mapIso
    (GradedObject.singleObjApplyIsoOfEq (0 : ZMod 2) (N 1) (1 + ((1 : ℤ) : ZMod 2)) (by decide))⟩

/-- Non-instance: the purely even complex with `k` in every weight is not in `Rep^super_ε(𝔾_m)`
(its weight-one piece has even parity).
Catalogue: rt-con-two-shearing-equivalences-rep-rep-rep-rep-super. -/
theorem toSuper_not_parityIsWeight :
    ¬ GmSuperCochain.parityIsWeight k
      ((GmCochain.toSuper k).obj (ofGraded k fun _ => ModuleCat.of k k)) := by
  intro h
  have h1 := (h 1 0 (by decide)).of_iso (GradedObject.singleObjApplyIso (0 : ZMod 2) _).symm
  have h2 := ((HomologicalComplex.eval _ _ (0 : ℤ)).map_isZero h1).of_iso
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of k k)).symm
  have := ModuleCat.subsingleton_of_isZero h2
  exact one_ne_zero (Subsingleton.elim (1 : k) 0)

/-- Version (b) in weight one: the odd part of the image of `N` is `N_1[1]`.
Catalogue: rt-con-two-shearing-equivalences-rep-rep-rep-rep-super. -/
theorem shearSuperEps_obj_one_one (N : GmCochain k) :
    Nonempty (((shearSuperEps k).obj N).obj 1 1 ≅ (N 1)⟦(1 : ℤ)⟧) :=
  ⟨(shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (1 : ℤ)).mapIso
    (GradedObject.singleObjApplyIsoOfEq (0 : ZMod 2) (N 1) (1 + ((1 : ℤ) : ZMod 2)) (by decide))⟩

/-- Degenerate case: in weight `0` parity-corrected shearing is the identity in each parity
(no shift, no parity flip).
Catalogue: rt-def-parity-corrected-shearing-super-graded-vector-spaces. -/
theorem parityShear_obj_zero (M : GmSuperCochain k) (p : ZMod 2) :
    Nonempty ((parityShear k).functor.obj M 0 p ≅ M 0 p) :=
  ⟨(shiftFunctorZero (CochainComplex (ModuleCat.{u} k) ℤ) ℤ).app _ ≪≫ eqToIso (by simp)⟩

/-- Forgetting the super structure of `N♮` gives the plain shear: in each weight `n`,
`forget (N♮) n = (N♮)_{n,0} ⊞ (N♮)_{n,1} ≅ (N n)⟦n⟧ = (N♯) n`.
Catalogue: rt-con-shearing-graded-complex. -/
theorem forget_shearToSuper (N : GmCochain k) (n : ℤ) :
    Nonempty ((GmSuperCochain.forget k).obj ((shearToSuper k).obj N) n ≅
      (GmCochain.shear k).functor.obj N n) := by
  have key (p : ZMod 2) :
      (p + n = 0 → Nonempty ((shearToSuper k).obj N n p ≅ (N n)⟦n⟧)) ∧
        (p + n ≠ 0 → IsZero ((shearToSuper k).obj N n p)) :=
    ⟨fun h => ⟨(shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) n).mapIso
        (GradedObject.singleObjApplyIsoOfEq (0 : ZMod 2) (N n) (p + n) h)⟩,
      fun h => (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) n).map_isZero
        (GradedObject.isInitialSingleObjApply (0 : ZMod 2) (N n) (p + n) h).isZero⟩
  have h01 : (n : ZMod 2) = 0 ∨ (n : ZMod 2) = 1 := by
    generalize (n : ZMod 2) = m; revert m; decide
  rcases h01 with h | h
  · obtain ⟨e⟩ := (key 0).1 (by rw [h]; decide)
    exact ⟨(isoBiprodZero ((key 1).2 (by rw [h]; decide))).symm ≪≫ e⟩
  · obtain ⟨e⟩ := (key 1).1 (by rw [h]; decide)
    exact ⟨(isoZeroBiprod ((key 0).2 (by rw [h]; decide))).symm ≪≫ e⟩

/-- Compatibility of the two shearing equivalences. Forgetting the super structure of the image
of `N` under version (b) (`shearSuperEps`) gives `Rep.GmCochain.shear`, weight by weight and up
to isomorphism.
Catalogue: rt-con-two-shearing-equivalences-rep-rep-rep-rep-super. -/
theorem forget_shearSuperEps (N : GmCochain k) (n : ℤ) :
    Nonempty ((GmSuperCochain.forget k).obj
        ((shearSuperEps k ⋙ ObjectProperty.ι _).obj N) n ≅
      (GmCochain.shear k).functor.obj N n) :=
  forget_shearToSuper k N n

/-- The line `ℚ` as a complex concentrated in degree `0`. -/
noncomputable abbrev lineComplex : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℚ ℚ)

/-- Multiplication by `3` on the line, an automorphism. -/
noncomputable def timesThree : lineComplex ≅ lineComplex where
  hom := (3 : ℚ) • 𝟙 _
  inv := (3⁻¹ : ℚ) • 𝟙 _
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id]; norm_num
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id]; norm_num

/-- The line `ℚ` in degree `0` with Frobenius multiplication by `3`. This is a non-identity,
non-involutive automorphism, so `F`, `F⁻¹` and the identity differ on it. -/
noncomputable def lineThree : FrobeniusComplex ℚ :=
  FrobeniusComplex.ofIso timesThree

/-- The square root `√q = 2` of `q = 4`. -/
def sqrtFour : ℚˣ := Units.mk0 2 two_ne_zero

/-- The Frobenius of `ofIso F` is `F`: the line `lineThree` has Frobenius `3`, not `3⁻¹` or `1`.
Catalogue: rt-not-combined-cohomological-shift-tate-twist-v-b. -/
theorem lineThree_frob : lineThree.frob.hom = (3 : ℚ) • 𝟙 _ := by
  let G : Aut lineComplex := timesThree
  have h : zpowersHom (Aut lineComplex) G (Multiplicative.ofAdd 1) = G := by
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
  exact congrArg Iso.hom h

/-- The Tate twist `V(1,0]` multiplies the Frobenius `3` of the line by `q⁻¹ = 1/4`
(for `√q = 2`), giving `3/4`; `F⁻¹` would give `1/12` and the identity `1/4`.
Catalogue: rt-not-combined-cohomological-shift-tate-twist-v-b. -/
theorem twistShift_lineThree_frob :
    (lineThree.twistShift sqrtFour 2 0).frob.hom.f 0 = (3 / 4 : ℚ) • 𝟙 _ := by
  show (((sqrtFour ^ (-2 : ℤ) : ℚˣ) : ℚ) •
    (shiftFunctor (CochainComplex (ModuleCat.{0} ℚ) ℤ) (0 : ℤ)).map lineThree.frob.hom).f 0 = _
  rw [HomologicalComplex.smul_f_apply, CochainComplex.shiftFunctor_map_f', lineThree_frob,
    HomologicalComplex.smul_f_apply, HomologicalComplex.id_f]
  change (((sqrtFour ^ (-2 : ℤ) : ℚˣ) : ℚ) • (3 : ℚ) • 𝟙 (lineThree.V.X (0 + 0)) :
    lineThree.V.X (0 + 0) ⟶ lineThree.V.X (0 + 0)) = (3 / 4 : ℚ) • 𝟙 (lineThree.V.X (0 + 0))
  rw [smul_smul, Units.val_zpow_eq_zpow_val]
  norm_num [sqrtFour]

/-- Test (2.5), `[V(b/2, b]] = (-1)^b q^{-b/2} [V]`, at `b = 1`, `q = 4`, `√q = 2`, on the line
with Frobenius `3`: `V(1/2, 1]` is the line in the odd degree `-1` (sign `(-1)^1`) with Frobenius
`q^{-1/2} · 3 = 3/2`, so its Frobenius trace is `(-1)^1 q^{-1/2} · 3`.
Catalogue: rt-not-combined-cohomological-shift-tate-twist-v-b. -/
theorem twistShift_lineThree_half_one :
    Nonempty ((lineThree.twistShift sqrtFour 1 1).V.X (-1) ≅ ModuleCat.of ℚ ℚ) ∧
      (lineThree.twistShift sqrtFour 1 1).frob.hom.f (-1) = (2⁻¹ * 3 : ℚ) • 𝟙 _ := by
  refine ⟨?_, ?_⟩
  · show Nonempty (((shiftFunctor _ (1 : ℤ)).obj lineThree.V).X (-1) ≅ _)
    rw [CochainComplex.shiftFunctor_obj_X']
    exact ⟨HomologicalComplex.singleObjXIsoOfEq (V := ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0
      (ModuleCat.of ℚ ℚ) (-1 + 1) (by norm_num)⟩
  show (((sqrtFour ^ (-1 : ℤ) : ℚˣ) : ℚ) •
    (shiftFunctor (CochainComplex (ModuleCat.{0} ℚ) ℤ) (1 : ℤ)).map lineThree.frob.hom).f (-1) = _
  rw [HomologicalComplex.smul_f_apply, CochainComplex.shiftFunctor_map_f', lineThree_frob,
    HomologicalComplex.smul_f_apply, HomologicalComplex.id_f]
  change (((sqrtFour ^ (-1 : ℤ) : ℚˣ) : ℚ) • (3 : ℚ) • 𝟙 (lineThree.V.X (-1 + 1)) :
    lineThree.V.X (-1 + 1) ⟶ lineThree.V.X (-1 + 1)) = (2⁻¹ * 3 : ℚ) • 𝟙 (lineThree.V.X (-1 + 1))
  rw [smul_smul, Units.val_zpow_eq_zpow_val]
  norm_num [sqrtFour]

/-- `V(0,1] = V[1]` moves the line from degree `0` to degree `-1`.
Catalogue: rt-not-combined-cohomological-shift-tate-twist-v-b. -/
theorem twistShift_lineThree_X_neg_one :
    Nonempty ((lineThree.twistShift sqrtFour 0 1).V.X (-1) ≅ ModuleCat.of ℚ ℚ) := by
  show Nonempty (((shiftFunctor _ (1 : ℤ)).obj lineThree.V).X (-1) ≅ _)
  rw [CochainComplex.shiftFunctor_obj_X']
  exact ⟨HomologicalComplex.singleObjXIsoOfEq (V := ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0
    (ModuleCat.of ℚ ℚ) (-1 + 1) (by norm_num)⟩

/-- Degenerate case: `V(0,1]` of the line is zero in degree `0`.
Catalogue: rt-not-combined-cohomological-shift-tate-twist-v-b. -/
theorem twistShift_lineThree_X_zero :
    IsZero ((lineThree.twistShift sqrtFour 0 1).V.X 0) := by
  show IsZero (((shiftFunctor _ (1 : ℤ)).obj lineThree.V).X 0)
  rw [CochainComplex.shiftFunctor_obj_X']
  exact HomologicalComplex.isZero_single_obj_X (V := ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0
    (ModuleCat.of ℚ ℚ) (0 + 1) (by norm_num)

/-- `G_gr(ℚ)` has an element of order two, `-1`; so `G_gr` is neither trivial nor `𝔾_a`.
Catalogue: rt-not-grading-group-ggr-2. -/
theorem gradingGroup_rat_order_two :
    ∃ g : (CommAlgCat.gradingGroup ℚ).obj (CommAlgCat.of ℚ ℚ), g ≠ 1 ∧ g * g = 1 := by
  refine ⟨(-1 : ℚˣ), ?_, ?_⟩
  · show (-1 : ℚˣ) ≠ 1
    intro h
    have := congrArg Units.val h
    norm_num at this
  · show (-1 : ℚˣ) * -1 = 1
    simp

/-- Degenerate case: `G_gr` of the zero ring is trivial.
Catalogue: rt-not-grading-group-ggr-2. -/
theorem gradingGroup_punit_subsingleton :
    Subsingleton ((CommAlgCat.gradingGroup k).obj (CommAlgCat.of k PUnit.{u + 1})) :=
  inferInstanceAs (Subsingleton PUnit.{u + 1}ˣ)

/-- The trivial cocharacter `𝔾_m → 𝔾_m`, `T ↦ 1`. -/
noncomputable def trivialCochar : LaurentPolynomial ℚ →ₐc[ℚ] LaurentPolynomial ℚ :=
  (Bialgebra.unitBialgHom ℚ (LaurentPolynomial ℚ)).comp
    (Bialgebra.counitBialgHom ℚ (LaurentPolynomial ℚ))

/-- Non-instance: for the trivial cocharacter every vector has weight `0`, so no object structure
on `ℚ` puts `1` in degree `1`.
Catalogue: rt-con-abelian-subcategory-rep-2-finite-dimensional-graded-k-comodu. -/
theorem not_mem_grading_one_trivialCochar
    (X : HopfAlgebra.CocharacterGradedComodule trivialCochar ℚ) : (1 : ℚ) ∉ X.grading 1 := by
  intro h
  have hw := X.weight 1 1 h
  have hc := LinearMap.congr_fun X.coact_counit 1
  have hρ : trivialCochar.toLinearMap =
      Algebra.linearMap ℚ (LaurentPolynomial ℚ) ∘ₗ Coalgebra.counit := by
    ext x; rfl
  rw [hρ, LinearMap.lTensor_comp, LinearMap.comp_apply] at hw
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe] at hc
  rw [← (TensorProduct.rid ℚ ℚ).symm_apply_apply ((Coalgebra.counit (R := ℚ)
    (A := LaurentPolynomial ℚ)).lTensor ℚ (X.coact 1)), hc] at hw
  have h2 := congrArg (TensorProduct.lid ℚ (LaurentPolynomial ℚ)) hw
  simp only [TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, Algebra.linearMap_apply,
    map_one, TensorProduct.lid_tmul, one_smul] at h2
  have h3 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)) h2
  rw [map_one, LaurentPolynomial.eval₂_T] at h3
  norm_num at h3

/-- For `Ǧ = 𝔾_m` with the identity cocharacter, the weight-one piece is where the coaction is
`v ↦ v ⊗ T`: the grading is the `𝔾_m`-weight with the sign `t·v = tⁿ v`, not `t⁻ⁿ v`.
Catalogue: rt-con-abelian-subcategory-rep-2-finite-dimensional-graded-k-comodu. -/
theorem coact_of_mem_grading_one_id {V : Type u} [AddCommGroup V] [Module ℚ V]
    (X : HopfAlgebra.CocharacterGradedComodule (BialgHom.id ℚ (LaurentPolynomial ℚ)) V) (v : V)
    (hv : v ∈ X.grading 1) :
    X.coact v = v ⊗ₜ[ℚ] (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) := by
  have hw := X.weight 1 v hv
  have hid : (BialgHom.id ℚ (LaurentPolynomial ℚ)).toLinearMap = LinearMap.id := rfl
  rwa [hid, LinearMap.lTensor_id, LinearMap.id_apply] at hw

/-- The weight-one character `t ↦ t` of `Ǧ = 𝔾_m` under the identity cocharacter: the line `ℚ`
with coaction `v ↦ v ⊗ T`, graded in degree `1`.
Catalogue: rt-con-abelian-subcategory-rep-2-finite-dimensional-graded-k-comodu. -/
noncomputable def weightOneLine :
    HopfAlgebra.CocharacterGradedComodule (BialgHom.id ℚ (LaurentPolynomial ℚ)) ℚ where
  coact := LinearMap.toSpanSingleton ℚ _
    ((1 : ℚ) ⊗ₜ[ℚ] (LaurentPolynomial.T 1 : LaurentPolynomial ℚ))
  coassoc := by
    ext
    simp
  coact_counit := by
    ext
    simp
  finiteDimensional := inferInstance
  grading n := if n = 1 then ⊤ else ⊥
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_def.2 fun i => ?_, eq_top_iff.2 (le_iSup_of_le 1 (by simp))⟩
    by_cases hi : i = 1
    · subst hi
      rw [iSup₂_eq_bot.2 fun j hj => if_neg hj]
      exact disjoint_bot_right
    · simp [hi]
  weight n v hv := by
    have hid : (BialgHom.id ℚ (LaurentPolynomial ℚ)).toLinearMap = LinearMap.id := rfl
    rw [hid, LinearMap.lTensor_id, LinearMap.id_apply]
    by_cases hn : n = 1
    · subst hn
      simp [TensorProduct.smul_tmul']
    · simp only [hn, if_false, Submodule.mem_bot] at hv
      subst hv
      simp

/-- The weight-one character of `Ǧ = 𝔾_m` as an object of `Rep_{2ρ}(Ǧ)♮` for the identity
cocharacter: the line `ℚ` with coaction `v ↦ v ⊗ T`, graded in degree `1`.
Catalogue: rt-con-abelian-subcategory-rep-2-finite-dimensional-graded-k-comodu. -/
noncomputable def weightOneObj :
    HopfAlgebra.CocharacterGradedComodCat.{0, 0} (BialgHom.id ℚ (LaurentPolynomial ℚ)) :=
  ⟨ℚ, weightOneLine⟩

/-- Multiplication by `2` on the weight-one line. This is a non-identity, non-zero endomorphism
of `weightOneObj` in `Rep_{2ρ}(Ǧ)♮`: it commutes with the coaction `v ↦ v ⊗ T` and keeps
degree `1`.
Catalogue: rt-con-abelian-subcategory-rep-2-finite-dimensional-graded-k-comodu. -/
noncomputable def doubleHom :
    HopfAlgebra.CocharacterGradedComodCat.Hom weightOneObj weightOneObj where
  toLinearMap := (2 : ℚ) • LinearMap.id
  coact_comp := by
    rw [LinearMap.rTensor_smul, LinearMap.rTensor_id, LinearMap.comp_smul, LinearMap.smul_comp,
      LinearMap.comp_id, LinearMap.id_comp]
  map_grading n v hv := Submodule.smul_mem _ _ hv

/-- `doubleHom` is neither zero nor the identity: it sends `1` to `2`.
Catalogue: rt-con-abelian-subcategory-rep-2-finite-dimensional-graded-k-comodu. -/
theorem doubleHom_apply_one :
    (show ℚ →ₗ[ℚ] ℚ from doubleHom.toLinearMap) 1 = 2 := by
  show (2 : ℚ) • (1 : ℚ) = 2
  norm_num

/-- For the trivial cocharacter, the line `ℚ` with coaction `v ↦ v ⊗ Tᵐ` (the `𝔾_m`-weight
`m` character), all in grading `0`. -/
noncomputable def lineT (m : ℤ) : HopfAlgebra.CocharacterGradedComodule trivialCochar ℚ where
  coact := LinearMap.toSpanSingleton ℚ _
    ((1 : ℚ) ⊗ₜ[ℚ] (LaurentPolynomial.T m : LaurentPolynomial ℚ))
  coassoc := by
    ext
    simp
  coact_counit := by
    ext
    simp
  finiteDimensional := inferInstance
  grading n := if n = 0 then ⊤ else ⊥
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_def.2 fun i => ?_, eq_top_iff.2 (le_iSup_of_le 0 (by simp))⟩
    by_cases hi : i = 0
    · subst hi
      rw [iSup₂_eq_bot.2 fun j hj => if_neg hj]
      exact disjoint_bot_right
    · simp [hi]
  weight n v hv := by
    have hρ : trivialCochar.toLinearMap =
        Algebra.linearMap ℚ (LaurentPolynomial ℚ) ∘ₗ Coalgebra.counit := by
      ext x; rfl
    by_cases hn : n = 0
    · subst hn
      rw [hρ]
      simp [TensorProduct.smul_tmul']
    · simp only [hn, if_false, Submodule.mem_bot] at hv
      subst hv
      simp

/-- Non-instance: a `k`-linear map preserving the grading need not be a morphism. For the trivial
cocharacter both `lineT 1` and `lineT 0` are the line in grading `0`, but every morphism between
them (a map commuting with the coactions `v ↦ v ⊗ T` and `v ↦ v ⊗ 1`) is zero, so the identity of
`ℚ` is not one.
Catalogue: rt-con-abelian-subcategory-rep-2-finite-dimensional-graded-k-comodu. -/
theorem hom_lineT_one_lineT_zero
    (f : (⟨ℚ, lineT 1⟩ : HopfAlgebra.CocharacterGradedComodCat trivialCochar) ⟶ ⟨ℚ, lineT 0⟩) :
    f.toLinearMap = 0 := by
  apply LinearMap.ext_ring
  have h := LinearMap.congr_fun f.coact_comp 1
  simp only [lineT, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul,
    LinearMap.rTensor_tmul, TensorProduct.smul_tmul'] at h
  have h2 := congrArg (TensorProduct.lid ℚ (LaurentPolynomial ℚ)) h
  simp only [TensorProduct.lid_tmul, LaurentPolynomial.T_zero, smul_eq_mul, mul_one] at h2
  rw [LinearMap.zero_apply]
  by_contra hc
  have h3 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 (2 : ℚ) two_ne_zero))
    (smul_right_injective (LaurentPolynomial ℚ) hc h2)
  rw [map_one, LaurentPolynomial.eval₂_T] at h3
  norm_num at h3

end Rep.ShearingSanity
