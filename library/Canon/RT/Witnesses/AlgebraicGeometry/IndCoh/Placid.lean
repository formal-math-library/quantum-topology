import Canon.AlgebraicGeometry.IndCoh.Placid
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.RingHom.Smooth

open CategoryTheory Limits AlgebraicGeometry MvPolynomial

namespace RT.Witnesses.AlgebraicGeometry.IndCoh.Placid

/-- The inclusion `ℤ[x_1, …, x_n] → ℤ[x_0, …, x_n]`, `x_i ↦ x_{i+1}`. -/
noncomputable def polyStep (n : ℕ) :
    CommRingCat.of (MvPolynomial (Fin n) ℤ) ⟶ CommRingCat.of (MvPolynomial (Fin (n + 1)) ℤ) :=
  CommRingCat.ofHom (rename Fin.succ).toRingHom

/-- The retraction `ℤ[x_0, …, x_n] → ℤ[x_1, …, x_n]`, `x_0 ↦ 0`, `x_{i+1} ↦ x_i`. -/
noncomputable def polyRetract (n : ℕ) :
    CommRingCat.of (MvPolynomial (Fin (n + 1)) ℤ) ⟶ CommRingCat.of (MvPolynomial (Fin n) ℤ) :=
  CommRingCat.ofHom (aeval (Fin.cases (0 : MvPolynomial (Fin n) ℤ) X)).toRingHom

theorem polyStep_polyRetract (n : ℕ) : polyStep n ≫ polyRetract n = 𝟙 _ := by
  ext1
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [polyStep, polyRetract]
  · simp [polyStep, polyRetract]

/-- The system `n ↦ ℤ[x_1, …, x_n]` of polynomial rings. -/
noncomputable def polySys : ℕ ⥤ CommRingCat.{0} :=
  Functor.ofSequence polyStep

/-- Each step adjoins one polynomial variable, hence is smooth. -/
theorem smooth_polyStep (n : ℕ) : (polyStep n).hom.Smooth := by
  have e : (polyStep n).hom =
      (finSuccEquiv ℤ n).symm.toRingEquiv.toRingHom.comp
        (algebraMap (MvPolynomial (Fin n) ℤ) (Polynomial (MvPolynomial (Fin n) ℤ))) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [polyStep]
    · refine (finSuccEquiv ℤ n).eq_symm_apply.mpr ?_
      change finSuccEquiv ℤ n (rename Fin.succ (X i)) = _
      rw [rename_X, finSuccEquiv_X_succ]
      rfl
  have : Algebra.Smooth (MvPolynomial (Fin n) ℤ) (Polynomial (MvPolynomial (Fin n) ℤ)) :=
    ⟨inferInstance, inferInstance⟩
  rw [e]
  exact RingHom.Smooth.comp (RingHom.smooth_algebraMap.mpr this)
    (RingHom.Smooth.of_bijective (finSuccEquiv ℤ n).symm.bijective)

/-- Every transition map of `polySys` is smooth. -/
theorem smooth_polySys_map {i j : ℕ} (f : i ⟶ j) : (polySys.map f).hom.Smooth := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
  induction d with
  | zero =>
    rw [Subsingleton.elim f (𝟙 _), polySys.map_id]
    exact RingHom.Smooth.id _
  | succ d ih =>
    rw [Subsingleton.elim f (homOfLE (Nat.le_add_right i d) ≫ homOfLE (Nat.le_add_right _ 1)),
      Functor.map_comp, CommRingCat.hom_comp]
    exact RingHom.Smooth.comp (ih _) (by
      rw [polySys, Functor.ofSequence_map_homOfLE_succ]; exact smooth_polyStep _)

/-- The system `n ↦ 𝔸ⁿ_ℤ` with the projections `𝔸ⁿ⁺¹_ℤ → 𝔸ⁿ_ℤ` forgetting the first coordinate. -/
noncomputable def affSys : ℕᵒᵖ ⥤ Scheme.{0} :=
  polySys.op ⋙ Scheme.Spec

/-- The structure maps `𝔸ⁿ_ℤ → Spec ℤ`. -/
noncomputable def affToBase :
    affSys ⟶ (Functor.const ℕᵒᵖ).obj (Spec (CommRingCat.of ℤ)) where
  app n := Spec.map (CommRingCat.zIsInitial.to (polySys.obj n.unop))
  naturality _ _ f := by
    change Spec.map (polySys.map f.unop) ≫ Spec.map (CommRingCat.zIsInitial.to _) =
      Spec.map (CommRingCat.zIsInitial.to _) ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.zIsInitial.hom_ext _ _)

/-- `n ↦ 𝔸ⁿ_ℤ` is a placid system over `Spec ℤ`. -/
theorem isPlacidSystem_affSys : IsPlacidSystem affSys affToBase := by
  refine ⟨inferInstance, fun n => ⟨?_, ?_⟩, fun i j f => ⟨?_, ?_⟩⟩
  · change LocallyOfFiniteType (Spec.map (CommRingCat.zIsInitial.to (polySys.obj n.unop)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType),
      show (CommRingCat.zIsInitial.to (polySys.obj n.unop)).hom =
        algebraMap ℤ (MvPolynomial (Fin n.unop) ℤ) from RingHom.ext_int _ _]
    exact RingHom.finiteType_algebraMap.mpr
      (inferInstance : Algebra.FiniteType ℤ (MvPolynomial (Fin n.unop) ℤ))
  · change QuasiCompact (Spec.map (CommRingCat.zIsInitial.to (polySys.obj n.unop)))
    infer_instance
  · change Smooth (Spec.map (polySys.map f.unop))
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact smooth_polySys_map f.unop
  · change IsAffineHom (Spec.map (polySys.map f.unop))
    infer_instance

/-- The structure map `𝔸^∞_ℤ → Spec ℤ`. -/
noncomputable def aInfToBase : Spec (colimit polySys) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.zIsInitial.to (colimit polySys))

/-- The limit cone `𝔸^∞_ℤ → 𝔸ⁿ_ℤ`. -/
noncomputable def aInfCone : Cone affSys :=
  Scheme.Spec.mapCone (colimit.cocone polySys).op

/-- `𝔸^∞_ℤ = lim_n 𝔸ⁿ_ℤ`. -/
noncomputable def isLimitAInfCone : IsLimit aInfCone :=
  isLimitOfPreserves Scheme.Spec (colimit.isColimit polySys).op

theorem aInfCone_π_toBase (i : ℕᵒᵖ) : aInfCone.π.app i ≫ affToBase.app i = aInfToBase := by
  change Spec.map (colimit.ι polySys i.unop) ≫
    Spec.map (CommRingCat.zIsInitial.to (polySys.obj i.unop)) = aInfToBase
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.zIsInitial.hom_ext _ _)

/-- The standard placid presentation of `𝔸^∞_ℤ` over `Spec ℤ` by the `𝔸ⁿ_ℤ`. -/
noncomputable def aInf : PlacidPresentation aInfToBase where
  ι := ℕᵒᵖ
  D := affSys
  toBase := affToBase
  isPlacidSystem := isPlacidSystem_affSys
  cone := aInfCone
  isLimit := isLimitAInfCone
  iso := Iso.refl _
  comm i := (Category.id_comp _).trans (aInfCone_π_toBase i)

/-- The coordinate projection `𝔸ⁿ⁺¹_ℤ → 𝔸ⁿ_ℤ`, a transition map of `affSys`. -/
noncomputable def proj (n : ℕ) : affSys.obj (Opposite.op (n + 1)) ⟶ affSys.obj (Opposite.op n) :=
  affSys.map (homOfLE (Nat.le_succ n)).op

theorem proj_eq (n : ℕ) : proj n = Spec.map (polyStep n) :=
  congrArg Spec.map (Functor.ofSequence_map_homOfLE_succ polyStep n)

/-- The coordinate projection `𝔸ⁿ⁺¹_ℤ → 𝔸ⁿ_ℤ` is surjective: the zero section splits it. -/
theorem surjective_proj (n : ℕ) : Surjective (proj n) := by
  have h : Spec.map (polyRetract n) ≫ proj n = 𝟙 _ := by
    rw [proj_eq]
    exact (Spec.map_comp (polyStep n) (polyRetract n)).symm.trans
      ((congrArg Spec.map (polyStep_polyRetract n)).trans (Spec.map_id _))
  have : Surjective (Spec.map (polyRetract n) ≫ proj n) := by
    rw [h]; exact inferInstanceAs (Surjective (𝟙 (Spec _)))
  exact Surjective.of_comp (Spec.map (polyRetract n)) (proj n)

theorem aInfCone_π_proj (n : ℕ) :
    aInfCone.π.app (Opposite.op (n + 1)) ≫ proj n = aInfCone.π.app (Opposite.op n) :=
  (aInfCone.w _)

/-- `aInfIdFactorization`: the identity of infinite-dimensional affine space
`𝔸^∞_ℤ = lim_n 𝔸ⁿ_ℤ` is a placid morphism, factored through the smooth surjective coordinate
projections `𝔸ⁿ⁺¹_ℤ → 𝔸ⁿ_ℤ` (stage `n + 1` of the source presentation covers stage `n` of the
target presentation); the pro-smooth example of
ben-zvi-sakellaridis-venkatesh-relative, [Ras17c, Sec. 4.10]. -/
noncomputable def aInfIdFactorization :
    PlacidPresentation.SmoothCoveringFactorization aInf aInf (𝟙 _) where
  idx j := Opposite.op (j.unop + 1)
  map j := proj j.unop
  smooth j := (isPlacidSystem_affSys.2.2 _).1
  surjective j := surjective_proj j.unop
  map_toBase j := affToBase.naturality _ |>.trans (Category.comp_id _)
  comm j := by
    simp only [aInf, Iso.refl_inv, Category.id_comp]
    exact aInfCone_π_proj j.unop

/-- The identity of `𝔸^∞_ℤ` is a placid morphism. -/
theorem isPlacidHom_aInf_id : IsPlacidHom aInfToBase aInfToBase (𝟙 _) :=
  ⟨aInf, aInf, ⟨aInfIdFactorization⟩⟩

/-- The system `n ↦ 𝔸ⁿ_ℤ` in `Sch^aff_ft` over `Spec ℤ`. -/
noncomputable def affFtSys : ℕᵒᵖ ⥤ AffineFiniteType (Spec (CommRingCat.of ℤ)) :=
  (affineFiniteType _).lift (Over.lift affSys affToBase) fun n =>
    ⟨inferInstanceAs (IsAffine (Spec _)), (isPlacidSystem_affSys.2.1 n).1,
      (isPlacidSystem_affSys.2.1 n).2⟩

/-- `aInfApproximation`: the affine scheme `𝔸^∞_ℤ = Spec ℤ[x_1, x_2, …]`, not of finite type
over `Spec ℤ`, as the limit `lim_n 𝔸ⁿ_ℤ` of the affine schemes of finite type `𝔸ⁿ_ℤ` along the
coordinate projections, the limit taken in `Over (Spec ℤ)` (glc-ii-kac-moody-fle, §Appendix A
introduction). -/
noncomputable def aInfApproximation : AffineApproximation (Over.mk aInfToBase) where
  ι := ℕᵒᵖ
  D := affFtSys
  cone := Over.liftCone affSys affToBase aInfCone aInfToBase aInfCone_π_toBase
  isLimit := Over.isLimitLiftCone affSys affToBase aInfCone aInfToBase aInfCone_π_toBase
    isLimitAInfCone
  iso := Iso.refl _

end RT.Witnesses.AlgebraicGeometry.IndCoh.Placid
