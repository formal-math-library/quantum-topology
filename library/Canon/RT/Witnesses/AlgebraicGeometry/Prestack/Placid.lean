import Canon.AlgebraicGeometry.Prestack.Placid
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.RingHom.Smooth

open CategoryTheory Limits AlgebraicGeometry MvPolynomial

namespace RT.Witnesses.AlgebraicGeometry.Prestack.Placid

/-- The inclusion `ℤ[x_1, …, x_n] → ℤ[x_0, …, x_n]`, `x_i ↦ x_{i+1}`. -/
noncomputable def polyStep (n : ℕ) :
    CommRingCat.of (MvPolynomial (Fin n) ℤ) ⟶ CommRingCat.of (MvPolynomial (Fin (n + 1)) ℤ) :=
  CommRingCat.ofHom (rename Fin.succ).toRingHom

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

/-- `aInf`: infinite-dimensional affine space `𝔸^∞_ℤ = lim_n 𝔸ⁿ_ℤ = Spec (colim_n ℤ[x_1, …, x_n])`
over `Spec ℤ`, with its placid presentation by the finite-type smooth `𝔸ⁿ_ℤ` and the smooth affine
coordinate projections (the pro-smooth example of Ben-Zvi–Sakellaridis–Venkatesh,
[ben-zvi-sakellaridis-venkatesh-relative], §B.7.3). -/
noncomputable def aInf : PlacidPresentation aInfToBase where
  ι := ℕᵒᵖ
  D := affSys
  toBase := affToBase
  isPlacidSystem := isPlacidSystem_affSys
  cone := Scheme.Spec.mapCone (colimit.cocone polySys).op
  isLimit := isLimitOfPreserves Scheme.Spec (colimit.isColimit polySys).op
  iso := Iso.refl _
  comm i := by
    change 𝟙 _ ≫ Spec.map (colimit.ι polySys i.unop) ≫
      Spec.map (CommRingCat.zIsInitial.to (polySys.obj i.unop)) = aInfToBase
    rw [Category.id_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.zIsInitial.hom_ext _ _)

end RT.Witnesses.AlgebraicGeometry.Prestack.Placid
