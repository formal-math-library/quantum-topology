import Canon.RepresentationTheory.Springer.Exotic.Koszul
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.GradedObject.Single
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Field.ZMod

universe u

open CategoryTheory Limits

namespace RT.Witnesses.RepresentationTheory.Springer.Exotic.Koszul

variable (k : Type) [Field k]

/-- The structure sheaf of the point `Spec k`: the line `k`. -/
abbrev line : ModuleCat.{0} k := ModuleCat.of k k

variable {k}

/-- Every indecomposable `k`-vector space is a line. -/
theorem nonempty_iso_line_of_indecomposable {F : ModuleCat.{0} k} (hF : Indecomposable F) :
    Nonempty (F ≅ line k) := by
  have hnt : Nontrivial F := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hF.1 (ModuleCat.isZero_of_subsingleton F)
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  obtain ⟨Z, hYZ⟩ := Submodule.exists_isCompl (Submodule.span k {v})
  let e : F ≅ ModuleCat.of k (Submodule.span k {v}) ⊞ ModuleCat.of k Z :=
    (Submodule.prodEquivOfIsCompl _ _ hYZ).symm.toModuleIso ≪≫ (ModuleCat.biprodIsoProd
      (ModuleCat.of k (Submodule.span k {v})) (ModuleCat.of k Z)).symm
  rcases hF.2 _ _ e with hY | hZ
  · exfalso
    rw [ModuleCat.isZero_of_iff_subsingleton] at hY
    have h0 : (⟨v, Submodule.mem_span_singleton_self v⟩ : Submodule.span k {v}) = 0 :=
      Subsingleton.elim _ _
    exact hv (congrArg Subtype.val h0)
  · rw [ModuleCat.isZero_of_iff_subsingleton] at hZ
    have hY : Submodule.span k {v} = ⊤ :=
      eq_top_of_isCompl_bot (Submodule.eq_bot_of_subsingleton (p := Z) ▸ hYZ)
    exact ⟨((LinearEquiv.ofTop _ hY).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton k F v hv).symm).toModuleIso⟩

/-- The line `k` is indecomposable. -/
theorem indecomposable_line : Indecomposable (line k) := by
  refine ⟨fun h => ?_, fun Y Z e => ?_⟩
  · rw [ModuleCat.isZero_of_iff_subsingleton] at h
    exact one_ne_zero (Subsingleton.elim (1 : k) 0)
  · let f : k ≃ₗ[k] (Y × Z) := (e ≪≫ ModuleCat.biprodIsoProd Y Z).toLinearEquiv
    have : FiniteDimensional k (Y × Z) := Module.Finite.equiv f
    have : Module.Finite k Y :=
      Module.Finite.of_surjective (LinearMap.fst k Y Z) LinearMap.fst_surjective
    have : Module.Finite k Z :=
      Module.Finite.of_surjective (LinearMap.snd k Y Z) LinearMap.snd_surjective
    have h := f.symm.finrank_eq
    rw [Module.finrank_self, Module.finrank_prod] at h
    rcases Nat.eq_zero_or_pos (Module.finrank k Y) with hY | hY
    · left
      rw [ModuleCat.isZero_iff_subsingleton]
      exact (Module.finrank_zero_iff (R := k)).mp hY
    · right
      rw [ModuleCat.isZero_iff_subsingleton]
      exact (Module.finrank_zero_iff (R := k)).mp (by omega)

variable (k)

/-- The bundle `E = 𝒪 ⊕ 𝒪` on the point: the plane `k ⊞ k`. -/
noncomputable abbrev plane : ModuleCat.{0} k := line k ⊞ line k

/-- The indecomposable summands of `E = k ⊞ k` in `k`-vector spaces: the single isomorphism class
of the line `k`, summand through the first inclusion and projection. -/
noncomputable def planeSummands : IndecomposableSummands (plane k) Unit where
  obj _ := line k
  indecomposable _ := indecomposable_line
  isSummand _ := ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩
  injective _ _ _ := rfl
  exhaustive _ hF _ := ⟨(), nonempty_iso_line_of_indecomposable hF⟩

/-- The `Gm`-equivariant sheaves on the point: `ℤ`-graded `k`-vector spaces. -/
abbrev GradedVect : Type 1 := GradedObject ℤ (ModuleCat.{0} k)

/-- The total space of the line in weight `0` is the line: the coproduct of a family that is `k`
in degree `0` and initial elsewhere. -/
noncomputable def totalSingleIso (X : ModuleCat.{0} k) :
    (GradedObject.total ℤ (ModuleCat.{0} k)).obj ((GradedObject.single 0).obj X) ≅ X :=
  let c : Cofan (fun i : ℤ => (GradedObject.single 0).obj X i) :=
    Cofan.mk X fun i => if h : i = 0 then (GradedObject.singleObjApplyIsoOfEq 0 X i h).hom
      else (GradedObject.isInitialSingleObjApply 0 X i h).to X
  have h0 : c.inj 0 = (GradedObject.singleObjApplyIso 0 X).hom := by
    change (if h : (0 : ℤ) = 0 then (GradedObject.singleObjApplyIsoOfEq 0 X 0 h).hom
      else (GradedObject.isInitialSingleObjApply 0 X 0 h).to X) = _
    rw [dif_pos rfl]
  have hc : IsColimit c := Cofan.IsColimit.mk c
    (fun s => (GradedObject.singleObjApplyIso 0 X).inv ≫ s.inj 0)
    (fun s i => by
      by_cases h : i = 0
      · subst h
        rw [h0, Iso.hom_inv_id_assoc]
      · exact (GradedObject.isInitialSingleObjApply 0 X i h).hom_ext _ _)
    (fun s m hm => by
      rw [← hm 0, h0, Iso.inv_hom_id_assoc])
  colimit.isoColimitCocone ⟨c, hc⟩

/-- The `Gm`-equivariant bundles on the point for `E = k ⊞ k`: `CB = CS = CF` the `ℤ`-graded
vector spaces, `forget` the total space, the slice being the point both restrictions the identity;
`Ẽ₁ = Ẽ₁^S` is the line `k` in weight `0`, whose total space is `E₁ = k`. -/
noncomputable def planeSliceBundles :
    GmEquivariantSliceBundles (GradedObject.total ℤ (ModuleCat.{0} k)) (𝟭 (GradedVect k))
      (𝟭 (GradedVect k)) (plane k) Unit where
  summands := planeSummands k
  lift _ := (GradedObject.single 0).obj (line k)
  liftIso _ := totalSingleIso k (line k)
  sliceLift _ := (GradedObject.single 0).obj (line k)
  sliceIso _ := Iso.refl _

/-- The indecomposable summands of `E = 𝒪 ⊕ 𝒪` on the point `Spec 𝔽₃` (`𝔽₃`-vector spaces):
the line `𝔽₃`, in the one isomorphism class of indecomposable summands of `𝔽₃ ⊞ 𝔽₃`. -/
noncomputable def pointPlaneSummands : IndecomposableSummands (plane (ZMod 3)) Unit :=
  planeSummands (ZMod 3)

/-- The `Gm`-equivariant bundles on the point `Spec 𝔽₃` for `E = 𝒪 ⊕ 𝒪`: `Gm`-equivariant
sheaves are `ℤ`-graded `𝔽₃`-vector spaces, `forget` is the total space, and
`Ẽ₁ = Ẽ₁^S = 𝔽₃` in weight `0`. -/
noncomputable def pointPlaneSliceBundles :
    GmEquivariantSliceBundles (GradedObject.total ℤ (ModuleCat.{0} (ZMod 3)))
      (𝟭 (GradedVect (ZMod 3))) (𝟭 (GradedVect (ZMod 3))) (plane (ZMod 3)) Unit :=
  planeSliceBundles (ZMod 3)

end RT.Witnesses.RepresentationTheory.Springer.Exotic.Koszul
