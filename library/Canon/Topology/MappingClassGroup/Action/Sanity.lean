import Canon.Topology.MappingClassGroup.Action

open Matrix CategoryTheory
open scoped MatrixGroups UpperHalfPlane

universe w w'

noncomputable section

namespace OnePoint

/-- The entries of `SL(2, ℤ) → GL(2, K)` are the integer entries cast to `K`. -/
private theorem mapGL_apply {K : Type*} [CommRing K] (γ : SL(2, ℤ)) (i j : Fin 2) :
    (Matrix.SpecialLinearGroup.mapGL K γ : Matrix (Fin 2) (Fin 2) K) i j = ((γ i j : ℤ) : K) := by
  rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
    RingHom.mapMatrix_apply, Matrix.map_apply]
  simp

/-- `T = (1 1; 0 1)` acts on the Riemann sphere as the translation `z ↦ z + 1`, fixing `∞`. -/
theorem psl_T_smul :
    (QuotientGroup.mk ModularGroup.T : PSL(2, ℤ)) • (∞ : OnePoint ℂ) = ∞ ∧
      ∀ z : ℂ, (QuotientGroup.mk ModularGroup.T : PSL(2, ℤ)) • (z : OnePoint ℂ) =
        ((z + 1 : ℂ) : OnePoint ℂ) := by
  refine ⟨?_, fun z => ?_⟩
  · rw [psl_mk_smul]
    show Matrix.SpecialLinearGroup.mapGL ℂ ModularGroup.T • (∞ : OnePoint ℂ) = ∞
    rw [smul_infty_eq_self_iff, mapGL_apply]
    simp
  · rw [psl_mk_smul]
    show Matrix.SpecialLinearGroup.mapGL ℂ ModularGroup.T • (z : OnePoint ℂ) = _
    rw [smul_some_eq_ite]
    simp [mapGL_apply]

/-- `S = (0 -1; 1 0)` sends `0` to `∞`, `∞` to `0`, and `z ≠ 0` to `-1/z`. -/
theorem psl_S_smul :
    (QuotientGroup.mk ModularGroup.S : PSL(2, ℤ)) • ((0 : ℂ) : OnePoint ℂ) = ∞ ∧
      (QuotientGroup.mk ModularGroup.S : PSL(2, ℤ)) • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) ∧
      ∀ z : ℂ, z ≠ 0 → (QuotientGroup.mk ModularGroup.S : PSL(2, ℤ)) • (z : OnePoint ℂ) =
        ((-1 / z : ℂ) : OnePoint ℂ) := by
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · rw [psl_mk_smul]
    show Matrix.SpecialLinearGroup.mapGL ℂ ModularGroup.S • ((0 : ℂ) : OnePoint ℂ) = ∞
    rw [smul_some_eq_ite]
    simp [mapGL_apply]
  · rw [psl_mk_smul]
    show Matrix.SpecialLinearGroup.mapGL ℂ ModularGroup.S • (∞ : OnePoint ℂ) = _
    rw [smul_infty_eq_ite]
    simp [mapGL_apply]
  · rw [psl_mk_smul]
    show Matrix.SpecialLinearGroup.mapGL ℂ ModularGroup.S • (z : OnePoint ℂ) = _
    rw [smul_some_eq_ite]
    simp [mapGL_apply, hz]

/-- On the upper half-plane `ℍ ⊂ ℂ̂` the action agrees with the action of `PSL(2, ℤ)` on `ℍ`. -/
theorem psl_smul_coe_upperHalfPlane (γ : PSL(2, ℤ)) (z : ℍ) :
    γ • ((z : ℂ) : OnePoint ℂ) = (((γ • z : ℍ) : ℂ) : OnePoint ℂ) := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective γ
  have key : (QuotientGroup.mk γ : PSL(2, ℤ)) • z = γ • z := by
    change (QuotientGroup.mk (Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ) γ) : PSL(2, ℝ)) • z =
      γ • z
    rw [UpperHalfPlane.psl_mk_smul]
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  have hd : (Matrix.SpecialLinearGroup.mapGL ℂ γ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z +
      (Matrix.SpecialLinearGroup.mapGL ℂ γ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
    simpa [mapGL_apply, UpperHalfPlane.denom] using
      UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) z
  rw [key, UpperHalfPlane.coe_specialLinearGroup_apply, psl_mk_smul]
  show Matrix.SpecialLinearGroup.mapGL ℂ γ • ((z : ℂ) : OnePoint ℂ) = _
  rw [smul_some_eq_ite, if_neg hd]
  simp [mapGL_apply]

end OnePoint

namespace Representation

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

/-- `g` acts on the generators `V ⊆ ΛV` by `ρ g`. -/
theorem exteriorAlgebra_apply_ι (ρ : Representation R G V) (g : G) (v : V) :
    ρ.exteriorAlgebra g (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι R (ρ g v) :=
  ExteriorAlgebra.map_apply_ι (ρ g) v

/-- A faithful representation `V` gives a faithful action on `ΛV`. -/
theorem exteriorAlgebra_injective (ρ : Representation R G V) (hρ : Function.Injective ρ) :
    Function.Injective ρ.exteriorAlgebra := by
  intro g h hgh
  refine hρ (LinearMap.ext fun v => ?_)
  have := DFunLike.congr_fun hgh (ExteriorAlgebra.ι R v)
  change ExteriorAlgebra.map (ρ g) (ExteriorAlgebra.ι R v) =
    ExteriorAlgebra.map (ρ h) (ExteriorAlgebra.ι R v) at this
  rwa [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.ι_inj] at this

/-- After twisting a `ΛV`-module by `g`, `ι v` acts as `ι (ρ g⁻¹ v)` did. -/
theorem exteriorAlgebraTwist_ι_smul (ρ : Representation R G V) (g : G)
    (M : ModuleCat.{w} (ExteriorAlgebra R V)) (v : V) (m : M) :
    ExteriorAlgebra.ι R v • (show (ρ.exteriorAlgebraTwist g).obj M from m) =
      ExteriorAlgebra.ι R (ρ g⁻¹ v) • m :=
  congrArg (· • m) (ExteriorAlgebra.map_apply_ι (ρ g⁻¹) v)

/-- Twisting by `h` and then by `g` is twisting by `g h`: the twists form a left action. -/
theorem exteriorAlgebraTwist_twist_smul (ρ : Representation R G V) (g h : G)
    (M : ModuleCat.{w} (ExteriorAlgebra R V)) (a : ExteriorAlgebra R V) (m : M) :
    a • (show (ρ.exteriorAlgebraTwist g).obj ((ρ.exteriorAlgebraTwist h).obj M) from m) =
      (show M from a • (show (ρ.exteriorAlgebraTwist (g * h)).obj M from m)) := by
  change ρ.exteriorAlgebra h⁻¹ (ρ.exteriorAlgebra g⁻¹ a) • m = ρ.exteriorAlgebra (g * h)⁻¹ a • m
  rw [_root_.mul_inv_rev, map_mul, AlgEquiv.mul_apply]

section Derived

variable [HasDerivedCategory.{w'} (ModuleCat.{w} (ExteriorAlgebra R V))]

/-- On `D(ΛV-Mod)` the twist by `g` sends the module `M` placed in degree `0` to the twisted module
`g · M` placed in degree `0`. -/
theorem exteriorAlgebraDerivedTwist_singleFunctor (ρ : Representation R G V) (g : G)
    (M : ModuleCat.{w} (ExteriorAlgebra R V)) :
    Nonempty ((ρ.exteriorAlgebraDerivedTwist g).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{w} (ExteriorAlgebra R V)) 0).obj M) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((ρ.exteriorAlgebraTwist g).obj M)) :=
  ⟨((ρ.exteriorAlgebraTwist g).mapDerivedCategorySingleFunctor 0).app M⟩

/-- The twist by the identity element acts on `D(ΛV-Mod)` as the identity functor. -/
theorem exteriorAlgebraDerivedTwist_one (ρ : Representation R G V) :
    Nonempty (ρ.exteriorAlgebraDerivedTwist.{w, w'} 1 ≅ 𝟭 _) := by
  have e : ρ.exteriorAlgebraTwist.{w} 1 ≅ 𝟭 _ :=
    ModuleCat.restrictScalarsId' _ (by
      ext a
      simp [map_one])
  exact ⟨Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    (((ρ.exteriorAlgebraTwist 1).mapHomologicalComplex _) ⋙ DerivedCategory.Q)
    DerivedCategory.Q (ρ.exteriorAlgebraTwist 1).mapDerivedCategory _
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e _ ≪≫
      Functor.mapHomologicalComplexIdIso _ _) _ ≪≫ Functor.leftUnitor _)⟩

/-- Twisting `D(ΛV-Mod)` by `h` and then by `g` is twisting by `g h`: the derived twists form a
left action. -/
theorem exteriorAlgebraDerivedTwist_comp (ρ : Representation R G V) (g h : G) :
    Nonempty (ρ.exteriorAlgebraDerivedTwist.{w, w'} h ⋙ ρ.exteriorAlgebraDerivedTwist g ≅
      ρ.exteriorAlgebraDerivedTwist (g * h)) := by
  have e : ρ.exteriorAlgebraTwist.{w} h ⋙ ρ.exteriorAlgebraTwist g ≅
      ρ.exteriorAlgebraTwist (g * h) :=
    (ModuleCat.restrictScalarsComp' _ _ _ (by
      ext a
      simp only [_root_.mul_inv_rev, map_mul, RingHom.coe_comp, Function.comp_apply]
      rfl)).symm
  exact ⟨Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ ρ.exteriorAlgebraDerivedTwist h ⋙ ρ.exteriorAlgebraDerivedTwist g)
    (DerivedCategory.Q ⋙ ρ.exteriorAlgebraDerivedTwist (g * h)) _ _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (ρ.exteriorAlgebraTwist h).mapDerivedCategoryFactors _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (ρ.exteriorAlgebraTwist g).mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso e _) _ ≪≫
      (ρ.exteriorAlgebraTwist (g * h)).mapDerivedCategoryFactors.symm)⟩

/-- On `D^b(ΛV-Mod)` the twist by `g` sends the module `M` placed in degree `0` (a bounded
object) to the twisted module `g · M` placed in degree `0`. -/
theorem exteriorAlgebraBoundedTwist_singleFunctor (ρ : Representation R G V) (g : G)
    (M : ModuleCat.{w} (ExteriorAlgebra R V)) :
    Nonempty (((ρ.exteriorAlgebraBoundedTwist g).obj
        ⟨(DerivedCategory.singleFunctor (ModuleCat.{w} (ExteriorAlgebra R V)) 0).obj M,
          ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩⟩).obj ≅
      (DerivedCategory.singleFunctor _ 0).obj ((ρ.exteriorAlgebraTwist g).obj M)) :=
  ⟨((ρ.exteriorAlgebraTwist g).mapDerivedCategorySingleFunctor 0).app M⟩

/-- Twisting `D^b(ΛV-Mod)` by `h` and then by `g` is twisting by `g h`: the bounded twists form a
left action. -/
theorem exteriorAlgebraBoundedTwist_comp (ρ : Representation R G V) (g h : G) :
    Nonempty (ρ.exteriorAlgebraBoundedTwist.{w, w'} h ⋙ ρ.exteriorAlgebraBoundedTwist g ≅
      ρ.exteriorAlgebraBoundedTwist (g * h)) := by
  obtain ⟨e⟩ := ρ.exteriorAlgebraDerivedTwist_comp.{w, w'} g h
  exact ⟨Functor.fullyFaithfulCancelRight DerivedCategory.Bounded.ι
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (ObjectProperty.liftCompιIso _ _ _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (ObjectProperty.liftCompιIso _ _ _) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫
      (ObjectProperty.liftCompιIso _ _ _).symm)⟩

end Derived

end Representation
