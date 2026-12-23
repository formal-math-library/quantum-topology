import Canon.Lemmas.ComplementaryLemmas.Localization.ProjectiveLine
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.CocycleTwist
import Canon.RepresentationTheory.Lie.Localization.Derived

noncomputable section

universe w u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ComplementaryLemmas
open ComplementaryLemmas.Localization
open CochainComplex.Minus (quasiIso)

namespace BeilinsonBernstein.LocalizationData

variable {U : Type u} [Ring U] {X : Scheme.{u}} (D : LocalizationData U X)

/-- The elements of `Γ(X, V)` are the sections of `V` over `X`, on which `U` acts through the
global sections of the sheaf of rings.
Catalogue: rt-con-left-derived-localization-functor-l-delta-lambda. -/
theorem smul_Γ_obj (V : D.Modules) (u : U) (s : V.obj.val.obj (op ⊤)) :
    (u • (show D.Γ.obj V from s) : D.Γ.obj V) = D.toGlobalSections u • s := rfl

/-- Elements of `U` that go to zero in the global sections of the sheaf of rings are zero on the
global sections of all modules. -/
theorem smul_eq_zero {u : U} (hu : D.toGlobalSections u = 0) (V : D.Modules) (s : D.Γ.obj V) :
    u • s = 0 :=
  (congrArg (· • (show V.obj.val.obj (op ⊤) from s)) hu).trans (zero_smul _ _)

/-- Localization is left adjoint to global sections.
Catalogue: rt-con-left-derived-localization-functor-l-delta-lambda. -/
def adj : D.Δ ⊣ D.Γ := localizationQuasicoherentAdjunction D.toGlobalSections D.isQuasicoherent

/-- `A ⊗_U U` is `A`, for a map `U → A` of rings. -/
def tensorInductionSelfIso {A : Type u} [Ring A] (φ : U →+* A) :
    (ModuleCat.tensorInduction φ).obj (.of U U) ≅ .of A A :=
  ((tensorInductionAdjunction φ).corepresentableBy (.of U U)).uniqueUpToIso
    { homEquiv {N} := (ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf A ℕ N).toEquiv).trans
        (ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf U ℕ
          ((ModuleCat.restrictScalars φ).obj N)).toEquiv).symm
      homEquiv_comp g f := ModuleCat.hom_ext (LinearMap.ext fun u ↦
        (g.hom.map_smul (φ u) (f.hom 1)).symm) }

/-- The localization of `U` is the sheaf of rings itself.
Catalogue: rt-con-left-derived-localization-functor-l-delta-lambda. -/
theorem nonempty_Δ_obj_self_iso : Nonempty ((D.Δ.obj (.of U U)).obj ≅ SheafOfModules.unit D.𝒟) :=
  ⟨(SheafOfModules.localization D.𝒟).mapIso (tensorInductionSelfIso D.toGlobalSections) ≪≫
    localizationRingIso D.𝒟⟩

/-- On a bounded-above complex of projective modules the left derived functor is localization,
applied to each term.
Catalogue: rt-con-left-derived-localization-functor-l-delta-lambda. -/
theorem nonempty_leftDerived_obj_iso [HasDerivedCategory.{w} D.Modules]
    (K : CochainComplex.Minus (ModuleCat.{u} U)) (hK : ∀ i, Projective (K.obj.X i)) :
    Nonempty (D.leftDerived.obj ((quasiIso _).Q.obj K) ≅ D.Δ.mapMinusQ.obj K) :=
  have h := DerivedFunctor.isIso_app_of_projective (F := D.Δ.mapMinusQ)
    (fun _ _ f hK hL hf ↦ Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso _ (.up ℤ)) _
      (DerivedFunctor.quasiIso_mapHomologicalComplex_of_projective D.Δ f hK hL hf))
    (D.Δ.mapMinusQ.totalLeftDerived (quasiIso _).Q (quasiIso _))
    (D.Δ.mapMinusQ.totalLeftDerivedCounit (quasiIso _).Q (quasiIso _)) K hK
  ⟨@asIso _ _ _ _ ((D.Δ.mapMinusQ.totalLeftDerivedCounit (quasiIso _).Q (quasiIso _)).app K) h⟩

set_option backward.isDefEq.respectTransparency false in
/-- The functions on a scheme: here localization is the usual sheaf of a module on an affine scheme.
Catalogue: rt-con-left-derived-localization-functor-l-delta-lambda. -/
def functions (X : Scheme.{u}) : LocalizationData Γ(X, ⊤) X where
  𝒟 := X.ringCatSheaf
  ofFunctions := 𝟙 _
  isQuasicoherent := Scheme.Modules.isQuasicoherent_functionsModule (Y := X)
  toGlobalSections := .id _

section

variable (k : Type u) [CommRing k] [IsNoetherianRing k]

/-- The differential operators on the projective line, the flag variety of `sl₂`.
Catalogue: rt-con-left-derived-localization-functor-l-delta-lambda. -/
def flagLine :
    LocalizationData (UniversalEnvelopingAlgebra k (LieAlgebra.SpecialLinear.sl (Fin 2) k))
      (projectiveLine k).left where
  𝒟 := Scheme.diffOpSheaf _ (functionsOver (projectiveLine k).hom)
  ofFunctions := Scheme.toDiffOpSheaf _ _
  isQuasicoherent := isQuasicoherent_projectiveLine k
  toGlobalSections := projectiveLineHom k

/-- The Casimir element of `sl₂` is zero on the global sections of a module over the differential
operators on the projective line.
Catalogue: rt-con-left-derived-localization-functor-l-delta-lambda. -/
theorem casimir_smul (V : (flagLine k).Modules) (s : (flagLine k).Γ.obj V) : casimir k • s = 0 :=
  (flagLine k).smul_eq_zero (projectiveLineHom_casimir k) V s

end

end BeilinsonBernstein.LocalizationData

end
