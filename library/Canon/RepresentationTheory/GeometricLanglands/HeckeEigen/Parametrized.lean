import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel
import Canon.RepresentationTheory.GeometricLanglands.HeckeEigen.SpectralProjector
import Canon.AlgebraicGeometry.IndCoh.Hochschild

universe w v₁ u

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction Simplicial

namespace CategoryTheory.HeckeEigen

variable {C : Type*} [Category C] [MonoidalCategory C] {N : Type*} [Category N]
  [MonoidalLeftAction C N] [MonoidalRightAction C N] {S : Type*} [Category S]

/-- A Hecke eigen-object `m` of `N = M ⊗ QCoh(Z)` over `C_{Ran×Y}` is parametrized by `Y` when its
eigen-isomorphism at `s(S)`, `S ∈ Shv(Y)`, is the balancing `γ_S : s(S) ⋆ m ≅ m ⊗ s(S)` of the two
`Shv(Y)`-actions: the module functors `C_{Ran×Y} → N` over `C_{Ran×Y} ⊗_{Shv(Y)} C_{Ran×Y}`.
See more: agkrrv-restricted-variation, §13.6.6-13.6.7, (13.24).
Catalogue: rt-def-parametrized-hecke-category-hecke-y. -/
def IsParametrized (β : ∀ (V : C) (n : N) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W) (s : S ⥤ C)
    (γ : ∀ (T : S) (n : N), s.obj T ⊙ₗ n ≅ n ⊙ᵣ s.obj T) : ObjectProperty (HeckeEigen β) :=
  fun X => ∀ T, (X.eigen (s.obj T)).hom = (γ T X.obj).hom

/-- The parametrized Hecke category `Hecke_Y(Z, M)`: the full subcategory of `Hecke(Z, M)` over
`C_{Ran×Y}` on the eigen-objects parametrized by `Y`.
See more: agkrrv-restricted-variation, §13.6.6-13.6.7, (13.24).
Catalogue: rt-def-parametrized-hecke-category-hecke-y. -/
abbrev Parametrized (β : ∀ (V : C) (n : N) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W) (s : S ⥤ C)
    (γ : ∀ (T : S) (n : N), s.obj T ⊙ₗ n ≅ n ⊙ᵣ s.obj T) : Type _ :=
  (IsParametrized β s γ).FullSubcategory

/-- `oblv_{Hecke_Y,Z} : Hecke_Y(Z, M) → M ⊗ QCoh(Z)`, the value at the unit of `C_{Ran×Y}`.
See more: agkrrv-restricted-variation, §13.6.6-13.6.7, (13.25).
Catalogue: rt-def-parametrized-hecke-category-hecke-y. -/
def parametrizedOblv (β : ∀ (V : C) (n : N) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W) (s : S ⥤ C)
    (γ : ∀ (T : S) (n : N), s.obj T ⊙ₗ n ≅ n ⊙ᵣ s.obj T) : Parametrized β s γ ⥤ N :=
  (IsParametrized β s γ).ι ⋙ oblv β

variable {C' : Type*} [Category C'] [MonoidalCategory C'] [MonoidalLeftAction C' N]
  [MonoidalRightAction C' N]

/-- The `C_Ran`-bimodule `N` is the restriction of the `C_{Ran×Y}`-bimodule `N` along `(13.22)`
`φ : C_Ran ⥤ C_{Ran×Y}`: natural isomorphisms `V ⊙ₗ n ≅ φ V ⊙ₗ n`, `n ⊙ᵣ φ V ≅ n ⊙ᵣ V` carrying
every eigen-structure over `C_{Ran×Y}` to one over `C_Ran` (tensor and unit laws).
See more: agkrrv-restricted-variation, §13.6.8, (13.26).
Catalogue: rt-con-comparison-functor-parametrized-ordinary-hecke-category. -/
structure RestrictionData (φ : C' ⥤ C) (β : ∀ (V : C) (n : N) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W)
    (β' : ∀ (V : C') (n : N) (W : C'), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W) where
  resL (V : C') (n : N) : V ⊙ₗ n ≅ φ.obj V ⊙ₗ n
  resR (V : C') (n : N) : n ⊙ᵣ φ.obj V ≅ n ⊙ᵣ V
  resL_naturality {V W : C'} (f : V ⟶ W) (n : N) :
    f ⊵ₗ n ≫ (resL W n).hom = (resL V n).hom ≫ φ.map f ⊵ₗ n
  resR_naturality {V W : C'} (f : V ⟶ W) (n : N) :
    n ⊴ᵣ φ.map f ≫ (resR W n).hom = (resR V n).hom ≫ n ⊴ᵣ f
  resL_naturality_right (V : C') {n n' : N} (g : n ⟶ n') :
    V ⊴ₗ g ≫ (resL V n').hom = (resL V n).hom ≫ φ.obj V ⊴ₗ g
  resR_naturality_left (V : C') {n n' : N} (g : n ⟶ n') :
    g ⊵ᵣ φ.obj V ≫ (resR V n').hom = (resR V n).hom ≫ g ⊵ᵣ V
  transport_tensor (X : HeckeEigen β) (V W : C') :
    (resL (V ⊗ W) X.obj).hom ≫ (X.eigen (φ.obj (V ⊗ W))).hom ≫ (resR (V ⊗ W) X.obj).hom =
      (αₗ V W X.obj).hom ≫ V ⊴ₗ ((resL W X.obj).hom ≫ (X.eigen (φ.obj W)).hom ≫
        (resR W X.obj).hom) ≫ (β' V X.obj W).inv ≫ ((resL V X.obj).hom ≫
          (X.eigen (φ.obj V)).hom ≫ (resR V X.obj).hom) ⊵ᵣ W ≫ (αᵣ X.obj V W).inv
  transport_unit (X : HeckeEigen β) :
    (resL (𝟙_ C') X.obj).hom ≫ (X.eigen (φ.obj (𝟙_ C'))).hom ≫ (resR (𝟙_ C') X.obj).hom =
      (λₗ X.obj).hom ≫ (ρᵣ X.obj).inv

variable {φ : C' ⥤ C} {β : ∀ (V : C) (n : N) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W}
  {β' : ∀ (V : C') (n : N) (W : C'), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W}

/-- The comparison functor `(13.26) Hecke_Y(Z, M) → Hecke(Z, M)`: an eigen-object over
`C_{Ran×Y}` restricted along `φ`, `V ⋆ m ≅ φ(V) ⋆ m ≅ m ⊗ φ(V) ≅ m ⊗ V`; it commutes with
`oblv_{Hecke_Y,Z}` and `oblv_{Hecke,Z}`.
See more: agkrrv-restricted-variation, §13.6.8, (13.26).
Catalogue: rt-con-comparison-functor-parametrized-ordinary-hecke-category. -/
def parametrizedComparison (R : RestrictionData φ β β') (s : S ⥤ C)
    (γ : ∀ (T : S) (n : N), s.obj T ⊙ₗ n ≅ n ⊙ᵣ s.obj T) :
    Parametrized β s γ ⥤ HeckeEigen β' where
  obj X :=
    { obj := X.obj.obj
      eigen V := R.resL V X.obj.obj ≪≫ X.obj.eigen (φ.obj V) ≪≫ R.resR V X.obj.obj
      eigen_naturality f := by
        simp only [Iso.trans_hom, Category.assoc]
        rw [reassoc_of% (R.resL_naturality f _), reassoc_of% (X.obj.eigen_naturality (φ.map f)),
          R.resR_naturality]
      eigen_tensor V W := by simpa only [Iso.trans_hom] using R.transport_tensor X.obj V W
      eigen_unit := by simpa only [Iso.trans_hom] using R.transport_unit X.obj }
  map f := ⟨f.hom.hom, fun V => by
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% (R.resL_naturality_right V f.hom.hom), reassoc_of% (f.hom.comm (φ.obj V)),
      R.resR_naturality_left]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end CategoryTheory.HeckeEigen

namespace CategoryTheory.HeckeEigenObject

variable (k : Type*) (Z : Type v₁) [CommRing k] [CommRing Z] [Algebra k Z] {R : Type*} [Category R]
  [MonoidalCategory R] (ω : R ⥤ ModuleCat.{v₁} Z) [ω.Monoidal] (D : Type*) [Category D]
  [Preadditive D] [Linear k D] [MonoidalRightAction R D]

/-- The forgetful functor from Hecke eigen-objects to the underlying category `D`
(the `D(Gr_G)_crit`-modules). It forgets `Z` and `α_V`.
See more: frenkel-gaitsgory-local-geometric-langlands, §8.8, unnumbered (p. 64).
Catalogue: rt-con-induction-functor-ind-hecke-left-adjoint-forgetful-functor. -/
def oblv : HeckeEigenObject k Z ω D ⥤ D where
  obj M := M.obj
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Ind^Hecke`, from `D(Gr_G)_crit-mod` to Hecke eigen-objects, is the left adjoint of the
forgetful functor (explicitly `F ↦ ⊕_{V ∈ Irr Rep(Ǧ)} (F ⋆ F_{V*}) ⊗ V_{Z^reg}`).
See more: frenkel-gaitsgory-local-geometric-langlands, §8.8, unnumbered (p. 64).
Catalogue: rt-con-induction-functor-ind-hecke-left-adjoint-forgetful-functor. -/
def ind [(oblv k Z ω D).IsRightAdjoint] : D ⥤ HeckeEigenObject k Z ω D :=
  (oblv k Z ω D).leftAdjoint

end CategoryTheory.HeckeEigenObject

namespace CategoryTheory

variable {DH DK DL : Type*} [Category DH] [Category DK] [Category DL]

/-- The Whittaker averaging functor `Av^IW = Av^{I0_-,ψ_-}_{I0_-∩I0} ∘ Res : D_{I0I0} → D^{I0}_IW`:
restrict `I0`-equivariance to `I0 ∩ I0_-` (`resH`), then the left adjoint of the restriction
`resK : D^{I0}_{IW_-} → D_{I0∩I0_-}` (defined as `ψ_-` is trivial on `I0 ∩ I0_-`).
See more: bezrukavnikov-two-realizations-affine-hecke, §2.1, unnumbered (p. 8).
Catalogue: rt-con-whittaker-averaging-functor. -/
def whittakerAveraging (resH : DH ⥤ DL) (resK : DK ⥤ DL) [resK.IsRightAdjoint] : DH ⥤ DK :=
  resH ⋙ resK.leftAdjoint

/-- The averaging functor `Av^{I0}_IW = Av^{I0}_{I0∩I0_-} ∘ Res : D^{I0}_{IW_-} → D_{I0I0}`:
restrict `(I0_-, ψ_-)`-equivariance to `I0 ∩ I0_-` (`resK`), then the left adjoint of `resH`.
See more: bezrukavnikov-two-realizations-affine-hecke, §2.1, unnumbered (p. 8).
Catalogue: rt-con-whittaker-averaging-functor. -/
def averagingOfWhittaker (resH : DH ⥤ DL) (resK : DK ⥤ DL) [resH.IsRightAdjoint] : DK ⥤ DH :=
  resK ⋙ resH.leftAdjoint

end CategoryTheory
