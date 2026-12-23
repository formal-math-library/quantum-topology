import Canon.AlgebraicGeometry.Modules.SheafCategory
import Mathlib.CategoryTheory.Elements

universe w v u

open CategoryTheory Functor Simplicial

namespace RT.Witnesses.AlgebraicGeometry.Modules.SheafCategory

/-- Every arrow `φ` of the category of elements of `F : C ⥤ Type` is cocartesian over its
image `φ.1` for the projection. -/
theorem isCocartesian_π_map {C : Type u} [Category.{v} C] (F : C ⥤ Type w) {a b : F.Elements}
    (φ : a ⟶ b) : (CategoryOfElements.π F).IsCocartesian ((CategoryOfElements.π F).map φ) φ := by
  refine ⟨fun {b'} φ' _ ↦ ?_⟩
  have h := IsHomLift.codomain_eq (CategoryOfElements.π F) ((CategoryOfElements.π F).map φ) φ'
  have hφ' := IsHomLift.fac' (CategoryOfElements.π F) ((CategoryOfElements.π F).map φ) φ'
  have e : (CategoryOfElements.π F).map φ' =
      (CategoryOfElements.π F).map φ ≫ eqToHom h.symm := by
    simpa only [CategoryOfElements.π_map, eqToHom_refl, Category.id_comp] using hφ'
  let χ : b ⟶ b' := ⟨eqToHom h.symm,
    (congrArg (F.map (eqToHom h.symm)) φ.2).symm.trans
      ((Functor.map_comp_apply F φ.1 (eqToHom h.symm) a.2).symm.trans
        ((congrArg (fun g ↦ F.map g a.2) e.symm).trans φ'.2))⟩
  refine ⟨χ, ⟨IsHomLift.of_fac (CategoryOfElements.π F) _ _ rfl h (by
    change 𝟙 _ = eqToHom rfl ≫ (eqToHom h.symm : (CategoryOfElements.π F).obj b ⟶ _) ≫ eqToHom h
    simp only [eqToHom_refl, eqToHom_trans, Category.comp_id]), ?_⟩, ?_⟩
  · exact CategoryOfElements.ext F _ _ e.symm
  · rintro ψ ⟨hψ, -⟩
    have hψ' := IsHomLift.fac' (CategoryOfElements.π F) (𝟙 ((CategoryOfElements.π F).obj b)) ψ
    simp only [Category.id_comp, eqToHom_trans] at hψ'
    exact CategoryOfElements.ext F _ _ hψ'

/-- Every arrow of the category of elements lying over `f` is cocartesian over `f`. -/
theorem isCocartesian_π {C : Type u} [Category.{v} C] (F : C ⥤ Type w) {R S : C} (f : R ⟶ S)
    {a b : F.Elements} (φ : a ⟶ b) [(CategoryOfElements.π F).IsHomLift f φ] :
    (CategoryOfElements.π F).IsCocartesian f φ := by
  subst_hom_lift (CategoryOfElements.π F) f φ
  exact isCocartesian_π_map F φ

/-- The projection from the category of elements of `F : C ⥤ Type` is cofibred, with
cocartesian lifts `⟨f, rfl⟩`. -/
theorem isCofibered_π {C : Type u} [Category.{v} C] (F : C ⥤ Type w) :
    (CategoryOfElements.π F).IsCofibered where
  exists_isCocartesian' {a} _ f :=
    ⟨⟨_, F.map f a.2⟩, ⟨f, rfl⟩, isCocartesian_π_map F (⟨f, rfl⟩ : a ⟶ ⟨_, F.map f a.2⟩)⟩
  comp {_ _ _} f g {_ _ _} φ ψ _ _ := isCocartesian_π F (f ≫ g) (φ ≫ ψ)

/-- The tautological functor `(Δ) ⥤ Type`, `Δ_n ↦ [0, n] = Fin (n + 1)` and
`Δ_{-1} ↦ ∅`, sending an increasing injection to the underlying map. -/
def tautological : AugmentedSemiSimplexCategory ⥤ Type :=
  WithInitial.lift (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory)
    (fun _ ↦ TypeCat.ofHom (fun e : PEmpty ↦ e.elim)) (fun _ _ _ ↦ by ext e; exact e.elim)

/-- The category of pointed finite ordinals `(Δ_n, i ∈ [0, n])`, i.e. the category of elements of
`Δ_n ↦ [0, n]`, is cofibred over `(Δ)`: the cocartesian lift of `a : Δ_n ⟶ Δ_m` at `(Δ_n, i)` is
`a : (Δ_n, i) ⟶ (Δ_m, a i)`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.2.6 (SGA 1 VI.10).
Catalogue: rt-con-fibered-cofibered-category-adjoint-transition-functors. -/
theorem isCofibered_pointedOrdinals : (CategoryOfElements.π tautological).IsCofibered :=
  isCofibered_π tautological

/-- The category of pointed finite ordinals `(Δ_n, i ∈ [0, n])` is precofibred over `(Δ)`: every
`a : Δ_n ⟶ Δ_m` has at `(Δ_n, i)` the cocartesian lift `a : (Δ_n, i) ⟶ (Δ_m, a i)`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.2.6 (SGA 1 VI.10).
Catalogue: rt-con-fibered-cofibered-category-adjoint-transition-functors. -/
theorem isPreCofibered_pointedOrdinals : (CategoryOfElements.π tautological).IsPreCofibered where
  exists_isCocartesian' {a} _ f :=
    ⟨⟨_, tautological.map f a.2⟩, ⟨f, rfl⟩,
      isCocartesian_π_map tautological (⟨f, rfl⟩ : a ⟶ ⟨_, tautological.map f a.2⟩)⟩

end RT.Witnesses.AlgebraicGeometry.Modules.SheafCategory
