import Canon.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.Perverse
import Canon.AlgebraicGeometry.Perfectoid.Diamond.SolidKernel
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart

universe w u v u₂ v₂

open CategoryTheory Limits Triangulated MonoidalCategory Opposite

noncomputable section

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C]

section FiberProduct

open Functor

variable {W X Y S S' : Cᵒᵖ ⥤ Cat.{v, v}}

theorem isosCatTrans_source (c₁ c₂ : W ⟶ S.isosCat)
    (h : c₁ ≫ S.isosCatEnds ≫ prod.snd = c₂ ≫ S.isosCatEnds ≫ prod.fst) :
    isosCatTrans c₁ c₂ h ≫ S.isosCatEnds ≫ prod.fst = c₁ ≫ S.isosCatEnds ≫ prod.fst := by
  simp only [isosCatEnds, prod.lift_fst]
  rfl

theorem isosCatTrans_target (c₁ c₂ : W ⟶ S.isosCat)
    (h : c₁ ≫ S.isosCatEnds ≫ prod.snd = c₂ ≫ S.isosCatEnds ≫ prod.fst) :
    isosCatTrans c₁ c₂ h ≫ S.isosCatEnds ≫ prod.snd = c₂ ≫ S.isosCatEnds ≫ prod.snd := by
  simp only [isosCatEnds, prod.lift_snd]
  rfl

theorem isosCatMap_source (g : S ⟶ S') :
    isosCatMap g ≫ S'.isosCatEnds ≫ prod.fst = S.isosCatEnds ≫ prod.fst ≫ g := by
  simp only [isosCatEnds, prod.lift_fst, prod.lift_fst_assoc]
  rfl

theorem isosCatMap_target (g : S ⟶ S') :
    isosCatMap g ≫ S'.isosCatEnds ≫ prod.snd = S.isosCatEnds ≫ prod.snd ≫ g := by
  simp only [isosCatEnds, prod.lift_snd, prod.lift_snd_assoc]
  rfl

/-- The isomorphism `f x ≅ g y` of a point `(x, y, f x ≅ g y)` of the 2-fibre product. -/
abbrev fiberProductIso (f : X ⟶ S) (g : Y ⟶ S) : fiberProduct f g ⟶ S.isosCat :=
  pullback.fst _ _

@[reassoc]
theorem fiberProductIso_source (f : X ⟶ S) (g : Y ⟶ S) :
    fiberProductIso f g ≫ S.isosCatEnds ≫ prod.fst = fiberProductFst f g ≫ f := by
  rw [pullback.condition_assoc, prod.map_fst, fiberProductFst, Category.assoc]

@[reassoc]
theorem fiberProductIso_target (f : X ⟶ S) (g : Y ⟶ S) :
    fiberProductIso f g ≫ S.isosCatEnds ≫ prod.snd = fiberProductSnd f g ≫ g := by
  rw [pullback.condition_assoc, prod.map_snd, fiberProductSnd, Category.assoc]

@[reassoc]
theorem fiberProductLiftOfIso_source (f : X ⟶ S) (g : Y ⟶ S) (a : W ⟶ X) (b : W ⟶ Y)
    (c : W ⟶ S.isosCat) (hc : c ≫ S.isosCatEnds = prod.lift (a ≫ f) (b ≫ g)) :
    fiberProductLiftOfIso f g a b c hc ≫ fiberProductFst f g = a := by
  rw [fiberProductLiftOfIso, fiberProductFst, pullback.lift_snd_assoc, prod.lift_fst]

end FiberProduct

section FullSubprestack

/-- Functors into a full subcategory are equal if they are so after the inclusion. -/
theorem functor_ext_of_comp_ι {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] {P : ObjectProperty 𝒟}
    {F G : 𝒞 ⥤ P.FullSubcategory} (h : F ⋙ P.ι = G ⋙ P.ι) : F = G :=
  CategoryTheory.Functor.ext
    (fun X => ObjectProperty.FullSubcategory.ext (Functor.congr_obj h X)) fun X Y f =>
      P.ι.map_injective (by simpa [eqToHom_map] using Functor.congr_hom h f)

variable (X : Cᵒᵖ ⥤ Cat.{v, v}) (P : ∀ T, ObjectProperty (X.obj T))
  (hP : ∀ ⦃T T' : Cᵒᵖ⦄ (h : T ⟶ T') (x : X.obj T), P T x → P T' ((X.map h).toFunctor.obj x))

/-- The full sub-prestack of `X` on the points with a property stable under restriction. -/
def fullSubprestack : Cᵒᵖ ⥤ Cat.{v, v} where
  obj T := Cat.of (P T).FullSubcategory
  map h := ((P _).lift ((P _).ι ⋙ (X.map h).toFunctor) fun x => hP h x.obj x.property).toCatHom
  map_id T := Cat.Hom.ext (functor_ext_of_comp_ι (by
    change (P T).ι ⋙ (X.map (𝟙 T)).toFunctor = (P T).ι
    rw [X.map_id]
    rfl))
  map_comp f g := Cat.Hom.ext (functor_ext_of_comp_ι (by
    change (P _).ι ⋙ (X.map (f ≫ g)).toFunctor =
      (P _).ι ⋙ (X.map f).toFunctor ⋙ (X.map g).toFunctor
    rw [X.map_comp]
    rfl))

/-- The inclusion of a full sub-prestack. -/
def fullSubprestackι : fullSubprestack X P hP ⟶ X where
  app T := (P T).ι.toCatHom

instance : Mono (fullSubprestackι X P hP) :=
  ⟨fun _ _ e => NatTrans.ext (funext fun T => Cat.Hom.ext (functor_ext_of_comp_ι
    (congrArg (fun α : _ ⟶ X => (α.app T).toFunctor) e)))⟩

end FullSubprestack

section OffDiagonal

variable {B X : Cᵒᵖ ⥤ Cat.{v, v}} {I κ : Type*} (x : I → (B ⟶ X)) (c : I → κ)

/-- The points of `B` over `T` at which the points `xᵢ` of `X` are disjoint for `i` in different
blocks of `c : I → κ`: if `xᵢ ≅ xⱼ` over some `T' → T`, then `T'` is empty (initial). For a sheaf of
sets `X`, `xᵢ ≅ xⱼ` says `xᵢ = xⱼ`. -/
def offDiagonalPoints (T : Cᵒᵖ) : ObjectProperty (B.obj T) := fun b =>
  ∀ i j, c i ≠ c j → ∀ ⦃T' : Cᵒᵖ⦄ (g : T ⟶ T'),
    Nonempty (((x i).app T').toFunctor.obj ((B.map g).toFunctor.obj b) ≅
      ((x j).app T').toFunctor.obj ((B.map g).toFunctor.obj b)) → Nonempty (IsInitial T'.unop)

theorem offDiagonalPoints_map ⦃T T' : Cᵒᵖ⦄ (h : T ⟶ T') (b : B.obj T)
    (hb : offDiagonalPoints x c T b) :
    offDiagonalPoints x c T' ((B.map h).toFunctor.obj b) := fun i j hij T'' g e =>
  hb i j hij (h ≫ g) (by rwa [B.map_comp])

end OffDiagonal

end ComplementaryLemmas

namespace AlgebraicGroup

attribute [local instance] heckeAction

variable {O : Type u} [CommRing O] (G : CommAlgCat.{u} O ⥤ GrpCat.{u}) {A : Type u} [CommRing A]
  [Algebra O A] (ξ : A)

/-- The swap involution `sw` of `Hck_{G,Div^d}` at `S`, reversing the roles of the two torsors:
`g ↦ g⁻¹` on `LG(S)` and `(h₁, h₂) ↦ (h₂, h₁)` on `L⁺G(S)²`, as `(h₁ g h₂⁻¹)⁻¹ = h₂ g⁻¹ h₁⁻¹`.
At `ξ = ∏ ξᵢ` it is `sw` on `Hck^I_G` (`LocalHeckeStackFin`).
See more: fargues-scholze-geometrization, §VI (chapter introduction), unnumbered.
Catalogue: nt-con-swap-involution-sw-on-hck-i-g-and-its-effect-on-sat-i-g. -/
def heckeSwap : LocalHeckeStackDiv G ξ ⥤ LocalHeckeStackDiv G ξ where
  obj x := ActionCategory.objEquiv _ _ x.back⁻¹
  map {x y} m := ⟨(m.1.2, m.1.1), by
    have hm : (G.map _).hom m.1.1 * x.back * ((G.map _).hom m.1.2)⁻¹ = y.back := m.2
    change (G.map _).hom m.1.2 * x.back⁻¹ * ((G.map _).hom m.1.1)⁻¹ = y.back⁻¹
    rw [← hm]
    simp only [mul_inv_rev, inv_inv, mul_assoc]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end AlgebraicGroup
