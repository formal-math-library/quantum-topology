import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.LaxUnital
import Canon.RepresentationTheory.GeometricLanglands.Satake.Spherical
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

universe w v₁ u₁ u

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C) {R M N S Z W : C} {f : R ⟶ M} {g : N ⟶ M}
  {s₁ s₂ : S ⟶ R} {z₁ : Z ⟶ R} {z₂ : Z ⟶ N} {w₁ : W ⟶ S} {w₂ : W ⟶ Z}

/-- The *spectral spherical Hecke category* `Sph^spec = IndCoh(R ×_M R)`, for a pullback square
`S = R ×_M R`; in the source `R = LS^reg_{Ǧ,x}` and `M = LS^mer_{Ǧ,x}`. It carries only the category
structure of `IndCoh(R ×_M R)`, not the pointwise `⊗^!` (unit `ω_{R ×_M R}`): its monoidal structure
is the convolution `sphericalSpecConv`, with unit `sphericalSpecUnit`.
See more: glc-ii-kac-moody-fle, §3.6.1.
Catalogue: rt-def-spherical-hecke-category-4. -/
def SphericalSpec (_ : IsPullback s₁ s₂ f f) : Type w := F.D S

/-- The category structure of `Sph^spec`, that of `IndCoh(R ×_M R)`.
See more: glc-ii-kac-moody-fle, §3.6.1.
Catalogue: rt-def-spherical-hecke-category-4. -/
instance sphericalSpecCategory (hS : IsPullback s₁ s₂ f f) : Category (F.SphericalSpec hS) :=
  inferInstanceAs (Category (F.D S))

/-- The convolution action of `Sph^spec = IndCoh(R ×_M R)` on `IndCoh(R ×_M N)`:
`A ⋆ B = (m₁₃)_*(m₁₂^! A ⊗^! m₂₃^! B)` on `W = (R ×_M R) ×_R (R ×_M N)`, glued along the second
`R` of `S` and the `R` of `Z`, with `m₁₂ = w₁`, `m₂₃ = w₂`, `m₁₃ = (w₁ ≫ s₁, w₂ ≫ z₂)`.
See more: glc-ii-kac-moody-fle, §3.6.1.
See more: glc-iii-parabolic-induction, §2.1.9, eq. (2.6).
Catalogue: rt-def-spherical-hecke-category-4, rt-con-sph-spec-action-functor-spec-∞-2. -/
def sphericalSpecAction (hS : IsPullback s₁ s₂ f f) (hZ : IsPullback z₁ z₂ f g)
    (hW : IsPullback w₁ w₂ s₂ z₁) : F.D S × F.D Z ⥤ F.D Z :=
  (F.pull w₁).prod (F.pull w₂) ⋙ tensor (F.D W) ⋙
    F.pushShriek (hZ.lift (w₁ ≫ s₁) (w₂ ≫ z₂)
      (by rw [Category.assoc, hS.w, reassoc_of% hW.w, hZ.w, Category.assoc]))

/-- The monoidal product of `Sph^spec`: convolution `(m₁₃)_*(m₁₂^! A ⊗^! m₂₃^! B)` on the triple
fibre product `W = R ×_M R ×_M R`, glued along `s₂ = s₁`.
See more: glc-ii-kac-moody-fle, §3.6.1.
Catalogue: rt-def-spherical-hecke-category-4. -/
abbrev sphericalSpecConv {t₁ t₂ : W ⟶ S} (hS : IsPullback s₁ s₂ f f)
    (hW : IsPullback t₁ t₂ s₂ s₁) : F.SphericalSpec hS × F.SphericalSpec hS ⥤ F.SphericalSpec hS :=
  F.sphericalSpecAction hS hS hW

/-- The unit `Δ_*ω_R` of `Sph^spec`, for the diagonal `Δ : R → R ×_M R`.
See more: glc-ii-kac-moody-fle, §3.6.1.
Catalogue: rt-def-spherical-hecke-category-4. -/
def sphericalSpecUnit (hS : IsPullback s₁ s₂ f f) : F.SphericalSpec hS :=
  (F.pushShriek (hS.lift (𝟙 R) (𝟙 R) rfl)).obj (𝟙_ (F.D R))

/-- The functor (2.6) `Sph^spec → I(Ǧ, P̌^-)^{spec,loc} = IndCoh(R ×_M N)`, `A ↦ A ⋆ Δ`, the
`Sph^spec`-action on the object `Δ = Δ^{-,spec,∞/2}`.
See more: glc-iii-parabolic-induction, §2.1.9, eq. (2.6).
Catalogue: rt-con-sph-spec-action-functor-spec-∞-2. -/
def sphericalSpecActionOn (hS : IsPullback s₁ s₂ f f) (hZ : IsPullback z₁ z₂ f g)
    (hW : IsPullback w₁ w₂ s₂ z₁) (Δ : F.D Z) : F.SphericalSpec hS ⥤ F.D Z :=
  (𝟭 _).prod' ((Functor.const _).obj Δ) ⋙ F.sphericalSpecAction hS hZ hW

end CategoryTheory.ShriekSheafFormalism

namespace CategoryTheory.Equivalence

attribute [local instance] endofunctorMonoidalCategory

variable {D D' : Type*} [Category D] [Category D'] (e : D ≌ D')

/-- Conjugation `Φ ↦ e⁻¹ ∘ Φ ∘ e` of endofunctors along an equivalence `e : D ≌ D'`.
See more: beilinson-drinfeld-hitchin, §7.7.4.
Catalogue: rt-con-canonical-hecke-action-derived-category-d-modules. -/
@[simps]
def conjEnd : (D' ⥤ D') ⥤ (D ⥤ D) where
  obj Φ := e.functor ⋙ Φ ⋙ e.inverse
  map α := Functor.whiskerLeft e.functor (Functor.whiskerRight α e.inverse)

/-- Conjugation is monoidal for composition, through the counit
`e⁻¹Φe ∘ e⁻¹Ψe ≅ e⁻¹ΨΦe` and the unit `𝟭 ≅ e⁻¹e` of `e`.
See more: beilinson-drinfeld-hitchin, §7.7.4.
Catalogue: rt-con-canonical-hecke-action-derived-category-d-modules. -/
def conjEndCoreMonoidal : e.conjEnd.CoreMonoidal where
  εIso := e.unitIso
  μIso Φ Ψ :=
    Functor.isoWhiskerLeft (e.functor ⋙ Φ) (Functor.isoWhiskerRight e.counitIso (Ψ ⋙ e.inverse))
  μIso_hom_natural_left {Φ Φ'} α Ψ := by
    ext d
    change e.inverse.map (Ψ.map (e.functor.map (e.inverse.map (α.app (e.functor.obj d))))) ≫
        e.inverse.map (Ψ.map (e.counit.app (Φ'.obj (e.functor.obj d)))) =
      e.inverse.map (Ψ.map (e.counit.app (Φ.obj (e.functor.obj d)))) ≫
        e.inverse.map (Ψ.map (α.app (e.functor.obj d)))
    simp only [← Functor.map_comp]
    exact congrArg (fun x => e.inverse.map (Ψ.map x)) (e.counit.naturality _)
  μIso_hom_natural_right {Ψ Ψ'} Φ β := by
    ext d
    change e.inverse.map (β.app (e.functor.obj (e.inverse.obj (Φ.obj (e.functor.obj d))))) ≫
        e.inverse.map (Ψ'.map (e.counit.app (Φ.obj (e.functor.obj d)))) =
      e.inverse.map (Ψ.map (e.counit.app (Φ.obj (e.functor.obj d)))) ≫
        e.inverse.map (β.app (Φ.obj (e.functor.obj d)))
    simp only [← Functor.map_comp]
    exact congrArg e.inverse.map (β.naturality _).symm
  associativity Φ Ψ Χ := by
    ext d
    change e.inverse.map (Χ.map (e.functor.map (e.inverse.map
          (Ψ.map (e.counit.app (Φ.obj (e.functor.obj d))))))) ≫
        e.inverse.map (Χ.map (e.counit.app (Ψ.obj (Φ.obj (e.functor.obj d))))) ≫
          e.inverse.map (𝟙 _) =
      𝟙 _ ≫ e.inverse.map (Χ.map (e.counit.app
          (Ψ.obj (e.functor.obj (e.inverse.obj (Φ.obj (e.functor.obj d))))))) ≫
        e.inverse.map (Χ.map (Ψ.map (e.counit.app (Φ.obj (e.functor.obj d)))))
    simp only [Functor.map_id, Category.comp_id, Category.id_comp, ← Functor.map_comp]
    exact congrArg (fun x => e.inverse.map (Χ.map x)) (e.counit.naturality _)
  left_unitality Φ := by
    ext d
    change 𝟙 _ = e.inverse.map (Φ.map (e.functor.map (e.unit.app d))) ≫
      e.inverse.map (Φ.map (e.counit.app (e.functor.obj d))) ≫ e.inverse.map (𝟙 _)
    simp only [Functor.map_id, Category.comp_id, ← Functor.map_comp]
    rw [show e.functor.map (e.unit.app d) ≫ e.counit.app (e.functor.obj d) = 𝟙 _ from
      e.functor_unit_comp d, Functor.map_id, Functor.map_id]
  right_unitality Φ := by
    ext d
    change 𝟙 _ = e.unit.app (e.inverse.obj (Φ.obj (e.functor.obj d))) ≫
      e.inverse.map (e.counit.app (Φ.obj (e.functor.obj d))) ≫ e.inverse.map (𝟙 _)
    simp only [Functor.map_id, Category.comp_id]
    exact (e.unit_inverse_comp _).symm

/-- Conjugation `Φ ↦ e⁻¹ ∘ Φ ∘ e` is a monoidal functor `End(D') ⥤ End(D)`, through
`conjEndCoreMonoidal`.
See more: beilinson-drinfeld-hitchin, §7.7.4.
Catalogue: rt-con-canonical-hecke-action-derived-category-d-modules. -/
instance conjEndMonoidal : e.conjEnd.Monoidal := e.conjEndCoreMonoidal.toMonoidal

end CategoryTheory.Equivalence

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

attribute [local instance] endofunctorMonoidalCategory

variable {H : Type*} [Category H] [MonoidalCategory H] {D D' : Type*} [Category D]
  [Category D'] [MonoidalLeftAction H D']

/-- The canonical `H`-action on `D(g, K)`: an `H`-module structure on `D' = D((K\G)/G)` (BD Remark
7.6.8(v)) transported along `e : D(g, K) ≌ D'` (BD 7.7.2), `h · M = e⁻¹(h · e(M))`, through the
monoidal functor `H ⥤ End(D')ᴹᵒᵖ ⥤ End(D)ᴹᵒᵖ` (conjugation by `e`).
See more: beilinson-drinfeld-hitchin, §7.7.4.
Catalogue: rt-con-canonical-hecke-action-derived-category-d-modules. -/
@[instance_reducible]
def ofEquivalence (e : D ≌ D') : MonoidalLeftAction H D :=
  letI := MonoidalRightAction.monoidalOppositeRightAction (C := H) (D := D')
  letI := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (MonoidalRightAction.curriedAction Hᴹᵒᵖ D' ⋙ e.conjEnd)
  leftActionOfMonoidalOppositeRightAction (C := H) (D := D)

end CategoryTheory.MonoidalCategory.MonoidalLeftAction

namespace SSet

variable {P : Type u} [DecidableEq P] {V : ComplementaryLemmas.PresentableBase.{w, u}}

/-- A factorization-category action of `A` (monoidal structures `μ_S` on the `A_S`) on `C`, to
first order: left actions `A_S × C_S → C_S` with invertible `(a ⊠ a') · (c ⊠ c') ≃ (a · c) ⊠
(a' · c')` for disjoint `S`, `T`, and `ins(a) · ins(c) ≃ ins(a · c)` for `S ⊆ T` (unital); the
interchange `(a, c, a', c') ↦ ((a, a'), (c, c'))` is Mathlib's `tensorμ`.
See more: glc-ii-kac-moody-fle, Remark 17.5.6.
Catalogue: rt-con-factorization-category-action-spectral-hecke-category-indcoh. -/
structure FactorizationAction (A C : ComplementaryLemmas.LaxFactorizationCategory P V)
    (μ : ∀ S : Finset P, MonoidalData (A.obj S).obj) where
  /-- The pointwise action `A_S × C_S → C_S`. -/
  action (S : Finset P) : (μ S).LeftAction (C.obj S).obj
  /-- `(a ⊠ a') · (c ⊠ c') → (a · c) ⊠ (a' · c')`. -/
  factor (S T : Finset P) (h : Disjoint S T) :
    Homotopy (tensorμ _ _ _ _ ≫ (A.ext S T h ⊗ₘ C.ext S T h) ≫ (action (S ∪ T)).act)
      (((action S).act ⊗ₘ (action T).act) ≫ C.ext S T h)
  factor_invertible (S T : Finset P) (h : Disjoint S T) : (factor S T h).ComponentwiseInvertible
  /-- `ins(a) · ins(c) → ins(a · c)`. -/
  unital {S T : Finset P} (h : S ⊆ T) :
    Homotopy (((A.ins h).hom ⊗ₘ (C.ins h).hom) ≫ (action T).act)
      ((action S).act ≫ (C.ins h).hom)
  unital_invertible {S T : Finset P} (h : S ⊆ T) : (unital h).ComponentwiseInvertible

end SSet
