/-
The classes of gluings and disjoint unions between any models.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Union
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Union.Cob

/-!
# Gluings in a disjoint union

Between any models the class of a gluing of two circles of one part of a disjoint union is the
class of the gluing of that part beside the identity of the other part.

## Main results

* `BordismPresentation.ModularFunctor.glueClass_change`.
* `BordismPresentation.ModularFunctor.glueClass_unionCob`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {V V' : C}
  {E : RibbonDiagramB C (.of (V, true)) (.of (V', false))} {X : SmoothModel S}
  {Y : SmoothModel T} {lS : S.index → C} {l : T.index → C}
  {W : DecoratedCobordism (X.decorate lS) (Y.decorate l)}

/-- The class of a gluing absorbs changes of model. -/
theorem glueClass_change (hW : IsHandle G X Y E W) (X₀ X₁ : SmoothModel S)
    (Y₀ Y₁ : SmoothModel T) :
    glueClass X₀ Y₀ hW ≫ cylinderMor Y₀ Y₁ (Morphism.id T) l =
      cylinderMor X₀ X₁ (Morphism.id S) lS ≫ glueClass X₁ Y₁ hW := by
  have e : ∀ {D : Type _} [Category D] {A B B' E' F F' : D} {p : A ⟶ B} {w : B ⟶ B'}
      {r : B' ⟶ E'} {r' : E' ⟶ F'} {k : B' ⟶ F'} {i : A ⟶ F} {p' : F ⟶ B},
      r ≫ r' = k → i ≫ p' = p → (p ≫ w ≫ r) ≫ r' = i ≫ p' ≫ w ≫ k := by
    intro D _ A B B' E' F F' p w r r' k i p' h₁ h₂
    rw [← h₁, ← h₂]
    simp only [Category.assoc]
  exact e (cylinderMor_comp_id Y Y₀ Y₁ (Morphism.id T) l)
    (cylinderMor_id_comp X₀ X₁ X (Morphism.id S) lS)

variable {U U' R : ParametrizedSurface} {P : Union S R U} {P' : Union T R U'}
  {G' : Gluing U (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inl b)) U'}
  (hfun : ∀ x ∈ U.body, P'.homeo (G'.toFun x) = Sum.map G.toFun id (P.homeo x))
  (hkeep : ∀ k, P.indexEquiv (G'.keep k) = Sum.map G.keep id (P'.indexEquiv k))

include hfun hkeep in
/-- **The classes of gluings commute with the cobordisms of disjoint unions.** -/
theorem glueClass_unionCob {n : U.index → C} {n' : U'.index → C} (m : R.index → C)
    (hn : n = unionLab P lS m) (hn' : n' = unionLab P' l m) (hW : IsHandle G X Y E W)
    {X' : SmoothModel U} {Y' : SmoothModel U'}
    {W' : DecoratedCobordism (X'.decorate n) (Y'.decorate n')} (hW' : IsHandle G' X' Y' E W')
    (X₀ : SmoothModel S) (Y₀ : SmoothModel T) (Z : SmoothModel R) (X₁ : SmoothModel U)
    (Y₁ : SmoothModel U') :
    glueClass X₁ Y₁ hW' ≫ (unionCob P' Y₀ Z Y₁ hn').hom =
      (unionCob P X₀ Z X₁ hn).hom ≫
        (glueClass X₀ Y₀ hW ⊗ₘ 𝟙 (⟨Z.decorate m⟩ : Cob (cobordismLaws C))) := by
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker
    (glueClass_change hW' X₁ (unionModel P X₀ Z) Y₁ (unionModel P' Y₀ Z)) _).trans
    ((Category.assoc _ _ _).trans ((whisker_eq _ ?_).trans (Category.assoc _ _ _).symm)))
  exact glueClass_union hfun hkeep m hn hn' hW hW' X₀ Y₀ Z

end BordismPresentation.ModularFunctor

end
