/-
Handle cobordisms of two disjoint pairs of circles commute.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.CompositeFigure
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueClass

/-!
# Two handles may be added in either order

For gluings at two disjoint pairs of circles made in either order the two composites of handle
cobordisms are one morphism of decorated cobordisms, up to the change of model at the outgoing
end: both are the cylinder over the model with two handles.  So the classes of the gluings
commute between any models.

## Main results

* `BordismPresentation.ModularFunctor.IsHandle.comm`.
* `BordismPresentation.ModularFunctor.glueClass_comm`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Set

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S₁ S₂ T : ParametrizedSurface} {a b c d : S.index} {c₁ d₁ : S₁.index} {a₂ b₂ : S₂.index}
  {G₁ : Gluing S a b S₁} {G₁₂ : Gluing S₁ c₁ d₁ T} {G₂ : Gluing S c d S₂}
  {G₂₁ : Gluing S₂ a₂ b₂ T} {X : SmoothModel S} {X₁ : SmoothModel S₁} {X₂ : SmoothModel S₂}
  {Y Y' : SmoothModel T}

/-- **Handle cobordisms of two disjoint pairs of circles commute.** -/
theorem IsHandle.comm (hc : G₁.keep c₁ = c) (hd : G₁.keep d₁ = d) (ha : G₂.keep a₂ = a)
    (hb : G₂.keep b₂ = b) (hkeep : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k))
    (hfun : ∀ x ∈ S.body, G₁₂.toFun (G₁.toFun x) = G₂₁.toFun (G₂.toFun x))
    {lS : S.index → C} {l₁ : S₁.index → C} {l₂ : S₂.index → C} {l : T.index → C} {V V' U U' : C}
    {E : RibbonDiagramB C (.of (V, true)) (.of (V', false))}
    {E' : RibbonDiagramB C (.of (U, true)) (.of (U', false))}
    {W₁ : DecoratedCobordism (X.decorate lS) (X₁.decorate l₁)}
    {W₁₂ : DecoratedCobordism (X₁.decorate l₁) (Y.decorate l)}
    {W₂ : DecoratedCobordism (X.decorate lS) (X₂.decorate l₂)}
    {W₂₁ : DecoratedCobordism (X₂.decorate l₂) (Y'.decorate l)}
    (hW₁ : IsHandle G₁ X X₁ E W₁) (hW₁₂ : IsHandle G₁₂ X₁ Y E' W₁₂)
    (hW₂ : IsHandle G₂ X X₂ E' W₂) (hW₂₁ : IsHandle G₂₁ X₂ Y' E W₂₁)
    (hL₁ : CarriesLagrangians W₁) (hL₂ : CarriesLagrangians W₂) :
    (Cob.homMk (S := (⟨X.decorate lS⟩ : Cob (cobordismLaws C))) (T := ⟨X₁.decorate l₁⟩) W₁
          hW₁.isAdmissible ≫
        Cob.homMk (T := ⟨Y.decorate l⟩) W₁₂ hW₁₂.isAdmissible) ≫
        cylinderMor Y Y' (Morphism.id T) l =
      Cob.homMk (S := (⟨X.decorate lS⟩ : Cob (cobordismLaws C))) (T := ⟨X₂.decorate l₂⟩) W₂
          hW₂.isAdmissible ≫
        Cob.homMk (T := ⟨Y'.decorate l⟩) W₂₁ hW₂₁.isAdmissible := by
  obtain ⟨Z, hZ⟩ := DecoratedCobordism.exists_isGluing W₁ W₁₂
  obtain ⟨Z', hZ'⟩ := DecoratedCobordism.exists_isGluing W₂ W₂₁
  refine (congrArg (fun φ : (⟨X.decorate lS⟩ : Cob (cobordismLaws C)) ⟶ ⟨Y.decorate l⟩ =>
      φ ≫ cylinderMor Y Y' (Morphism.id T) l) (Cob.homMk_comp hW₁.isAdmissible hW₁₂.isAdmissible
        (hZ.isAdmissible hW₁.isAdmissible hW₁₂.isAdmissible) hZ)).trans
    (Eq.trans ?_ (Cob.homMk_comp hW₂.isAdmissible hW₂₁.isAdmissible
      (hZ'.isAdmissible hW₂.isAdmissible hW₂₁.isAdmissible) hZ').symm)
  obtain ⟨Q, hQ, hfig⟩ := hW₁.exists_isDoubleHandleMap hW₁₂ hZ hc hd
  obtain ⟨Q', hQ', hfig'⟩ := hW₂.exists_isDoubleHandleMap hW₂₁ hZ' ha hb
  have hk : G₂.keep ∘ G₂₁.keep = G₁.keep ∘ G₁₂.keep := funext fun k => (hkeep k).symm
  rw [hk] at hQ' hfig'
  rw [doubleFigure_comm] at hfig'
  have hQ'' : IsDoubleHandleMap X Y' (G₁.keep ∘ G₁₂.keep) (G₁₂.toFun ∘ G₁.toFun) a b c d
      Z'.toBordismB Q' :=
    { hQ'.symm with
      image_body := by rw [image_comp, G₁.image_body, G₁₂.image_body]
      top_body := fun x hx => by
        rw [Function.comp_apply, hfun x hx]
        exact hQ'.top_body x hx }
  refine hQ.comp_cylinderMor_eq hQ'' hfig hfig' ?_ _ _
  obtain ⟨-, -, -, h₁, -⟩ := hW₁
  obtain ⟨-, -, -, h₁₂, -⟩ := hW₁₂
  obtain ⟨-, -, -, h₂, -⟩ := hW₂
  obtain ⟨-, -, -, h₂₁, -⟩ := hW₂₁
  rw [hL₁.weight_isGluing_left hZ, hL₂.weight_isGluing_left hZ', h₁, h₁₂, h₂, h₂₁]

/-- **The classes of two gluings at disjoint pairs of circles commute.** -/
theorem glueClass_comm (hc : G₁.keep c₁ = c) (hd : G₁.keep d₁ = d) (ha : G₂.keep a₂ = a)
    (hb : G₂.keep b₂ = b) (hkeep : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k))
    (hfun : ∀ x ∈ S.body, G₁₂.toFun (G₁.toFun x) = G₂₁.toFun (G₂.toFun x))
    {X' : SmoothModel S} {X₁' : SmoothModel S₁} {X₂' : SmoothModel S₂}
    {lS : S.index → C} {l₁ : S₁.index → C} {l₂ : S₂.index → C} {l : T.index → C} {V V' U U' : C}
    {E : RibbonDiagramB C (.of (V, true)) (.of (V', false))}
    {E' : RibbonDiagramB C (.of (U, true)) (.of (U', false))}
    {W₁ : DecoratedCobordism (X.decorate lS) (X₁.decorate l₁)}
    {W₁₂ : DecoratedCobordism (X₁.decorate l₁) (Y.decorate l)}
    {W₂ : DecoratedCobordism (X.decorate lS) (X₂.decorate l₂)}
    {W₂₁ : DecoratedCobordism (X₂.decorate l₂) (Y'.decorate l)}
    (hW₁ : IsHandle G₁ X X₁ E W₁) (hW₁₂ : IsHandle G₁₂ X₁ Y E' W₁₂)
    (hW₂ : IsHandle G₂ X X₂ E' W₂) (hW₂₁ : IsHandle G₂₁ X₂ Y' E W₂₁)
    (hL₁ : CarriesLagrangians W₁) (hL₂ : CarriesLagrangians W₂) (D : SmoothModel T) :
    glueClass X' X₁' hW₁ ≫ glueClass X₁' D hW₁₂ =
      glueClass X' X₂' hW₂ ≫ glueClass X₂' D hW₂₁ := by
  have h := hW₁.comm hc hd ha hb hkeep hfun hW₁₂ hW₂ hW₂₁ hL₁ hL₂
  have key : ∀ {A P P' Q R R' Q' R'' : Cob (cobordismLaws C)} {u : A ⟶ P} {w₁ : P ⟶ P'}
      {i : P' ⟶ Q} {i' : Q ⟶ P'} {w₁₂ : P' ⟶ R} {m : R ⟶ R''} {w₂ : P ⟶ R'}
      {j : R' ⟶ Q'} {j' : Q' ⟶ R'} {w₂₁ : R' ⟶ R''} {X : Cob (cobordismLaws C)}
      {v : R ⟶ X} {v' : R'' ⟶ X}, (w₁ ≫ w₁₂) ≫ m = w₂ ≫ w₂₁ → i ≫ i' = 𝟙 P' →
      j ≫ j' = 𝟙 R' → m ≫ v' = v →
      (u ≫ w₁ ≫ i) ≫ i' ≫ w₁₂ ≫ v = (u ≫ w₂ ≫ j) ≫ j' ≫ w₂₁ ≫ v' := by
    intro A P P' Q R R' Q' R'' u w₁ i i' w₁₂ m w₂ j j' w₂₁ X v v' h hi hj hm
    rw [Category.assoc, Category.assoc, reassoc_of% hi, Category.assoc, Category.assoc,
      reassoc_of% hj, ← hm, ← reassoc_of% h]
  exact key h (cylinderMor_id_comp_id X₁ X₁' l₁) (cylinderMor_id_comp_id X₂ X₂' l₂)
    (cylinderMor_comp_id Y Y' D (Morphism.id T) l)

end BordismPresentation.ModularFunctor

end
