/-
The class of a handle cobordism between arbitrary models.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Square
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.Change

/-!
# The class of a gluing

A handle cobordism between some models, changed to two given models, gives a morphism between
them.  All handle cobordisms of one gluing, labels and expression give the same one, and these
morphisms are natural in the morphisms of extended surfaces.

## Main definitions

* `BordismPresentation.ModularFunctor.glueClass X₀ Y₀ W`.

## Main results

* `BordismPresentation.ModularFunctor.glueClass_natural`.
* `BordismPresentation.ModularFunctor.glueClass_eq`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- A square with maps absorbed on its four corners. -/
theorem compose_square {D : Type*} [Category D] {A B A' B' P P' Q Q' : D} {c₁ : A ⟶ B}
    {c₂ : B ⟶ P'} {e : A ⟶ P'} {d₁ : A ⟶ P} {e' : P ⟶ P'} {w : P ⟶ Q} {w' : P' ⟶ Q'}
    {e'' : Q ⟶ Q'} {c₃ : Q' ⟶ B'} {k : Q ⟶ B'} {d₂ : Q ⟶ A'} {d₃ : A' ⟶ B'}
    (h₁ : c₁ ≫ c₂ = e) (h₂ : d₁ ≫ e' = e) (h₃ : e' ≫ w' = w ≫ e'') (h₄ : e'' ≫ c₃ = k)
    (h₅ : d₂ ≫ d₃ = k) : c₁ ≫ c₂ ≫ w' ≫ c₃ = (d₁ ≫ w ≫ d₂) ≫ d₃ := by
  rw [← Category.assoc c₁, h₁, ← h₂, Category.assoc, ← Category.assoc e', h₃, Category.assoc, h₄,
    Category.assoc, Category.assoc, h₅]

variable {S S' T T' : ParametrizedSurface} {a b : S.index} {a' b' : S'.index}
  {G : Gluing S a b T} {G' : Gluing S' a' b' T'} {X : SmoothModel S} {Y : SmoothModel T}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V V' : C} {E : RibbonDiagramB C (.of (V, true)) (.of (V', false))}

variable {lS : S.index → C} {l : T.index → C}
  {W : DecoratedCobordism (X.decorate lS) (Y.decorate l)}

/-- The class of a handle cobordism between two other models. -/
def glueClass (X₀ : SmoothModel S) (Y₀ : SmoothModel T) (hW : IsHandle G X Y E W) :
    (⟨X₀.decorate lS⟩ : Cob (cobordismLaws C)) ⟶ ⟨Y₀.decorate l⟩ :=
  cylinderMor X₀ X (Morphism.id S) lS ≫
    Cob.homMk (S := (⟨X.decorate lS⟩ : Cob (cobordismLaws C))) (T := ⟨Y.decorate l⟩) W
      hW.isAdmissible ≫ cylinderMor Y Y₀ (Morphism.id T) l

variable {X' : SmoothModel S'} {Y' : SmoothModel T'}

omit lS l W in
/-- **Naturality.**  The classes commute with compatible morphisms of one weight. -/
theorem glueClass_natural {f : Morphism S S'} {g : Morphism T T'}
    {hf : S.surface.carrier ≃ₜ S'.surface.carrier} {hg : T.surface.carrier ≃ₜ T'.surface.carrier}
    (hfr : f.IsRepresentedBy hf) (hgr : g.IsRepresentedBy hg)
    (hbody : ∀ x ∈ S.body, hg (G.toFun x) = G'.toFun (hf x)) (ha : f.perm a = a')
    (hb : f.perm b = b') (hkeep : ∀ j, f.perm (G.keep j) = G'.keep (g.perm j))
    (hweight : g.weight = f.weight) {lS' : S'.index → C} {l' : T'.index → C}
    {W : DecoratedCobordism (X.decorate fun i => lS' (f.perm i))
      (Y.decorate fun j => l' (g.perm j))}
    {W' : DecoratedCobordism (X'.decorate lS') (Y'.decorate l')} (hW : IsHandle G X Y E W)
    (hW' : IsHandle G' X' Y' E W') (hL : CarriesLagrangians W) (hL' : CarriesLagrangians W')
    (X₀ : SmoothModel S) (Y₀ : SmoothModel T) (X₀' : SmoothModel S') (Y₀' : SmoothModel T') :
    cylinderMor X₀ X₀' f lS' ≫ glueClass X₀' Y₀' hW' =
      glueClass X₀ Y₀ hW ≫ cylinderMor Y₀ Y₀' g l' := by
  exact compose_square (cylinderMor_comp_id X₀ X₀' X' f lS')
    (cylinderMor_id_comp X₀ X X' f lS')
    (hW.cylinderMor_square hfr hgr hbody ha hb hkeep hweight hW' hL hL')
    (cylinderMor_comp_id Y Y' Y₀' g l') (cylinderMor_id_comp Y Y₀ Y₀' g l')

/-- **Independence.**  All handle cobordisms of one gluing give one class. -/
theorem glueClass_eq {X' : SmoothModel S} {Y' : SmoothModel T}
    {W' : DecoratedCobordism (X'.decorate lS) (Y'.decorate l)} (hW : IsHandle G X Y E W)
    (hW' : IsHandle G X' Y' E W') (hL : CarriesLagrangians W) (hL' : CarriesLagrangians W')
    (X₀ : SmoothModel S) (Y₀ : SmoothModel T) :
    glueClass X₀ Y₀ hW' = glueClass X₀ Y₀ hW := by
  have h := glueClass_natural (f := Morphism.id S) (g := Morphism.id T) (G' := G)
    (hf := Homeomorph.refl _) (hg := Homeomorph.refl _) ⟨isDiscHomeo_refl, rfl⟩
    ⟨isDiscHomeo_refl, rfl⟩ (fun _ _ => rfl) rfl rfl (fun _ => rfl) rfl
    (lS' := lS) (l' := l) hW hW' hL hL' X₀ Y₀ X₀ Y₀
  rw [cylinderMor_id, cylinderMor_id] at h
  exact ((Category.id_comp _).symm.trans h).trans (Category.comp_id _)

end BordismPresentation.ModularFunctor

end
