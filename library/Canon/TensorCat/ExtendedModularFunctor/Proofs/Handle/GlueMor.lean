/-
The cobordism of a gluing between the chosen models.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Exists
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueClass
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Lagrangian
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.SwapGluing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.Exists

/-!
# The gluing morphism of a pairing

Let the circles `a`, `b` with labels `p`, `q` be glued, and let `c : q ⊗ p ⟶ 𝟙` be given.  The
gluing morphism is the class, between the chosen models, of a handle cobordism of the gluing read
from `b` to `a`: on its arc is the coupon adjoint to `c`, standing upright on the foot of `b`.

## Main definitions

* `BordismPresentation.ModularFunctor.mate c`: the morphism `q ⟶ pᘁ` adjoint to `c`.
* `BordismPresentation.ModularFunctor.glueMor G ha hb hl c`: the gluing morphism.

## Main results

* `BordismPresentation.ModularFunctor.glueMor_eq`: every such handle cobordism gives it.
* `BordismPresentation.ModularFunctor.glueMor_natural`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The morphism to the dual adjoint to a pairing. -/
def mate {p q : C} (c : q ⊗ p ⟶ 𝟙_ C) : q ⟶ pᘁ :=
  tensorRightHomEquiv q p pᘁ (𝟙_ C) c ≫ (λ_ pᘁ).hom

variable {S T : ParametrizedSurface} {a b : S.index}

/-- **Every gluing has handle cobordisms.** -/
theorem exists_handle (G : Gluing S a b T) (X : SmoothModel S) {lS : S.index → C}
    {l : T.index → C} {V V' : C} (hV : lS a = V) (hV' : lS b = V')
    (hl : ∀ j, lS (G.keep j) = l j) (f : V ⟶ V'ᘁ) :
    ∃ (Y : SmoothModel T) (W : DecoratedCobordism (X.decorate lS) (Y.decorate l)),
      IsHandle G X Y (RibbonDiagramB.coupon (.of (V, true)) (.of (V', false)) f) W := by
  obtain ⟨Y, B, q, hq⟩ := exists_isHandleMap G X
  obtain ⟨W, -, hW⟩ := exists_isHandle hq hV hV' hl f
  exact ⟨Y, W, hW⟩

variable (G : Gluing S a b T)
  {lS : S.index → C} {l : T.index → C} {p q : C}

/-- The gluing morphism of a pairing. -/
def glueMor (ha : lS a = p) (hb : lS b = q) (hl : ∀ j, lS (G.keep j) = l j)
    (c : q ⊗ p ⟶ 𝟙_ C) :
    (⟨(model S).decorate lS⟩ : Cob (cobordismLaws C)) ⟶ ⟨(model T).decorate l⟩ :=
  glueClass (model S) (model T)
    (exists_handle (swapGluing G) (model S) hb ha hl (mate c)).choose_spec.choose_spec

/-- Every handle cobordism with this coupon gives the gluing morphism. -/
theorem glueMor_eq (ha : lS a = p) (hb : lS b = q) (hl : ∀ j, lS (G.keep j) = l j)
    (c : q ⊗ p ⟶ 𝟙_ C) {X : SmoothModel S} {Y : SmoothModel T}
    {W : DecoratedCobordism (X.decorate lS) (Y.decorate l)}
    (hW : IsHandle (swapGluing G) X Y
      (RibbonDiagramB.coupon (.of (q, true)) (.of (p, false)) (mate c)) W) :
    glueClass (model S) (model T) hW = glueMor G ha hb hl c :=
  glueClass_eq _ hW (IsHandle.carriesLagrangians
    (exists_handle (swapGluing G) (model S) hb ha hl (mate c)).choose_spec.choose_spec)
    hW.carriesLagrangians _ _

variable {S' T' : ParametrizedSurface} {a' b' : S'.index} (G' : Gluing S' a' b' T')

/-- **The gluing morphism commutes with compatible morphisms of one weight.** -/
theorem glueMor_natural {f : Morphism S S'} {g : Morphism T T'}
    {hf : S.surface.carrier ≃ₜ S'.surface.carrier} {hg : T.surface.carrier ≃ₜ T'.surface.carrier}
    (hfr : f.IsRepresentedBy hf) (hgr : g.IsRepresentedBy hg)
    (hbody : ∀ x ∈ S.body, hg (G.toFun x) = G'.toFun (hf x)) (hfa : f.perm a = a')
    (hfb : f.perm b = b') (hkeep : ∀ j, f.perm (G.keep j) = G'.keep (g.perm j))
    (hweight : g.weight = f.weight) {lS' : S'.index → C} {l' : T'.index → C} (ha : lS' a' = p)
    (hb : lS' b' = q) (hl : ∀ j, lS' (G'.keep j) = l' j) (c : q ⊗ p ⟶ 𝟙_ C) :
    cylinderMor (model S) (model S') f lS' ≫ glueMor G' ha hb hl c =
      glueMor G (lS := fun i => lS' (f.perm i)) (l := fun j => l' (g.perm j))
          (show lS' (f.perm a) = p by rw [hfa, ha]) (show lS' (f.perm b) = q by rw [hfb, hb])
          (fun j => by show lS' (f.perm (G.keep j)) = _; rw [hkeep, hl]) c ≫
        cylinderMor (model T) (model T') g l' := by
  rw [glueMor, glueMor]
  refine glueClass_natural hfr hgr (G := swapGluing G) (G' := swapGluing G') hbody hfb hfa hkeep
    hweight _ _ ?_ ?_ _ _ _ _
  · exact IsHandle.carriesLagrangians (exists_handle (swapGluing G) (model S)
      (lS := fun i => lS' (f.perm i)) (l := fun j => l' (g.perm j))
      (show lS' (f.perm b) = q by rw [hfb, hb]) (show lS' (f.perm a) = p by rw [hfa, ha])
      (fun j => show lS' (f.perm (G.keep j)) = _ by rw [hkeep, hl]) _).choose_spec.choose_spec
  · exact IsHandle.carriesLagrangians
      (exists_handle (swapGluing G') (model S') hb ha hl _).choose_spec.choose_spec

end BordismPresentation.ModularFunctor

end
