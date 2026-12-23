/-
The class of a reversed handle cobordism between the chosen models.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.CohandleSquare
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueMor

/-!
# The cutting morphism

A reversed handle cobordism, changed to two given models, gives a morphism from the glued surface
to the surface cut open, independent of the choices.  For labels `p`, `q` of the glued circles
`a`, `b` and `f : pᘁ ⟶ q` the cutting morphism is this class, between the chosen models, for the
gluing read from `b` to `a` and the coupon `f` on the arc.

## Main definitions

* `BordismPresentation.ModularFunctor.coglueClass X₀ Y₀ W`.
* `BordismPresentation.ModularFunctor.coglueMor G ha hb hl f`: the cutting morphism.

## Main results

* `BordismPresentation.ModularFunctor.coglueClass_natural`, `coglueClass_eq`.
* `BordismPresentation.ModularFunctor.coglueMor_eq`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {S S' T T' : ParametrizedSurface} {a b : S.index} {a' b' : S'.index}
  {G : Gluing S a b T} {G' : Gluing S' a' b' T'} {X : SmoothModel S} {Y : SmoothModel T}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V V' : C} {E : RibbonDiagramB C (.of (V', false)) (.of (V, true))}
  {lS : S.index → C} {l : T.index → C}
  {W : DecoratedCobordism (Y.decorate l) (X.decorate lS)}

/-- The class of a reversed handle cobordism between two other models. -/
def coglueClass (X₀ : SmoothModel S) (Y₀ : SmoothModel T) (hW : IsCohandle G X Y E W) :
    (⟨Y₀.decorate l⟩ : Cob (cobordismLaws C)) ⟶ ⟨X₀.decorate lS⟩ :=
  cylinderMor Y₀ Y (Morphism.id T) l ≫
    Cob.homMk (S := (⟨Y.decorate l⟩ : Cob (cobordismLaws C))) (T := ⟨X.decorate lS⟩) W
      hW.isAdmissible ≫ cylinderMor X X₀ (Morphism.id S) lS

variable {X' : SmoothModel S'} {Y' : SmoothModel T'}

omit lS l W in
/-- **Naturality.**  The classes commute with compatible morphisms of one weight. -/
theorem coglueClass_natural {f : Morphism S S'} {g : Morphism T T'}
    {hf : S.surface.carrier ≃ₜ S'.surface.carrier} {hg : T.surface.carrier ≃ₜ T'.surface.carrier}
    (hfr : f.IsRepresentedBy hf) (hgr : g.IsRepresentedBy hg)
    (hbody : ∀ x ∈ S.body, hg (G.toFun x) = G'.toFun (hf x)) (ha : f.perm a = a')
    (hb : f.perm b = b') (hkeep : ∀ j, f.perm (G.keep j) = G'.keep (g.perm j))
    (hweight : g.weight = f.weight) {lS' : S'.index → C} {l' : T'.index → C}
    {W : DecoratedCobordism (Y.decorate fun j => l' (g.perm j))
      (X.decorate fun i => lS' (f.perm i))}
    {W' : DecoratedCobordism (Y'.decorate l') (X'.decorate lS')} (hW : IsCohandle G X Y E W)
    (hW' : IsCohandle G' X' Y' E W')
    (X₀ : SmoothModel S) (Y₀ : SmoothModel T) (X₀' : SmoothModel S') (Y₀' : SmoothModel T') :
    cylinderMor Y₀ Y₀' g l' ≫ coglueClass X₀' Y₀' hW' =
      coglueClass X₀ Y₀ hW ≫ cylinderMor X₀ X₀' f lS' :=
  compose_square (cylinderMor_comp_id Y₀ Y₀' Y' g l') (cylinderMor_id_comp Y₀ Y Y' g l')
    (hW.cylinderMor_square hfr hgr hbody ha hb hkeep hweight hW')
    (cylinderMor_comp_id X X' X₀' f lS') (cylinderMor_id_comp X X₀ X₀' f lS')

/-- **Independence.**  All reversed handle cobordisms of one gluing give one class. -/
theorem coglueClass_eq {X' : SmoothModel S} {Y' : SmoothModel T}
    {W' : DecoratedCobordism (Y'.decorate l) (X'.decorate lS)} (hW : IsCohandle G X Y E W)
    (hW' : IsCohandle G X' Y' E W') (X₀ : SmoothModel S) (Y₀ : SmoothModel T) :
    coglueClass X₀ Y₀ hW' = coglueClass X₀ Y₀ hW := by
  have h := coglueClass_natural (f := Morphism.id S) (g := Morphism.id T) (G' := G)
    (hf := Homeomorph.refl _) (hg := Homeomorph.refl _) ⟨isDiscHomeo_refl, rfl⟩
    ⟨isDiscHomeo_refl, rfl⟩ (fun _ _ => rfl) rfl rfl (fun _ => rfl) rfl
    (lS' := lS) (l' := l) hW hW' X₀ Y₀ X₀ Y₀
  rw [cylinderMor_id, cylinderMor_id] at h
  exact ((Category.id_comp _).symm.trans h).trans (Category.comp_id _)

variable [Limits.HasZeroMorphisms C]

/-- **Every gluing has reversed handle cobordisms.** -/
theorem exists_cohandle (G : Gluing S a b T) (X : SmoothModel S) {lS : S.index → C}
    {l : T.index → C} {V V' : C} (hV : lS a = V) (hV' : lS b = V')
    (hl : ∀ j, lS (G.keep j) = l j) (f : V'ᘁ ⟶ V) :
    ∃ (Y : SmoothModel T) (W : DecoratedCobordism (Y.decorate l) (X.decorate lS)),
      IsCohandle G X Y (RibbonDiagramB.coupon (.of (V', false)) (.of (V, true)) f) W := by
  obtain ⟨Y, B, q, hq⟩ := exists_isHandleMap G X
  obtain ⟨W, -, hW⟩ := exists_isCohandle hq hV hV' hl f
  exact ⟨Y, W, hW⟩

variable (G : Gluing S a b T) {p q : C}

/-- The cutting morphism of a morphism `f : pᘁ ⟶ q`. -/
def coglueMor (ha : lS a = p) (hb : lS b = q) (hl : ∀ j, lS (G.keep j) = l j) (f : pᘁ ⟶ q) :
    (⟨(model T).decorate l⟩ : Cob (cobordismLaws C)) ⟶ ⟨(model S).decorate lS⟩ :=
  coglueClass (model S) (model T)
    (exists_cohandle (swapGluing G) (model S) hb ha hl f).choose_spec.choose_spec

/-- Every reversed handle cobordism with this coupon gives the cutting morphism. -/
theorem coglueMor_eq (ha : lS a = p) (hb : lS b = q) (hl : ∀ j, lS (G.keep j) = l j)
    (f : pᘁ ⟶ q) {X : SmoothModel S} {Y : SmoothModel T}
    {W : DecoratedCobordism (Y.decorate l) (X.decorate lS)}
    (hW : IsCohandle (swapGluing G) X Y
      (RibbonDiagramB.coupon (.of (p, false)) (.of (q, true)) f) W) :
    coglueClass (model S) (model T) hW = coglueMor G ha hb hl f :=
  coglueClass_eq _ hW _ _

end BordismPresentation.ModularFunctor

end
