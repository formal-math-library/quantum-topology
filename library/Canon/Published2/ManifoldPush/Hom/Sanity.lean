import Canon.Published2.ManifoldPush.Hom
import Canon.Lemmas.Links2.ManifoldCoCartesian
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Tests for the canonical morphism from a family of manifolds to its push

* universal property: composition with the morphism is a homeomorphism from the morphisms over `β`
  out of the push to the morphisms over the composite of `α` and `β` out of the family
  (`precompHomeomorph`); so the morphism is a coCartesian edge of the symmetric monoidal ∞-category
  of manifolds (`isCoCartesianEdge_pushHom`) and a coCartesian morphism in Mathlib's sense
  (`isStronglyCocartesian_pushHom`);
* the morphism to the push along the identity is an isomorphism (`isIso_pushHom_some`), and pushing
  twice is pushing along the composite (`nonempty_push_push_iso`).
-/

namespace Published2.ManifoldPush.Sanity

universe u

open CategoryTheory FactorizationHomology Topology Opposite Simplicial MfldOp.Fam

variable {n l : ℕ} {X Y : MfldOp.Fam.{u} n}

/-- The canonical morphism lies over `α`. -/
theorem index_pushHom (X : MfldOp.Fam.{u} n) (α : Fin X.1 → Option (Fin l)) :
    Hom.index (pushHom X α) = α := rfl

/-- The morphism out of the push that a morphism `f` over the composite of `α` and `β` factors
through. -/
def desc (α : Fin X.1 → Option (Fin l)) (β : Fin l → Option (Fin Y.1)) (f : X ⟶ Y)
    (hf : Hom.index f = fun i => (α i).bind β) : push X α ⟶ Y :=
  ⟨(β, (Hom.map f).comp (pushSection α)), fun y => by
    have h := (indexPt_pushMap (α := α) (pushSection α y)).symm.trans
      (congrArg _ (pushMap_pushSection y))
    exact (f.2.1 _).trans ((congrArg _ hf).trans
      ((Option.bind_assoc _ α β).symm.trans (congrArg (Option.bind · β) h))),
    f.2.2.comp ((Function.LeftInverse.isEmbedding pushMap_pushSection continuous_pushMap
      (pushSection α).continuous).restrictPreimage _)⟩

theorem eq_inr_of_indexPt {y : Y.pointed} (h : Y.indexPt y = none) : y = .inr ⟨⟩ := by
  rcases y with y | y
  · nomatch h
  · rfl

theorem pushHom_comp_desc (α : Fin X.1 → Option (Fin l)) (β : Fin l → Option (Fin Y.1)) (f : X ⟶ Y)
    (hf : Hom.index f = fun i => (α i).bind β) : pushHom X α ≫ desc α β f hf = f := by
  refine Subtype.ext (Prod.ext hf.symm (ContinuousMap.ext fun x => ?_))
  change Hom.map f (pushSection α (pushMap α x)) = Hom.map f x
  cases hx : pushMap α x with
  | inl y => rw [← hx, pushSection_pushMap ⟨y, hx.symm⟩]
  | inr y =>
    have h : (X.indexPt x).bind α = none :=
      (indexPt_pushMap (α := α) x).symm.trans (congrArg _ hx)
    refine (eq_inr_of_indexPt (f.2.1 _)).trans (eq_inr_of_indexPt ((f.2.1 x).trans
      ((congrArg _ hf).trans ((Option.bind_assoc _ α β).symm.trans
        (congrArg (Option.bind · β) h))))).symm

theorem desc_pushHom_comp (α : Fin X.1 → Option (Fin l)) (g : push X α ⟶ Y) :
    desc α (Hom.index g) (pushHom X α ≫ g) rfl = g :=
  Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun y =>
    congrArg (Hom.map g) (pushMap_pushSection y)))

/-- Composition with the canonical morphism is a homeomorphism from the morphisms over `β` out of
the push to the morphisms over the composite of `α` and `β` out of the family. -/
def precompHomeomorph (α : Fin X.1 → Option (Fin l)) (β : Fin l → Option (Fin Y.1)) :
    {g : push X α ⟶ Y // Hom.index g = β} ≃ₜ
      {f : X ⟶ Y // Hom.index f = fun i => (α i).bind β} where
  toFun g := ⟨pushHom X α ≫ g.1, funext fun i => congrArg (α i).bind g.2⟩
  invFun f := ⟨desc α β f.1 f.2, rfl⟩
  left_inv := by
    rintro ⟨g, rfl⟩
    exact Subtype.ext (desc_pushHom_comp α g)
  right_inv f := Subtype.ext (pushHom_comp_desc α β f.1 f.2)
  continuous_toFun := ((continuous_comp X (push X α) Y).comp
    (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  continuous_invFun := (continuous_hom_of (X := push X α) (Y := Y)
    ((ContinuousMap.continuous_precomp (pushSection α)).comp
      ((continuous_hom_map X Y).comp continuous_subtype_val))
    (IsLocallyConstant.const β)).subtype_mk _

/-- The canonical morphism is a coCartesian edge of the symmetric monoidal ∞-category of manifolds:
the push is the tensor product of the members along `α`. -/
theorem isCoCartesianEdge_pushHom (X : MfldOp.Fam.{u} n) (α : Fin X.1 → Option (Fin l)) :
    InfinityCat.IsCoCartesianEdge (MfldOp.proj.{u} n)
      ((CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (pushHom X α))) :=
  ManifoldCoCartesian.isCoCartesianEdge _ fun _ β => ⟨precompHomeomorph α β, fun _ => rfl⟩

/-- The canonical morphism is coCartesian in the category of operators. -/
theorem isStronglyCocartesian_pushHom (X : MfldOp.Fam.{u} n) (α : Fin X.1 → Option (Fin l)) :
    (indexFunctor.{u} n).IsStronglyCocartesian
      (R := InfinityCat.FinPtd.of X.1) (S := InfinityCat.FinPtd.of l) α (pushHom X α) where
  toIsHomLift := IsHomLift.map (indexFunctor.{u} n) (pushHom X α)
  universal_property' {Y} β f hf := by
    have h : Hom.index f = fun i => (α i).bind β :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (indexFunctor.{u} n) _ _ _ f hf).symm
    refine ⟨desc α β f h, ⟨IsHomLift.map (indexFunctor.{u} n) (desc α β f h),
      pushHom_comp_desc α β f h⟩, fun g ⟨hg, hgf⟩ => ?_⟩
    obtain rfl : β = Hom.index g :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ (indexFunctor.{u} n) _ _ _ g hg
    subst hgf
    exact (desc_pushHom_comp α g).symm

/-- The canonical morphism to the push along the identity is an isomorphism. -/
theorem isIso_pushHom_some (X : MfldOp.Fam.{u} n) : IsIso (pushHom X some) :=
  have := isStronglyCocartesian_pushHom X some
  have : IsIso (C := InfinityCat.FinPtd.{u + 1}) (X := .of X.1) (Y := .of X.1) some :=
    inferInstanceAs (IsIso (𝟙 (InfinityCat.FinPtd.of.{u + 1} X.1)))
  Functor.IsStronglyCocartesian.isIso_of_base_isIso (indexFunctor.{u} n)
    (R := InfinityCat.FinPtd.of X.1) (S := InfinityCat.FinPtd.of X.1) some (pushHom X some)

/-- Pushing twice is pushing along the composite. -/
theorem nonempty_push_push_iso {k : ℕ} (X : MfldOp.Fam.{u} n) (α : Fin X.1 → Option (Fin l))
    (β : Fin l → Option (Fin k)) :
    Nonempty (push (push X α) β ≅ push X fun i => (α i).bind β) := by
  let a : InfinityCat.FinPtd.of.{u + 1} X.1 ⟶ InfinityCat.FinPtd.of l := α
  let b : InfinityCat.FinPtd.of.{u + 1} l ⟶ InfinityCat.FinPtd.of k := β
  have : (indexFunctor.{u} n).IsStronglyCocartesian a (pushHom X α) :=
    isStronglyCocartesian_pushHom X α
  have : (indexFunctor.{u} n).IsStronglyCocartesian b (pushHom (push X α) β) :=
    isStronglyCocartesian_pushHom (push X α) β
  have : (indexFunctor.{u} n).IsStronglyCocartesian (a ≫ b) (pushHom X fun i => (α i).bind β) :=
    isStronglyCocartesian_pushHom X _
  exact ⟨Functor.IsStronglyCocartesian.codomainIsoOfBaseIso (indexFunctor.{u} n) (f := a ≫ b)
    (g := Iso.refl _) (Category.comp_id _).symm (pushHom X α ≫ pushHom (push X α) β)
    (pushHom X fun i => (α i).bind β)⟩

end Published2.ManifoldPush.Sanity
