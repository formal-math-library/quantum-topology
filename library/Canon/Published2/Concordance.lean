import Canon.Geometry.Manifold.Bordism.Halation

/-!
# Concordance

Two elements of a presheaf on the smooth manifolds, for instance two families of submanifolds over
one base, are concordant when an element over the product of the base with the line begins with the
first and ends with the second.

## Main definitions

* `Published2.Concordance.Base`: the category of smooth manifolds without boundary.
* `Published2.Concordance.AgreeNear F A s t`: the elements `s` and `t` agree near the subset `A`.
* `Published2.Concordance.IsConcordant F s₀ s₁`: the elements `s₀` and `s₁` are concordant.
-/

universe w

open CategoryTheory Manifold Opposite TopologicalSpace
open scoped ContDiff

noncomputable section

namespace Published2.Concordance

/-- A smooth manifold without boundary.  The smooth maps make these manifolds a category.

See more: gmtw-homotopy-type-cobordism p.7 -/
structure Base where
  /-- The manifold. -/
  obj : SmoothManifoldCat
  /-- It has no boundary. -/
  [boundaryless : BoundarylessManifold obj.I obj.M]

instance (X : Base) : BoundarylessManifold X.obj.I X.obj.M :=
  X.boundaryless

/-- The morphisms are the smooth maps. -/
instance : Category Base where
  Hom X Y := C^∞⟮X.obj.I, X.obj.M; Y.obj.I, Y.obj.M⟯
  id _ := ContMDiffMap.id
  comp f g := g.comp f

variable (F : Baseᵒᵖ ⥤ Type w) {X : Base}

/-- The elements `s` and `t` of the presheaf `F` over the manifold `X` **agree near** the subset `A`
of `X`: they have the same restriction to some open neighbourhood of `A`.

See more: gmtw-homotopy-type-cobordism p.8 -/
def AgreeNear (A : Set X.obj.M) (s t : F.obj (op X)) : Prop :=
  ∃ U : Opens X.obj.M, A ⊆ U ∧
    let V : Base := ⟨X.obj.ofOpens U⟩
    let i : V ⟶ X :=
      (⟨Subtype.val, contMDiff_subtype_val⟩ : C^∞⟮X.obj.I, U; X.obj.I, X.obj.M⟯)
    F.map i.op s = F.map i.op t

/-- The elements `s₀` and `s₁` of the presheaf `F` over the manifold `X` are **concordant**: some
element over `X × ℝ` agrees near `X × (-∞, 0]` with the pullback of `s₀` along the projection to `X`
and near `X × [1, ∞)` with that of `s₁`.

See more: gmtw-homotopy-type-cobordism p.8 -/
def IsConcordant (s₀ s₁ : F.obj (op X)) : Prop :=
  let Z : Base := ⟨⟨X.obj.E × ℝ, ModelProd X.obj.H ℝ, X.obj.I.prod 𝓘(ℝ, ℝ), X.obj.M × ℝ⟩⟩
  let p : Z ⟶ X := ContMDiffMap.fst
  ∃ s : F.obj (op Z), AgreeNear F (X := Z) {q | q.2 ≤ 0} s (F.map p.op s₀) ∧
    AgreeNear F (X := Z) {q | 1 ≤ q.2} s (F.map p.op s₁)

end Published2.Concordance
