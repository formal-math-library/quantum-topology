import Canon.Lemmas.HigherCat.HoCat

/-!
# Classes of arrows and the homotopy category of a Segal space

The homotopy category of a Segal space has its objects as objects and the classes of its arrows as
morphisms. This file names the set of classes of arrows, says when a given category is the
homotopy category, and gives the comparison for the discrete nerve of a category.

## Main definitions

* `Published2.SegalSpace.ArrowClass X x y`: the classes of arrows from `x` to `y`.
* `Published2.SegalSpace.IsHomotopyCategory X φ ψ`: a category is the homotopy category of `X`.
* `Published2.SegalSpace.ofNerve C`: from the homotopy category of the nerve of `C` to `C`.
-/

universe w v u

open CategoryTheory Simplicial

namespace Published2.SegalSpace

open HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {x y z : X.Obj}

variable (X x y) in
/-- The set of *classes of arrows* from `x` to `y` in an (n+1)-uple simplicial space `X`: the
isomorphism classes of the objects of the mapping space from `x` to `y`. For `n = 0` these are the
homotopy classes of arrows, that is, the path components of the mapping space.

See more: rezk-model-homotopy-theory p.12
See more: calaque-scheimbauer-infinity-n-cobordisms p.15
Convention: for an arbitrary (n+1)-uple simplicial space these are the classes of the equivalence relation that isomorphism of objects generates; in an n-fold Segal space, as in the source, isomorphism is an equivalence relation already. -/
def ArrowClass : Type u :=
  Quot (IsEquivalentObj (X.homSpace x y))

/-- The class `h` is a composite of the class `f` followed by the class `g`: some composition
witness, a triangle of `X`, has its first arrow in `f`, its second in `g` and its composite in
`h`. -/
def ArrowClass.IsComposite (f : ArrowClass X x y) (g : ArrowClass X y z) (h : ArrowClass X x z) :
    Prop :=
  ∃ t : (X.compSpace x y z).Obj, Quot.mk _ (objMap (X.compFirst x y z) t) = f ∧
    Quot.mk _ (objMap (X.compSecond x y z) t) = g ∧
      Quot.mk _ (objMap (X.compComposite x y z) t) = h

variable (X) in
/-- A category `C` *is the homotopy category* of an (n+1)-uple simplicial space `X`, through a
bijection `φ` from the objects of `X` to those of `C` and bijections `ψ` from the classes of arrows
of `X` to the morphisms of `C`: the identity arrows give the identities, and a class of arrows is a
composite of two others exactly when its morphism is the composite of theirs.

See more: rezk-model-homotopy-theory p.13
See more: calaque-scheimbauer-infinity-n-cobordisms p.15 -/
structure IsHomotopyCategory {C : Type w} [Category.{v} C] (φ : X.Obj ≃ C)
    (ψ : ∀ x y : X.Obj, ArrowClass X x y ≃ (φ x ⟶ φ y)) : Prop where
  /-- The class of an identity arrow is an identity. -/
  map_id (x : X.Obj) : ψ x x (Quot.mk _ (X.idHom x)) = 𝟙 (φ x)
  /-- Classes of arrows are composed through the composition witnesses. -/
  isComposite_iff {x y z : X.Obj} (f : ArrowClass X x y) (g : ArrowClass X y z)
    (h : ArrowClass X x z) : f.IsComposite g h ↔ ψ x y f ≫ ψ y z g = ψ x z h

/-- The comparison functor from the homotopy category of the discrete nerve of a category `C` to
`C`. It sends an object of the nerve to the object of `C` that it is, and the class of an arrow to
the morphism of `C` that the arrow is.

See more: rezk-model-homotopy-theory p.13
See more: rezk-model-homotopy-theory p.12 -/
noncomputable def ofNerve (C : Type u) [Category.{v} C] :
    hoCat (discreteSpace.obj (nerve C)) ⥤ C :=
  hoCat.lift (X := discreteSpace.obj (nerve C)) (fun x => nerveEquiv x)
    (fun x y => nerveClassEquiv C x y) (nerveClassEquiv_idHom C) (nerveClassEquiv_comp C)

end Published2.SegalSpace
