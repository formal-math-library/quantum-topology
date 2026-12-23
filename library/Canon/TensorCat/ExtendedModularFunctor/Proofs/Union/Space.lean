/-
The spaces that a field theory gives to surfaces with simple labels.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.GraphTheory
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Core
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.Exists
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Union.Cob

/-!
# Spaces of simply labelled surfaces

A field theory on decorated cobordisms gives a space to each surface with simple labels, by its
chosen model, and linear isomorphisms to morphisms of surfaces, functorially.

## Main definitions

* `BordismPresentation.ModularFunctor.labelObj S l`: the model coloured by the representatives.
* `BordismPresentation.ModularFunctor.GraphTheory.space`, `GraphTheory.spaceMap`.

## Main results

* `BordismPresentation.ModularFunctor.GraphTheory.congrLab_space`: identifications of equal
  labellings are identities of cobordisms.
* `BordismPresentation.ModularFunctor.GraphTheory.spaceMap_id`, `spaceMap_comp`.
-/

open CategoryTheory MonoidalCategory DGGPR BordismB BordismB.ParametrizedSurface TensorCat

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] {S T U : ParametrizedSurface}

/-- The chosen model of a surface, its circles coloured by representatives of their labels. -/
def labelObj (S : ParametrizedSurface) (l : S.index → SimpleClass C) : Cob (cobordismLaws C) :=
  ⟨(model S).decorate fun i => (l i).out⟩

namespace GraphTheory

variable (Th : GraphTheory C)

/-- The space of a surface with simple labels. -/
def space (S : ParametrizedSurface) (l : S.index → SimpleClass C) : FGModuleCat.{0} ℂ :=
  Th.functor.obj (labelObj S l)

/-- The action of a morphism of surfaces: that of its cobordism. -/
def spaceMap (f : Morphism S T) (l : T.index → SimpleClass C) :
    Th.space S (fun i => l (f.perm i)) ≃ₗ[ℂ] Th.space T l :=
  FGModuleCat.isoToLinearEquiv (Th.functor.mapIso (@asIso _ _ _ _
    (cylinderMor (model S) (model T) f fun i => (l i).out)
    (isIso_cylinderMor (model S) (model T) f fun i => (l i).out)))

/-- It is the map of the cobordism. -/
theorem spaceMap_apply (f : Morphism S T) (l : T.index → SimpleClass C)
    (x : Th.space S fun i => l (f.perm i)) :
    Th.spaceMap f l x =
      Th.functor.map (cylinderMor (model S) (model T) f fun i => (l i).out) x :=
  rfl

/-- **An identification of equal labellings** is the identity of the cobordism category. -/
theorem congrLab_space {l l' : S.index → SimpleClass C} (h : l = l') (x : Th.space S l) :
    congrLab (Th.space S) h x = Th.functor.map (eqToHom (congrArg (labelObj S) h)) x := by
  subst h
  rw [eqToHom_refl, Th.functor.map_id]
  rfl

/-- The identity acts as the identity. -/
theorem spaceMap_id (S : ParametrizedSurface) (l : S.index → SimpleClass C) (x : Th.space S l) :
    Th.spaceMap (Morphism.id S) l x = x :=
  (congrArg (fun φ : labelObj S l ⟶ labelObj S l => Th.functor.map φ x)
    (cylinderMor_id (model S) fun i => (l i).out)).trans
      ((congrArg (fun φ : Th.space S l ⟶ Th.space S l => φ x) (Th.functor.map_id _)).trans rfl)

/-- Composites act as composites. -/
theorem spaceMap_comp (g : Morphism T U) (f : Morphism S T) (l : U.index → SimpleClass C)
    (x : Th.space S fun i => l (g.perm (f.perm i))) :
    Th.spaceMap (g.comp f) l x = Th.spaceMap g l (Th.spaceMap f (fun j => l (g.perm j)) x) :=
  (congrArg (fun φ : labelObj S (fun i => l (g.perm (f.perm i))) ⟶ labelObj U l =>
      Th.functor.map φ x) (cylinderMor_comp (X := model S) (Y := model T) (W := model U) g f
        fun i => (l i).out)).trans
    ((congrArg (fun φ : Th.space S (fun i => l (g.perm (f.perm i))) ⟶ Th.space U l => φ x)
      (Th.functor.map_comp _ _)).trans (ConcreteCategory.comp_apply _ _ x))

end GraphTheory

end BordismPresentation.ModularFunctor

end
