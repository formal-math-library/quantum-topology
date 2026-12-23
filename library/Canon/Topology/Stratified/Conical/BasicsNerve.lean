/-
The coherent nerves of singular manifolds and of basics.
-/
import Canon.Topology.Stratified.Conical.Basics
import Mathlib.AlgebraicTopology.SimplicialNerve

/-!
# Coherent nerves of singular manifolds and basics

The simplicial categories of singular manifolds and of basics become simplicial sets by the
homotopy coherent nerve.

## Main definitions

* `Topology.bscNerve`, `Topology.snglrNerve`, `Topology.bscNerveι`: the coherent nerves of basics
  and of singular manifolds, and the inclusion.
* `Topology.bscNerve.space`, `Topology.snglrNerve.space`: the singular manifold of a vertex.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

noncomputable section

namespace Topology

/-- The morphisms of singular manifolds as vertices of the spaces of embeddings. -/
instance : Category SnglrInfty where
  Hom X Y := (embeddingSpace X.space Y.space) _⦋0⦌
  id X := ((embeddingSpace.id X.space).app (op ⦋0⦌)) PUnit.unit
  comp {X Y Z} f g := (embeddingSpace.comp X.space Y.space Z.space).app (op ⦋0⦌) (f, g)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Singular manifolds form a simplicial category. -/
instance : SimplicialCategory SnglrInfty where
  toEnrichedCategory := inferInstance
  homEquiv := (SSet.unitHomEquiv _).symm
  homEquiv_id _ := (SSet.unitHomEquiv _).symm_apply_eq.2 rfl
  homEquiv_comp f g := (SSet.unitHomEquiv _).symm_apply_eq.2
    (congrArg₂ (fun a b => (embeddingSpace.comp _ _ _).app (op ⦋0⦌) (a, b))
      ((SSet.unitHomEquiv _).apply_symm_apply f).symm
      ((SSet.unitHomEquiv _).apply_symm_apply g).symm)

/-- The morphisms of basics are those of singular manifolds. -/
instance : Category BscInfty where
  Hom X Y := X.toSnglr ⟶ Y.toSnglr
  id X := 𝟙 X.toSnglr
  comp f g := f ≫ g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The basics form a simplicial category. -/
instance : SimplicialCategory BscInfty where
  toEnrichedCategory := inferInstance
  homEquiv := (SSet.unitHomEquiv _).symm
  homEquiv_id _ := (SSet.unitHomEquiv _).symm_apply_eq.2 rfl
  homEquiv_comp f g := (SSet.unitHomEquiv _).symm_apply_eq.2
    (congrArg₂ (fun a b => (embeddingSpace.comp _ _ _).app (op ⦋0⦌) (a, b))
      ((SSet.unitHomEquiv _).apply_symm_apply f).symm
      ((SSet.unitHomEquiv _).apply_symm_apply g).symm)

/-- The ∞-category of singular manifolds as a simplicial set: the coherent nerve. -/
def snglrNerve : SSet.{1} :=
  SimplicialNerve SnglrInfty

/-- The ∞-category `Bsc` of basics as a simplicial set: the coherent nerve. -/
def bscNerve : SSet.{1} :=
  SimplicialNerve BscInfty

/-- The inclusion of basics in singular manifolds. -/
def bscNerveι : bscNerve ⟶ snglrNerve where
  app _ := TypeCat.ofHom fun S => S.comp SSet BscInfty.ι
  naturality _ _ _ := rfl

/-- The basic that a vertex of the coherent nerve is. -/
def bscNerve.space (s : bscNerve _⦋0⦌) : ConicallySmoothStratifiedSpace :=
  (s.obj ⟨⟨0⟩⟩).toSnglr.space

/-- The singular manifold that a vertex of the coherent nerve is. -/
def snglrNerve.space (s : snglrNerve _⦋0⦌) : ConicallySmoothStratifiedSpace :=
  (s.obj ⟨⟨0⟩⟩).space

/-- The vertex of the coherent nerve that a singular manifold is. -/
def snglrNerve.vertex (X : SnglrInfty) : snglrNerve _⦋0⦌ where
  obj _ := X
  map _ _ := CartesianMonoidalCategory.toUnit _ ≫ embeddingSpace.id X.space
  map_id _ := rfl
  map_comp _ _ _ := rfl

end Topology

