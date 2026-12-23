import Canon.Lemmas.Links2.SkeinCategory.PlaneMap
import Canon.Published2.SkeinCategory.InducedUnion

/-!
# The action of configurations of discs on the skein category of the plane

An embedding of `m` planes in `n` planes carries an `m`-tuple of objects of the skein category of
the plane to an `n`-tuple, and likewise for morphisms. For `n = 1` these are the operations of the
little discs on the skein category of the plane.

## Main definitions

* `Published2.SkeinCategory.planesFunctor`: the functor from `m`-tuples to `n`-tuples.
-/

open CategoryTheory FactorizationHomology.Disk2Op RibbonGraphB TopologicalSpace
open scoped ContDiff Manifold

universe w v u

noncomputable section

namespace Published2.SkeinCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {m n : ℕ}

/-- The functor from `m`-tuples to `n`-tuples of the skein category of the plane that is induced by
the embedding `c` of `m` planes in `n` planes. Its component in the plane `j` moves the entries of
the planes that go into this plane by their embeddings and puts them beside each other; it is the
empty object where no plane goes into `j`.

See more: cooke-excision-skein-categories p.31 ; cooke-excision-skein-categories p.5
Convention: the skein category of a disjoint union of planes is given by tuples, one entry for each plane, so that the induced functor is one of several variables, linear in each. -/
def planesFunctor (c : PlanesEmbedding m n) :
    (Fin m → SkeinCat k θ (⊤ : Opens (ℝ × ℝ))) ⥤ (Fin n → SkeinCat k θ (⊤ : Opens (ℝ × ℝ))) :=
  Functor.pi' fun j => Pi.comap _ (planesInto c j) ⋙
    inducedUnion k θ (fun l => planeMap c (planesInto c j l)) (U := fun _ => ⊤)
      (fun _ => le_top) (pairwise_disjoint_planeImage c j) (fun _ p _ => ⟨p, rfl⟩)
      (fun l => (planeMap_injective c (planesInto c j l)).injOn)
      fun l p _ => det_planeMap_pos c (planesInto c j l) p

end Published2.SkeinCategory
