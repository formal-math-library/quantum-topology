import Canon.Published5.ManifoldCuts
import Canon.Published5.ManifoldSequences

/-!
# Forgetting the cuts of a long manifold

The long manifolds with cuts form a simplicial space, whose realisation maps to the space of all
long manifolds: the map forgets the cuts. It compares the nerve of the cobordism category with the
space of long manifolds.

## Main definitions

* `Published5.forgetCuts F E d q`: the map in the place `q`.
* `Published5.cutsToLongSeq F E d`: these maps as a map of sequences under stabilisation.
-/

open Bundle CategoryTheory HigherBord

noncomputable section

namespace Published5

variable {X : Type} (F : Type) (E : X → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] (d : ℕ)

/-- The map from the realisation of the simplicial space of long manifolds with cuts in `ℝ^(1+q)` to
the space of long manifolds that forgets the cuts. -/
def forgetCuts (q : ℕ) : singularRealisation.obj (cutSets F E d q) ⟶
    TopCat.toSSet.obj (TopCat.of (longManifolds F E d (1 + q) 1)) where
  app p := (TopCat.toSSet.map (TopCat.ofHom
    ⟨fun x : CutManifold F E d q p.unop.len => x.manifold, CutManifold.continuous_manifold⟩)).app p

/-- The **map that forgets the cuts**, from the sequence of the realisations of the simplicial
spaces of long manifolds with cuts to the sequence of the spaces of long manifolds. In the place `q`
it sends a long manifold in `ℝ × (-1, 1)^q` with cuts, and any point of a simplex, to the manifold
alone.

See more: bokstedt-madsen-cobordism-category-waldhausen p.10
See more: schommer-pries-invertible-tft p.38
Convention: one direction of cutting, k = 1 in the first source and n = 1 in the second, in all dimensions 1+q of the surrounding space at once; spaces stand for their singular sets. -/
def cutsToLongSeq : cutsSeq F E d ⟶ longSeq F E d :=
  NatTrans.ofSequence (forgetCuts F E d) fun q => by
    simp only [cutsSeq, longSeq]
    rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
    rfl

end Published5
