/-
The category of operators of the topological category of manifolds.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Mathlib.CategoryTheory.Enriched.EnrichedCat

/-!
# Operators on manifolds

The manifolds of dimension `n` and their open embeddings form a topological category `Man n`. With
the disjoint union it is a topological coloured operad, which has a category of operators.

## Main definitions

* `Published2.ManifoldOperad.IsMan n M`: the space `M` is a manifold of dimension `n`.
* `Published2.ManifoldOperad.Man n`: the manifolds of dimension `n`.
* `Published2.ManifoldOperad.Operators n`: the category of operators.
-/

universe u

open CategoryTheory InfinityCat Topology

noncomputable section

namespace Published2.ManifoldOperad

/-- The space `M` is a topological manifold of dimension `n`: a paracompact Hausdorff space in which
every point has a neighbourhood that is homeomorphic to an open subset of `ℝⁿ`. It may have
infinitely many components. -/
def IsMan (n : ℕ) (M : Type u) [TopologicalSpace M] : Prop :=
  T2Space M ∧ ParacompactSpace M ∧ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M)

/-- The topological manifolds of dimension `n`. -/
def Man (n : ℕ) : Type (u + 1) :=
  {M : TopCat.{u} // IsMan n M}

namespace Man

variable {n : ℕ}

instance instCoeSort : CoeSort (Man.{u} n) (Type u) :=
  ⟨fun M => M.1⟩

/-- The morphisms of `Man n` are the open embeddings. -/
instance instCategory : Category.{u} (Man.{u} n) where
  Hom M N := {f : C(M, N) // IsOpenEmbedding f}
  id M := ⟨.id M, .id⟩
  comp f g := ⟨g.1.comp f.1, g.2.comp f.2⟩

/-- The space of open embeddings of `M` in `N` has the compact-open topology. -/
instance instTopologicalSpaceHom (M N : Man.{u} n) : TopologicalSpace (M ⟶ N) :=
  instTopologicalSpaceSubtype

/-- Composition of open embeddings is continuous. -/
theorem continuous_comp (M N P : Man.{u} n) :
    Continuous fun p : (M ⟶ N) × (N ⟶ P) => p.1 ≫ p.2 := by
  obtain ⟨_⟩ := N.2.2.2
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) N
  exact (ContinuousMap.continuous_comp'.comp
    (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _

/-- The set of points of a manifold. -/
def points (n : ℕ) : Man.{u} n ⥤ Type u where
  obj M := M
  map f := ↾f.1

end Man

/-- The **category of operators** of the topological category `Man n` of manifolds of dimension `n`
and open embeddings, in which an operation from finitely many manifolds to a manifold `N` is an open
embedding of their disjoint union in `N`. An object is a finite family `(M_i)` of manifolds. A
morphism from `(M_i)` to `(N_j)` is a map of index sets `α` that need not be defined everywhere,
together with an open embedding of the disjoint union of the `M_i` with `α i = j` in `N_j` for each
`j`. The morphisms form spaces.

See more: lurie-ha p.176
See more: lurie-ha p.922
See more: lurie-ha p.973
Convention: an open embedding of a disjoint union is given by open embeddings of its members with disjoint images. -/
def Operators (n : ℕ) : EnrichedCat.{u, u + 1, u + 1} TopCat.{u} :=
  .of TopCat.{u} (OperadicNerve.Fam (Man.points.{u} n) Man.continuous_comp)

end Published2.ManifoldOperad

end
