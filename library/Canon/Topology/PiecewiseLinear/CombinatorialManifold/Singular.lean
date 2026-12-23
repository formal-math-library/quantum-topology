import Canon.Topology.PiecewiseLinear.CombinatorialManifold
import Canon.AlgebraicTopology.SemiSimplicialObject.Basic

/-!
# Simplicial complexes with an orientation or a vertex order

The state sum of Douglas and Reutter is evaluated on a simplicial complex whose top-dimensional
simplices are oriented and whose vertices are totally ordered. The order turns the complex into a
semisimplicial set. Both kinds of data are set up here:

* `Geometry.SimplicialComplex.Orientation` is a coherent choice of orientations of the simplices
  of one dimension, recorded as a sign for every listing of the vertices of such a simplex.
* `Geometry.SimplicialComplex.Simplices` is the set of simplices of a given dimension.
* `Geometry.SimplicialComplex.orderedFace` takes the face of a simplex at given positions in the
  increasing list of its vertices.
* `Geometry.SimplicialComplex.semiSimplicialSet` assembles these faces into a functor, and
  `Geometry.SimplicialComplex.truncatedSemiSimplicialSet` is its truncation.

Where the code calls the complex `X`, a dimension `d` or a truncation level `r`, the conventions
quoted in the docstrings call them `K`, `n` and `m`.

No manifold condition is imposed. Such conditions are found in
`Geometry.SimplicialComplex.IsSingularThreeManifold`, for singular 3-manifolds, and in
`Geometry.SimplicialComplex.OrderedOrientedCombinatorialManifold`, for combinatorial manifolds
that carry both an order and an orientation.
-/

universe u

open CategoryTheory Opposite

noncomputable section

namespace SemiSimplexCategory

/-- The semisimplex category restricted to its objects of dimension at most `r`, with all arrows
between them. -/
abbrev Truncated (r : ℕ) :=
  ObjectProperty.FullSubcategory fun a : SemiSimplexCategory => a.len ≤ r

end SemiSimplexCategory

namespace Geometry

namespace SimplicialComplex

variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  [DecidableEq E]

/-- The tuple `x` lists the vertices of an `n`-simplex of `X`, each of them once. -/
def IsOrderedFace
    (X : SimplicialComplex ℝ E) {n : ℕ} (x : Fin (n + 1) → E) : Prop :=
  x.Injective ∧ Finset.image x Finset.univ ∈ X.faces

/-- Coherent orientations of all `n`-simplices of `K`. The listings of the vertices of a simplex
fall into two classes under even permutations, and an orientation of the simplex declares one
class positive and the other negative. Coherence says that two `n`-simplices which share a face of
dimension `n - 1` induce opposite orientations on it: if `w` lists the shared face, then the
listings `p, w` and `q, w` of the two simplices have opposite signs.

Convention: tuples that list no `n`-simplex get the sign `0`; `K` is any simplicial complex, a generalisation: the standing hypothesis on `K` is dropped, as neither the signs nor the condition use it. On a singular combinatorial manifold with boundary an `(n - 1)`-simplex off the boundary is a face of exactly two `n`-simplices and one in the boundary of one, so this is the source's condition.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.60
See more: douglas-reutter-fusion-2-categories-4-manifolds p.60 -/
@[ext]
structure Orientation
    (K : SimplicialComplex ℝ E) (n : ℕ) where
  /-- The sign of a tuple of points. -/
  toFun :
    (Fin (n + 1) → E) → ℤ
  /-- A tuple that lists no `n`-simplex has sign zero. -/
  toFun_eq_zero (x : Fin (n + 1) → E) :
    ¬ K.IsOrderedFace x → toFun x = 0
  /-- A tuple that lists an `n`-simplex has sign `1` or `-1`. -/
  toFun_eq_one_or (x : Fin (n + 1) → E) :
    K.IsOrderedFace x → toFun x = 1 ∨ toFun x = -1
  /-- The sign of a permuted tuple is multiplied by the sign of the permutation. -/
  toFun_comp_perm (x : Fin (n + 1) → E) (ρ : Equiv.Perm (Fin (n + 1))) :
    toFun (x ∘ ρ) =
      (Equiv.Perm.sign ρ : ℤ) * toFun x
  /-- Two different `n`-simplices orient a shared face of dimension `n - 1` in opposite ways. -/
  opposite (p q : E) (w : Fin n → E) :
    p ≠ q → Finset.image w Finset.univ ∈ K.faces →
      K.IsOrderedFace (Fin.cons p w : Fin (n + 1) → E) →
        K.IsOrderedFace (Fin.cons q w : Fin (n + 1) → E) →
          toFun (Fin.cons p w : Fin (n + 1) → E) = -toFun (Fin.cons q w : Fin (n + 1) → E)

/-- The opposite orientation of the same complex, in which every sign is negated. It corresponds
to passing from an oriented manifold `M` to `M*`.

Convention: reversal is taken on combinatorial orientations of a simplicial complex, where the source takes it on smooth oriented manifolds.

See more: standard textbooks -/
def Orientation.reverse
    {X : SimplicialComplex ℝ E} {n : ℕ} (o : X.Orientation n) : X.Orientation n where
  toFun y := -o.toFun y
  toFun_eq_zero y hy := neg_eq_zero.mpr (o.toFun_eq_zero y hy)
  toFun_eq_one_or y hy :=
    (o.toFun_eq_one_or y hy).symm.imp
      (fun minus => neg_eq_iff_eq_neg.mpr minus) (fun plus => neg_inj.mpr plus)
  toFun_comp_perm y ρ :=
    (neg_inj.mpr (o.toFun_comp_perm y ρ)).trans (neg_mul_eq_mul_neg _ _)
  opposite p q w hpq hw hp hq := neg_inj.2 (o.opposite p q w hpq hw hp hq)

variable (X : SimplicialComplex ℝ E)

/-- The set of `d`-simplices of `X`, that is, of those faces of `X` that have `d + 1` vertices.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.63
See more: douglas-reutter-fusion-2-categories-4-manifolds p.63 -/
def Simplices (d : ℕ) : Type u :=
  Subtype fun t : Finset X.vertices =>
    t.map (Function.Embedding.subtype _) ∈ X.faces ∧ t.card = d + 1

variable [LinearOrder X.vertices]

/-- The face of the simplex `s` at the positions `e`. The vertices of `s` are listed in increasing
order, and the face is spanned by those whose position in the list is a value of `e`.

Convention: `K` is any simplicial complex with a linear order on its vertices, a generalisation: the standing hypothesis that `K` is a combinatorial manifold is dropped, as the construction does not use it.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.63
See more: douglas-reutter-fusion-2-categories-4-manifolds p.63 -/
def orderedFace {c d : ℕ} (e : Fin (c + 1) ↪o Fin (d + 1))
    (s : X.Simplices d) : X.Simplices c :=
  ⟨Finset.map (e.trans (s.1.orderEmbOfFin s.2.2)).toEmbedding Finset.univ, by
    refine ⟨X.down_closed s.2.1 (Finset.map_subset_map.mpr ?_)
      Finset.univ_nonempty.map.map, ?_⟩
    · intro y hy
      obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.orderEmbOfFin_mem s.1 s.2.2 (e p)
    · rw [Finset.card_map, Finset.card_fin]⟩

omit [DecidableEq E] in private theorem orderedFace_eq_self {d : ℕ} (s : X.Simplices d) :
    X.orderedFace (RelEmbedding.refl _) s = s :=
  Subtype.ext (by exact Finset.map_orderEmbOfFin_univ s.1 s.2.2)

omit [DecidableEq E] in private theorem orderedFace_of_trans {b c d : ℕ}
    (e : Fin (b + 1) ↪o Fin (c + 1)) (f : Fin (c + 1) ↪o Fin (d + 1)) (s : X.Simplices d) :
    X.orderedFace (e.trans f) s =
      X.orderedFace e (X.orderedFace f s) := by
  have reading : ∀ p : Fin (c + 1),
      (f.trans (s.1.orderEmbOfFin s.2.2)) p ∈ (X.orderedFace f s).1 :=
    fun p => Finset.mem_map_of_mem _ (Finset.mem_univ p)
  -- An increasing listing is unique, so the face at `f` is listed by reading `s` along `f`.
  have listing := Finset.orderEmbOfFin_unique' (X.orderedFace f s).2.2 reading
  apply Subtype.ext
  exact congrArg (fun l : Fin (c + 1) ↪o X.vertices =>
    Finset.map (e.trans l).toEmbedding Finset.univ) listing

/-- The semisimplicial set of a complex with ordered vertices. It sends `⦋d⦌ₛ` to the set of
`d`-simplices, and an arrow to the operation of taking the face at its values. -/
def semiSimplicialSet : SemiSimplexCategoryᵒᵖ ⥤ Type u where
  obj S := X.Simplices S.unop.len
  map φ := TypeCat.ofHom <| X.orderedFace <| SemiSimplexCategory.homEquiv φ.unop
  map_id _ := by
    ext s
    exact X.orderedFace_eq_self s
  map_comp φ ψ := by
    ext s
    simp only [SemiSimplexCategory.homEquiv_comp, unop_comp]
    exact X.orderedFace_of_trans _ _ s

/-- The restriction of the semisimplicial set of an ordered complex to the objects of dimension at
most `r`. For an ordered oriented combinatorial 4-manifold and `r = 2` it is the `K^o_(2)` of the
source.

Convention: `K` is any simplicial complex with a linear order on its vertices and `m` is any truncation level, a generalisation: the standing hypothesis that `K` is an oriented combinatorial 4-manifold is dropped, as the construction uses neither the orientation nor the manifold condition.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.63
See more: douglas-reutter-fusion-2-categories-4-manifolds p.63 -/
def truncatedSemiSimplicialSet (r : ℕ) : (SemiSimplexCategory.Truncated r)ᵒᵖ ⥤ Type u :=
  CategoryTheory.Functor.comp (ObjectProperty.ι _).op X.semiSimplicialSet

end SimplicialComplex

end Geometry
