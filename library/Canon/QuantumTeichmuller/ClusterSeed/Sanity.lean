import Canon.QuantumTeichmuller.ClusterSeed
import Canon.Lemmas.QuantumTeichmuller.ClusterSeed
import Canon.Lemmas.QuantumTeichmuller.InnerCoordinateChange
import Canon.Lemmas.QuantumTeichmuller.InnerGenerators
import Canon.Lemmas.FareySet.Annulus
import Canon.Lemmas.FareySet.ConvexPolygon
import Canon.Lemmas.QuantumTeichmuller.Polygon
import Canon.Lemmas.QuantumTorus.AntiInvolution
import Canon.Lemmas.QuantumGroup.QBinomialTheorem
import Canon.Lemmas.FareySet.FlipSquare
import Canon.Lemmas.FareySet.PuncturedMonogon
import Canon.Lemmas.FareySet.PuncturedDigon
import Canon.Lemmas.FareySet.Hexagon
import Canon.Lemmas.FareySet.FlipExistence
import Canon.Lemmas.FareySet.FareyTriangulation
import Canon.Lemmas.FareySet.PuncturedTorus
import Canon.Lemmas.Skein.QuantumTorusCentralGenerators
import Canon.Lemmas.FareySet.SurfaceBoundary
import Canon.Lemmas.Cluster.SeedMutation
import Canon.Surface.IdealTriangulation.ExchangeMatrix
import Canon.Lemmas.Surface.IdealTriangulation.SkewAdjacency
import Canon.Lemmas.FareySet.SurfaceLiftCorners
import Canon.FareySet.IdealTriangulation.Sanity
import Canon.FareySet.SignedAdjacency

/-!
# Tests for the cluster seed of an ideal triangulation

Tests for the notions of `Canon.QuantumTeichmuller.ClusterSeed`.

## Seeds

The examples are the pentagon cut by the two diagonals from one vertex, the example of Fock and
Goncharov, whose seed is of type `A₂`, and the once-punctured monogon, whose one face is
self-folded.  The self-folded faces are the faces around a puncture (`isSelfFoldedTriangle_iff`), so
that a surface without punctures has none.  In the pentagon the sides are the boundary edges, the
two diagonals, of indices `5` and `6`, are the inner edges, the entry of the exchange matrix for
them is `-1`, and their cluster coordinates satisfy `X 5 * X 6 = q ^ (-2) • (X 6 * X 5)`.  The
exchange matrix is antisymmetric, vanishes on the boundary edges, has its entries between `-2` and
`2`, and is mutated by a diagonal exchange; the exchange form is skew-symmetric, its values on the
basis weights are the entries of the exchange matrix, and it is the opposite of the edge form on
the inner edges; the cluster coordinates of the inner edges commute up to the powers of `q` given
by the exchange matrix, their powers are basis vectors of the quantum torus of the seed, their
ordered Laurent monomials are linearly independent, and they generate its skew field of fractions,
which is the fraction algebra of the Chekhov–Fock algebra on the inner edges with the inverse
parameter, and which carries the antiautomorphism of Fock and Goncharov that inverts `q` and
fixes the cluster coordinates (`exists_antiHom_apply_xGen`), the only one (`antiHom_ext_xGen`).
Over their ground ring `ℤ[q, q⁻¹]` the relations take the form in which they write them
(`laurent_smul_xGen_mul_xGen`) and the antiautomorphism exists and is unique
(`laurent_existsUnique_antiHom`).
On a disc the exchange matrix follows the rule of Fock and Goncharov for polygons
(`exchangeMatrix_of_subsingleton`, and `exchangeMatrix_of_isClockwise` for a convex polygon in the
plane); a diagonal exchange replaces the basis of the lattice of the
seed by the mutated basis (`exchangeForm_mutatedBasis`); and for generic `q` the centre of the
quantum torus of the seed is spanned by the basis vectors of the kernel of the exchange form
(`center_toSubmodule_of_orderOf_eq_zero`), while for `q ^ (2 * N) = 1` the `N`-th powers of the
cluster coordinates are central (`xGen_pow_mul_comm_of_pow_eq_one`), and in the pentagon only
then (`pentagon_xGen_pow_mul_comm_iff`); there, when `q ^ 2` is a primitive `N`-th root of
unity, `(X 5 + X 6) ^ N = X 5 ^ N + X 6 ^ N` (`pentagon_add_pow_xGen`).  A diagonal exchange off
the self-folded triangles acts on the cluster coordinates by the quantum mutation of Fock and
Goncharov (`exists_algEquiv_xGen_of_isFlip`, and `pentagon_exists_algEquiv_xGen` for the
pentagon).
The exchange matrix is the exchange matrix that Muller gives the ideal triangulation of the
glued surface, without the rows of the boundary edges (`exists_surface_exchangeMatrix`).

## Families of coordinate changes

* `existsUnique_isCoordinateChange`: the theorem of Chekhov–Fock and Liu; for the triangulations
  of every Farey set there is exactly one family of Chekhov–Fock coordinate changes, over every
  commutative domain and for every unit.  Its two halves are `exists_isCoordinateChange` and
  `isCoordinateChange_unique`.
* `apply_apply_of_isCoordinateChange`, `symm_eq_of_isCoordinateChange`: the coordinate changes
  in the two directions are inverse to each other.
* `apply_innerFractionGen_of_cornerCount_eq_zero` and its companions for the adjacency numbers
  `1`, `-1`, `2` and `-2`: the formula on a diagonal exchange, written out.
* `not_exists_algHom_of_factors_exchanged`: the relations decide which sides get the factor
  `1 + κ Y i`; the factors that a family of coordinate changes gives to two edges with
  adjacency numbers `1` and `-1` cannot be exchanged: the result is the value of no
  homomorphism of algebras, unless `κ ^ 4 = 1`.
* `not_isCoordinateChange_of_apply_eq`, `not_isCoordinateChange_trans`: a family that matches
  the generators of the exchanged edge is not a family of coordinate changes; for instance a
  family of coordinate changes preceded by the automorphisms that invert the generators.
* `eq_of_isCoordinateChange`, `eq_of_isCoordinateChange_reindex`: two families agree on every
  diagonal exchange and on every re-indexing.
* `apply_innerFractionGen_of_reindex`: the coordinate change back from a re-indexed
  triangulation.
* `exists_not_isCoordinateChange_of_isFlip_eq`: the clause on re-indexings does not follow from
  the others; on a surface with boundary a family of coordinate changes can be altered, with the
  help of the automorphism that inverts the generators
  (`exists_algEquiv_apply_innerFractionGen_eq_inv`), into a family that is the identity on each
  triangulation, compatible with composition and unchanged on the diagonal exchanges, and that
  is not a family of coordinate changes.

## The square of a diagonal exchange

Bonahon and Liu list the formulas of a diagonal exchange by the sides of its square; the notion
reads them on the adjacency numbers and the corners, which are read on the square `v₁ v₂ v₃ v₄`
with diagonal `v₂ v₄` by `adjacency_cornerCount_of_isLiftedSquare`.

* `apply_innerFractionGen_of_not_side`: the generator of an edge that is not a side of the
  square is matched.
* `apply_innerFractionGen_of_side_before`, `apply_innerFractionGen_of_side_after`: the embedded
  case; the side `v₂ v₃` gets the factor `1 + κ Y i` and the side `v₁ v₂` the inverse of the
  factor `1 + κ (Y i)⁻¹`.
* `apply_innerFractionGen_of_opposite_sides_before`,
  `apply_innerFractionGen_of_opposite_sides_after`: an edge that is two opposite sides of the
  square gets the two factors `1 + κ Y i` and `1 + κ ^ 3 Y i`, or the inverses of the two
  factors `1 + κ (Y i)⁻¹` and `1 + κ ^ 3 (Y i)⁻¹`.
* `apply_innerFractionGen_of_adjacent_sides`: an edge that is two adjacent sides of the square,
  so that a triangle is self-folded before or after the exchange, gets the factor `Y i`.
* `apply_innerFractionGen_of_isLiftedSquare`: when no two adjacent sides of the square are
  lifts of one edge, the product of factors is the value for every edge with `σ h i ≥ 0`, as in
  the statement on the inner edges of a marked surface.

## The hexagon

In the hexagon cut by the three diagonals from one vertex, the exchange of the middle diagonal
is embedded and two sides of its square are inner edges, one on either side of the diagonal,
with adjacency numbers `1` and `-1`:
`exists_isFlip_apply_innerFractionGen_of_adjacency_eq_one_neg_one` gives the values of every
family of coordinate changes on their generators.

## The once-punctured digon and the sphere with three punctures

Diagonal exchanges with a self-folded triangle.  On the once-punctured digon cut by the two arcs
from the marked points to the puncture (`digon_isInnerEdge_iff`), the square around one arc has
the other arc as two adjacent sides, the adjacency number of the two arcs is `0`, and every
family of coordinate changes multiplies the generator of the other arc by the generator of the
exchanged one: `exists_isFlip_apply_innerFractionGen_eq_mul`.  On the sphere with three
punctures all three edges are inner, all adjacency numbers vanish, and a diagonal exchange
multiplies the generators of the two other edges by the generator of the exchanged one:
`exists_isFlip_apply_innerFractionGen_eq_mul_of_adjacency_eq_zero`.

## The annulus

On the annulus with one marked point on each boundary circle the two inner edges have adjacency
number `2`: `annulus_isInnerEdge_iff`, `annulus_exchangeMatrix`,
`annulus_apply_innerFractionGen`, the coordinate change with the two factors `1 + κ Y` and
`1 + κ ^ 3 Y`, and `annulus_apply_innerFractionGen_symm`, the exchange back, with the inverses
of two factors; `annulus_exists_not_isCoordinateChange`, a family that is not one of coordinate
changes.  The same facts are said again without the names of the example, as the existence of
a Farey set and of triangulations with these properties: `exists_isFlip_adjacency_eq_two`,
`exists_isFlip_apply_innerFractionGen`,
`exists_isFlip_apply_innerFractionGen_of_adjacency_eq_neg_two`,
`exists_not_isCoordinateChange`, `exists_apply_innerFractionGen_reindex`, the value of the
coordinate change on the re-indexing that exchanges the indices of the two inner edges, and
`exists_existsUnique_isCoordinateChange`, the uniqueness of the family on this surface.

## The torus with one puncture

The example of Fock and Goncharov and Case 4 of Bonahon and Liu.  The Farey triangulation under
the commutator subgroup of the modular group is the torus with one puncture cut into two
triangles by three edges: one puncture, three inner edges and no self-folded face
(`puncturedTorus_not_isSelfFoldedTriangle`).  Both faces have their sides in the same cyclic
order, and the exchange matrix is the matrix (45) of Fock and Goncharov, with the entries `2`
and `-2` (`puncturedTorus_exchangeMatrix`); a diagonal exchange in any edge changes its sign
(`puncturedTorus_exchangeMatrix_of_isFlip`, `exists_isFlip_puncturedTorus_exchangeMatrix`); the
cluster coordinates satisfy `X i * X (i + 1) = q ^ 4 • (X (i + 1) * X i)`
(`puncturedTorus_xGen_mul_xGen`), and the basis vector of the weight `1` on every edge, the
Casimir of the puncture, is central (`puncturedTorus_toFractionField_e_mul_comm`); every family
of coordinate changes takes the values of Case 4 on a diagonal exchange
(`puncturedTorus_apply_innerFractionGen`, `puncturedTorus_apply_innerFractionGen_zero`).

## Self-folded triangles and the square of a diagonal exchange

* `forall_isSelfFoldedTriangle_iff_of_isFlip`: the exchanged edge is a side of no self-folded
  triangle, before and after the exchange, exactly when no two adjacent sides of the square are
  lifts of one edge.
* `annulus_not_isSelfFoldedTriangle`: the triangulations of the annulus, a surface without
  punctures, have no self-folded triangle.
* `exchangeMatrix_of_isSelfFoldedTriangle`: at a self-folded triangle the folded edge has one
  corner with itself and one with the loop on either side, the two corners between the folded
  edge and the loop cancel, and the row of the folded edge in the exchange matrix vanishes; the
  element of the group that turns around the puncture is given by `label_eq_iff_exists_smul`.
* `exists_isSelfFoldedTriangle_exchangeMatrix`: the once-punctured digon after a diagonal
  exchange, a self-folded triangle whose folded edge and loop are both inner edges.
-/

namespace FareySet

namespace ClusterSeedSanity

open IdealTriangulation

section Seed

open Polygon Skein.QuantumTorus

variable {X : Type*} [TopologicalSpace X] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → X} {cusp : C → Filter E} {ι : Type*}

/-- The triangulation `T` of the pentagon with the vertices `0`, …, `4` is the fan from the
vertex `0`: the side from `k` to `k + 1` has index `k`, and the diagonals from `0` to `2` and
from `0` to `3` have the indices `5` and `6`. -/
def IsFan (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) : Prop :=
  T.label s(0, 1) = some 0 ∧ T.label s(1, 2) = some 1 ∧ T.label s(2, 3) = some 2 ∧
    T.label s(3, 4) = some 3 ∧ T.label s(4, 0) = some 4 ∧ T.label s(0, 2) = some 5 ∧
    T.label s(0, 3) = some 6

/-- For the trivial group, two pairs of cusps with the same index are equal. -/
theorem eq_of_label_eq_some [Subsingleton G] (T : IdealTriangulation G p cusp ι) {s t : Sym2 C}
    {i : ι}
    (hs : T.label s = some i) (ht : T.label t = some i) : s = t := by
  obtain ⟨g, hg⟩ := T.exists_smul_eq s t i hs ht
  have h1 : g = 1 := Subsingleton.elim _ _
  subst h1
  rw [← hg]
  induction s using Sym2.ind with
  | _ a b => simp

/-- For the trivial group, two edges have at most one corner in a given order. -/
theorem cornerSet_subsingleton [Subsingleton G] (T : IdealTriangulation G p cusp ι) (i j : ι) :
    (T.cornerSet i j).Subsingleton := by
  rintro ⟨v, x, y⟩ ⟨h1, h2, h3, -⟩ ⟨v', x', y'⟩ ⟨h1', h2', h3', -⟩
  dsimp only at h1 h2 h3 h1' h2' h3'
  have e1 := eq_of_label_eq_some T h2 h2'
  have e2 := eq_of_label_eq_some T h3 h3'
  rcases Sym2.eq_iff.mp e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases Sym2.eq_iff.mp e2 with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · rfl
    · exact absurd h1' sbtw_irrefl_left_right
  · rcases Sym2.eq_iff.mp e2 with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
    · exact absurd h1' sbtw_irrefl_left
    · exact absurd h1' sbtw_irrefl_right

/-- For the trivial group, two edges with a corner in one order have none in the other. -/
theorem cornerSet_eq_empty [Subsingleton G] (T : IdealTriangulation G p cusp ι) {i j : ι}
    (h : (T.cornerSet j i).Nonempty) : T.cornerSet i j = ∅ := by
  obtain ⟨⟨v, x, y⟩, h1, h2, h3, -⟩ := h
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨v', x', y'⟩ ⟨h1', h2', h3', -⟩
  dsimp only at h1 h2 h3 h1' h2' h3'
  have e1 := eq_of_label_eq_some T h2 h3'
  have e2 := eq_of_label_eq_some T h3 h2'
  rcases Sym2.eq_iff.mp e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases Sym2.eq_iff.mp e2 with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact sbtw_asymm h1 h1'.cyclic_left
    · exact absurd h1' sbtw_irrefl_left
  · rcases Sym2.eq_iff.mp e2 with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
    · exact absurd h1' sbtw_irrefl_left_right
    · exact absurd h1' sbtw_irrefl_right

open scoped Classical in
/-- For the trivial group, the number of corners of two edges in a given order is `1` or `0`. -/
theorem cornerCount_of_subsingleton [Subsingleton G] (T : IdealTriangulation G p cusp ι) (i j : ι) :
    T.cornerCount i j = if (T.cornerSet i j).Nonempty then 1 else 0 := by
  unfold cornerCount
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    rw [(cornerSet_subsingleton T i j).eq_singleton_of_mem hp, Set.image_singleton,
      Set.ncard_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Set.image_empty, Set.ncard_empty]

/-- The fan from the vertex `0` is the only triangulation of the pentagon with its indices. -/
theorem eq_pentagon_of_isFan
    {T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)}
    (hT : IsFan T) : T = pentagon 0 true := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hT
  have hsub : ∀ x y : Fin 5, ∀ i : Fin 7, pentagonLabel 0 true x y = some i →
      T.label s(x, y) = some i := by
    have hl : ∀ x y : Fin 5, ∀ i : Fin 7, pentagonLabel 0 true x y = some i →
        (x, y, i) ∈ [((0 : Fin 5), (1 : Fin 5), (0 : Fin 7)), (1, 0, 0), (1, 2, 1), (2, 1, 1),
          (2, 3, 2), (3, 2, 2), (3, 4, 3), (4, 3, 3), (4, 0, 4), (0, 4, 4), (0, 2, 5), (2, 0, 5),
          (0, 3, 6), (3, 0, 6)] := by
      decide
    intro x y i h
    have hm := hl x y i h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h0
    · rw [Sym2.eq_swap]; exact h0
    · exact h1
    · rw [Sym2.eq_swap]; exact h1
    · exact h2
    · rw [Sym2.eq_swap]; exact h2
    · exact h3
    · rw [Sym2.eq_swap]; exact h3
    · exact h4
    · rw [Sym2.eq_swap]; exact h4
    · exact h5
    · rw [Sym2.eq_swap]; exact h5
    · exact h6
    · rw [Sym2.eq_swap]; exact h6
  refine ext_label (funext fun s => ?_)
  induction s using Sym2.ind with
  | _ x y =>
    rw [pentagon_label]
    cases hp : pentagonLabel 0 true x y with
    | some i => exact hsub x y i hp
    | none =>
      cases hl : T.label s(x, y) with
      | none => rfl
      | some i =>
        exfalso
        obtain ⟨t, hab⟩ := (pentagon 0 true).exists_label_eq i
        induction t using Sym2.ind with
        | _ a b =>
          rw [pentagon_label] at hab
          have h' := hsub a b i hab
          have e := eq_of_label_eq_some T hl h'
          have hs : ∀ a b : Fin 5, pentagonLabel 0 true b a = pentagonLabel 0 true a b := by
            decide
          rcases Sym2.eq_iff.mp e with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · rw [e1, e2, hab] at hp
            cases hp
          · rw [e1, e2, hs, hab] at hp
            cases hp


/-! ### Self-folded triangles -/

/-- Example.  A face around a puncture is self-folded: if the element `g` of the group fixes the
cusp `v`, and the cusps `a`, `g • a`, `v` span a face, then the two sides of this face that end
at `v` are lifts of one edge, and the face is a self-folded triangle. -/
theorem isSelfFoldedTriangle_of_smul_eq (T : IdealTriangulation G p cusp ι) {a v : C} {g : G}
    (hv : g • v = v) (h : sbtw a (g • a) v) (he : T.IsEdge s(a, g • a))
    (hva : T.IsEdge s(v, a)) :
    T.label s(g • a, v) = T.label s(v, a) ∧ T.IsSelfFoldedTriangle a (g • a) v := by
  have hgl : T.label s(g • a, v) = T.label s(v, a) := by
    have h1 := T.label_smul g s(a, v)
    rw [Sym2.map_mk, hv] at h1
    rw [h1, Sym2.eq_swap]
  have e1 : T.IsEdge s(g • a, v) := by
    unfold IsEdge
    rw [hgl]
    exact hva
  exact ⟨hgl, h, he, e1, hva, Or.inr (Or.inl hgl)⟩

/-- Property.  Two consecutive sides of a face are lifts of one edge exactly when some element
of the group fixes their common vertex and carries the other end of the first side to the other
end of the second. -/
theorem label_eq_iff_exists_smul (T : IdealTriangulation G p cusp ι) {x y z : C} (hxyz : sbtw x y z)
    (hxy : T.IsEdge s(x, y)) (hyz : T.IsEdge s(y, z)) (hzx : T.IsEdge s(z, x)) :
    T.label s(x, y) = T.label s(y, z) ↔ ∃ g : G, g • y = y ∧ g • x = z := by
  have := T.isFareyAction
  constructor
  · intro hlab
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hxy
    obtain ⟨g, hg⟩ := T.exists_smul_eq s(x, y) s(y, z) j hj (hlab ▸ hj)
    rw [Sym2.map_mk, Sym2.eq_iff] at hg
    rcases hg with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exfalso
      have hs : sbtw y z (g • z) := by
        have h1 := (sbtw_smul_iff g).mpr hxyz
        rwa [e1, e2] at h1
      have hE1 : T.IsEdge s(z, g • z) := by
        have h1 := (T.isEdge_smul_iff g).mpr hyz
        rwa [e2] at h1
      have hE2 : T.IsEdge s(g • z, y) := by
        have h1 := (T.isEdge_smul_iff g).mpr hzx
        rwa [e1] at h1
      have hd : x = g • z :=
        T.face_unique (sbtw_cyclic_right hxyz) (sbtw_cyclic_left hs) hzx hxy hE1 hE2
      have hne : x ≠ y := fun e => sbtw_irrefl_left (e ▸ hxyz)
      have hx : g ^ 3 • x = x := by
        rw [pow_succ, pow_two, mul_smul, mul_smul, e1, e2, ← hd]
      have hy : g ^ 3 • y = y := by
        rw [pow_succ, pow_two, mul_smul, mul_smul, e2, ← hd, e1]
      have h3 : g ^ 3 = 1 := T.eq_one_of_smul_eq (g ^ 3) x y hne hx hy
      have h1 : g = 1 := T.eq_one_of_pow_eq_one g 3 (by norm_num) h3
      rw [h1, one_smul] at e1
      exact hne e1
    · exact ⟨g, e2, e1⟩
  · rintro ⟨g, hy, hx⟩
    have h1 := T.label_smul g s(x, y)
    rw [Sym2.map_mk, hy, hx] at h1
    rw [← h1, Sym2.eq_swap]

/-- Property.  The self-folded triangles are the faces around a puncture.  A face is self-folded
exactly when some element of the group fixes one of its three vertices and carries the vertex
before it, counterclockwise, to the vertex after it. -/
theorem isSelfFoldedTriangle_iff (T : IdealTriangulation G p cusp ι) (a b c : C) :
    T.IsSelfFoldedTriangle a b c ↔ sbtw a b c ∧ T.IsEdge s(a, b) ∧ T.IsEdge s(b, c) ∧
      T.IsEdge s(c, a) ∧ ((∃ g : G, g • b = b ∧ g • a = c) ∨ (∃ g : G, g • c = c ∧ g • b = a) ∨
        ∃ g : G, g • a = a ∧ g • c = b) := by
  have k1 := fun h : sbtw a b c => label_eq_iff_exists_smul T h
  have k2 := fun h : sbtw a b c => label_eq_iff_exists_smul T (sbtw_cyclic_left h)
  have k3 := fun h : sbtw a b c => label_eq_iff_exists_smul T (sbtw_cyclic_right h)
  constructor
  · rintro ⟨h, hab, hbc, hca, hl⟩
    exact ⟨h, hab, hbc, hca, hl.imp (k1 h hab hbc hca).mp
      (Or.imp (k2 h hbc hca hab).mp (k3 h hca hab hbc).mp)⟩
  · rintro ⟨h, hab, hbc, hca, hl⟩
    exact ⟨h, hab, hbc, hca, hl.imp (k1 h hab hbc hca).mpr
      (Or.imp (k2 h hbc hca hab).mpr (k3 h hca hab hbc).mpr)⟩

/-- Property.  The three vertices of a self-folded triangle may be named from any of them, in
the counterclockwise order. -/
theorem isSelfFoldedTriangle_rotate (T : IdealTriangulation G p cusp ι) (a b c : C) :
    T.IsSelfFoldedTriangle a b c ↔ T.IsSelfFoldedTriangle b c a := by
  unfold IsSelfFoldedTriangle
  exact ⟨fun ⟨h, hab, hbc, hca, hl⟩ => ⟨sbtw_cyclic_left h, hbc, hca, hab, by tauto⟩,
    fun ⟨h, hbc, hca, hab, hl⟩ => ⟨sbtw_cyclic_right h, hab, hbc, hca, by tauto⟩⟩

/-- Property.  The vertices of a self-folded triangle are not named in the clockwise order. -/
theorem not_isSelfFoldedTriangle_swap (T : IdealTriangulation G p cusp ι) {a b c : C}
    (h : T.IsSelfFoldedTriangle a b c) : ¬ T.IsSelfFoldedTriangle b a c :=
  fun h' => sbtw_asymm h.1 (sbtw_cyclic_right h'.1)

/-- Property.  The group permutes the self-folded triangles. -/
theorem isSelfFoldedTriangle_smul_iff (T : IdealTriangulation G p cusp ι) (g : G) (a b c : C) :
    T.IsSelfFoldedTriangle (g • a) (g • b) (g • c) ↔ T.IsSelfFoldedTriangle a b c := by
  have := T.isFareyAction
  have hl : ∀ x y : C, T.label s(g • x, g • y) = T.label s(x, y) := fun x y =>
    T.label_smul g s(x, y)
  unfold IsSelfFoldedTriangle
  rw [sbtw_smul_iff, T.isEdge_smul_iff, T.isEdge_smul_iff, T.isEdge_smul_iff, hl, hl, hl]

/-- Property.  Re-indexing the edges does not change the self-folded triangles. -/
theorem isSelfFoldedTriangle_reindex_iff (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (a b c : C) : (T.reindex α).IsSelfFoldedTriangle a b c ↔ T.IsSelfFoldedTriangle a b c := by
  have hl : ∀ s t : Sym2 C, (T.reindex α).label s = (T.reindex α).label t ↔
      T.label s = T.label t := fun s t =>
    (Option.map_injective α.symm.injective).eq_iff
  have hE : ∀ s : Sym2 C, (T.reindex α).IsEdge s ↔ T.IsEdge s := fun s =>
    isEdge_reindex_iff T α s
  unfold IsSelfFoldedTriangle
  simp only [hl, hE]

/-- Non-example.  On a surface without punctures, where no element of the group other than the
identity fixes a cusp, no triangle is self-folded. -/
theorem not_isSelfFoldedTriangle_of_forall_smul_eq (T : IdealTriangulation G p cusp ι)
    (hG : ∀ (g : G) (v : C), g • v = v → g = 1) (a b c : C) :
    ¬ T.IsSelfFoldedTriangle a b c := by
  rw [isSelfFoldedTriangle_iff]
  rintro ⟨h, -, -, -, ⟨g, hg, e⟩ | ⟨g, hg, e⟩ | ⟨g, hg, e⟩⟩
  · rw [hG g b hg, one_smul] at e
    rw [e] at h
    exact sbtw_irrefl_left_right h
  · rw [hG g c hg, one_smul] at e
    rw [e] at h
    exact sbtw_irrefl_left h
  · rw [hG g a hg, one_smul] at e
    rw [e] at h
    exact sbtw_irrefl_right h

/-- Non-example.  No triangle of a triangulation of the pentagon, where the group is trivial, is
self-folded. -/
theorem pentagon_not_isSelfFoldedTriangle
    (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7))
    (a b c : Fin 5) : ¬ T.IsSelfFoldedTriangle a b c :=
  not_isSelfFoldedTriangle_of_forall_smul_eq T (fun g _ _ => Subsingleton.elim g 1) a b c

/-- Non-example.  In the fan triangulation of the pentagon the vertices `0`, `1`, `2` span a
face, with sides of the indices `0`, `1` and `5`, and this face is not self-folded. -/
theorem pentagon_face_not_isSelfFoldedTriangle
    (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (hT : IsFan T) :
    sbtw (0 : Fin 5) 1 2 ∧ T.IsEdge s(0, 1) ∧ T.IsEdge s(1, 2) ∧ T.IsEdge s(2, 0) ∧
      ¬ T.IsSelfFoldedTriangle 0 1 2 := by
  obtain ⟨h0, h1, -, -, -, h5, -⟩ := hT
  have h5' : T.label s(2, 0) = some 5 := by rw [Sym2.eq_swap, h5]
  refine ⟨Fin.sbtw_iff.mpr (by decide), ?_, ?_, ?_, pentagon_not_isSelfFoldedTriangle T 0 1 2⟩
  · unfold IsEdge
    rw [h0]
    rfl
  · unfold IsEdge
    rw [h1]
    rfl
  · unfold IsEdge
    rw [h5']
    rfl

/-- Example.  The once-punctured monogon: the cusps are the lifts `vertex 1 n` of the marked
point and the lift `puncture 1` of the puncture, and the infinite cyclic group acts by
translations.  In a triangulation whose boundary circle has index `0` and whose arc from the
marked point to the puncture has index `1`, the face is folded along the arc: the two sides at
the puncture of the face spanned by `vertex 1 0`, `vertex 1 1` and `puncture 1` are lifts of the
arc, and the face is a self-folded triangle. -/
theorem monogon_isSelfFoldedTriangle
    (T : ModelTriangulation (Multiplicative ℤ) (PuncturedPolygon.Cusp 1) (Fin 2))
    (h0 : T.label s(PuncturedPolygon.vertex 1 0, PuncturedPolygon.vertex 1 1) = some 0)
    (h1 : T.label s(PuncturedPolygon.vertex 1 0, PuncturedPolygon.puncture 1) = some 1) :
    T.label s(PuncturedPolygon.vertex 1 1, PuncturedPolygon.puncture 1) = some 1 ∧
      T.IsSelfFoldedTriangle (PuncturedPolygon.vertex 1 0) (PuncturedPolygon.vertex 1 1)
        (PuncturedPolygon.puncture 1) := by
  have hs : sbtw (PuncturedPolygon.vertex 1 0)
      ((Multiplicative.ofAdd (1 : ℤ)) • PuncturedPolygon.vertex 1 0)
      (PuncturedPolygon.puncture 1) := by
    rw [PuncturedPolygon.sbtw_iff]
    exact Or.inl ⟨PuncturedPolygon.vertex_lt_vertex.2 (by decide),
      PuncturedPolygon.vertex_lt_puncture _⟩
  have he : T.IsEdge s(PuncturedPolygon.vertex 1 0,
      (Multiplicative.ofAdd (1 : ℤ)) • PuncturedPolygon.vertex 1 0) := by
    unfold IsEdge
    exact (congrArg Option.isSome h0).trans rfl
  have h1' : T.label s(PuncturedPolygon.puncture 1, PuncturedPolygon.vertex 1 0) = some 1 := by
    rw [Sym2.eq_swap, h1]
  have hpa : T.IsEdge s(PuncturedPolygon.puncture 1, PuncturedPolygon.vertex 1 0) := by
    unfold IsEdge
    rw [h1']
    rfl
  obtain ⟨k1, k2⟩ := isSelfFoldedTriangle_of_smul_eq T
    (PuncturedPolygon.smul_puncture 1 (Multiplicative.ofAdd (1 : ℤ))) hs he hpa
  exact ⟨k1.trans h1', k2⟩

/-- Example.  The once-punctured monogon has such a triangulation. -/
theorem exists_monogon_isSelfFoldedTriangle :
    ∃ T : ModelTriangulation (Multiplicative ℤ) (PuncturedPolygon.Cusp 1) (Fin 2),
      T.label s(PuncturedPolygon.vertex 1 0, PuncturedPolygon.vertex 1 1) = some 0 ∧
      T.label s(PuncturedPolygon.vertex 1 0, PuncturedPolygon.puncture 1) = some 1 ∧
      T.IsSelfFoldedTriangle (PuncturedPolygon.vertex 1 0) (PuncturedPolygon.vertex 1 1)
        (PuncturedPolygon.puncture 1) :=
  ⟨PuncturedPolygon.monogon, rfl, rfl,
    (monogon_isSelfFoldedTriangle PuncturedPolygon.monogon rfl rfl).2⟩

/-- Non-example.  The folded side of a self-folded triangle cannot be flipped: if the sides `ab`
and `bc` of a self-folded triangle are lifts of the edge `f`, no triangulation is the flip of
`T` at `f`.  The square cut by the lift `ba` of `f` has the side `bc`, a lift of `f` again. -/
theorem not_isFlip_of_isSelfFoldedTriangle (T T' : IdealTriangulation G p cusp ι) {a b c : C}
    {f : ι} (h : T.IsSelfFoldedTriangle a b c) (hab : T.label s(a, b) = some f)
    (hbc : T.label s(b, c) = some f) : ¬ T.IsFlip T' f := by
  have := T.isFareyAction
  intro hf
  obtain ⟨hs, -, ebc, eca, -⟩ := h
  have li : T.label s(b, a) = some f := by rw [Sym2.eq_swap]; exact hab
  obtain ⟨v₁, v₃, hq, -, -⟩ := hf.exists_isLiftedSquare li
  have h3 : v₃ = c :=
    T.face_unique hq.sbtw_faces.1 hs.cyclic_left hq.2.2.2.1 hq.2.2.2.2.1 ebc eca
  subst h3
  exact (hf.label_side_ne hq li).2.1 hbc

/-- Non-example.  In the once-punctured monogon the face, named from the end `vertex 1 1` of the
boundary circle, is a self-folded triangle whose first two sides are lifts of the arc from the
marked point to the puncture, and this arc, the folded side of the face, cannot be flipped. -/
theorem monogon_not_isFlip
    (T T' : ModelTriangulation (Multiplicative ℤ) (PuncturedPolygon.Cusp 1) (Fin 2))
    (h0 : T.label s(PuncturedPolygon.vertex 1 0, PuncturedPolygon.vertex 1 1) = some 0)
    (h1 : T.label s(PuncturedPolygon.vertex 1 0, PuncturedPolygon.puncture 1) = some 1) :
    T.IsSelfFoldedTriangle (PuncturedPolygon.vertex 1 1) (PuncturedPolygon.puncture 1)
        (PuncturedPolygon.vertex 1 0) ∧ ¬ T.IsFlip T' 1 := by
  obtain ⟨k1, k2⟩ := monogon_isSelfFoldedTriangle T h0 h1
  have k3 := (isSelfFoldedTriangle_rotate T _ _ _).mp k2
  refine ⟨k3, not_isFlip_of_isSelfFoldedTriangle T T' k3 k1 ?_⟩
  rw [Sym2.eq_swap]
  exact h1

/-! ### The exchange matrix -/

/-- Property.  The rows of the boundary edges of the exchange matrix vanish. -/
theorem exchangeMatrix_of_not_isInnerEdge_left (T : IdealTriangulation G p cusp ι) {i : ι}
    (hi : ¬ T.IsInnerEdge i) (j : ι) : T.exchangeMatrix i j = 0 := by
  classical
  simp only [exchangeMatrix, Matrix.of_apply]
  exact if_neg fun h => hi h.1

/-- Property.  The columns of the boundary edges of the exchange matrix vanish. -/
theorem exchangeMatrix_of_not_isInnerEdge_right (T : IdealTriangulation G p cusp ι) (i : ι) {j : ι}
    (hj : ¬ T.IsInnerEdge j) : T.exchangeMatrix i j = 0 := by
  classical
  simp only [exchangeMatrix, Matrix.of_apply]
  exact if_neg fun h => hj h.2

/-- Property.  For two inner edges the entry of the exchange matrix counts the corners clockwise:
the number of corners in which `j` comes first counterclockwise and `i` second, minus the number
of those in which `i` comes first and `j` second. -/
theorem exchangeMatrix_eq_cornerCount_sub (T : IdealTriangulation G p cusp ι) {i j : ι}
    (hi : T.IsInnerEdge i) (hj : T.IsInnerEdge j) :
    T.exchangeMatrix i j = (T.cornerCount j i : ℤ) - (T.cornerCount i j : ℤ) := by
  classical
  simp only [exchangeMatrix, Matrix.of_apply]
  rw [if_pos ⟨hi, hj⟩, adjacency]
  ring

/-- Property.  The exchange matrix is antisymmetric. -/
theorem exchangeMatrix_antisymm (T : IdealTriangulation G p cusp ι) (i j : ι) :
    T.exchangeMatrix i j = -T.exchangeMatrix j i :=
  haveI := T.isFareyAction
  T.exchangeMatrix_antisymm i j

/-- Property.  The entries of the exchange matrix are `0`, `1`, `-1`, `2` or `-2`: they lie
between `-2` and `2`. -/
theorem exchangeMatrix_bounds (T : IdealTriangulation G p cusp ι) (i j : ι) :
    -2 ≤ T.exchangeMatrix i j ∧ T.exchangeMatrix i j ≤ 2 := by
  classical
  have := T.isFareyAction
  have h := T.adjacency_bounds i j
  simp only [exchangeMatrix, Matrix.of_apply]
  split_ifs <;> omega

/-- Value.  The exchange matrix at a self-folded triangle.  If the sides `ab` and `bc` of a
self-folded triangle are lifts of the edge `f`, the folded edge, and the side `ca` is a lift of
the edge `l`, the loop, then `f` is the first side of two corners, one with `f` itself and one
with `l`, and the second side of two corners, one with `f` and one with `l`: the two corners
between the folded edge and the loop cancel, and the row of the folded edge in the exchange
matrix vanishes. -/
theorem exchangeMatrix_of_isSelfFoldedTriangle [DecidableEq ι] (T : IdealTriangulation G p cusp ι)
    {a b c : C} {f l : ι} (h : T.IsSelfFoldedTriangle a b c) (hab : T.label s(a, b) = some f)
    (hbc : T.label s(b, c) = some f) (hca : T.label s(c, a) = some l) (j : ι) :
    T.cornerCount f j = (if j = f then 1 else 0) + (if j = l then 1 else 0) ∧
      T.cornerCount j f = (if j = f then 1 else 0) + (if j = l then 1 else 0) ∧
      T.exchangeMatrix f j = 0 := by
  classical
  have := T.isFareyAction
  obtain ⟨hs, eab, ebc, eca, -⟩ := h
  obtain ⟨g, hgb, hga⟩ :=
    (label_eq_iff_exists_smul T hs eab ebc eca).mp (hab.trans hbc.symm)
  -- the square around the lift `ab` of the folded edge: its two faces are the triangle and its
  -- translate by `g⁻¹`
  have hgb' : g⁻¹ • b = b := inv_smul_eq_iff.mpr hgb.symm
  have hgc' : g⁻¹ • c = a := inv_smul_eq_iff.mpr hga.symm
  have hs' : sbtw (g⁻¹ • a) b a := by
    have h1 := (sbtw_smul_iff g⁻¹).mpr hs
    rwa [hgb', hgc'] at h1
  have l1 : T.label s(g⁻¹ • a, b) = some f := by
    have h1 := T.label_smul_mk g⁻¹ a b
    rwa [hgb', hab] at h1
  have l4 : T.label s(a, g⁻¹ • a) = some l := by
    have h1 := T.label_smul_mk g⁻¹ c a
    rwa [hgc', hca] at h1
  have li : T.label s(b, a) = some f := by rw [Sym2.eq_swap]; exact hab
  have hq : T.IsLiftedSquare (g⁻¹ • a) b c a := by
    refine ⟨?_, ?_, T.isEdge_of_label_eq_some l1, ebc, eca, T.isEdge_of_label_eq_some l4,
      T.isEdge_of_label_eq_some li⟩
    · exact (sbtw_trans_right hs.cyclic_left hs'.cyclic_left).cyclic_right
    · obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw b
      have b1 := hbot a
      have b2 := hbot c
      have b3 := hbot (g⁻¹ • a)
      simp only [hL] at *
      grind
  have hR := hq.cornerCount_right li hbc l4 j
  have hL := hq.cornerCount_left li l1 hca j
  refine ⟨hL, hR, ?_⟩
  simp only [exchangeMatrix, Matrix.of_apply]
  split_ifs
  · rw [adjacency, hR, hL, sub_self, neg_zero]
  · rfl

/-- Property.  Re-indexing the edges re-indexes the exchange matrix. -/
theorem exchangeMatrix_reindex (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (i j : ι) :
    (T.reindex α).exchangeMatrix i j = T.exchangeMatrix (α i) (α j) := by
  classical
  simp only [exchangeMatrix, Matrix.of_apply, isInnerEdge_reindex_iff, adjacency_reindex]

/-- Value.  The exchange matrix of the fan triangulation of the pentagon: the entry of the
diagonals `5` and `6` is `-1`, because `6` comes before `5` clockwise at their common vertex;
the opposite entry is `1`; all the other entries vanish.  This is a seed of type `A₂`. -/
theorem pentagon_exchangeMatrix
    (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (hT : IsFan T)
    (i j : Fin 7) :
    T.exchangeMatrix i j = if i = 5 ∧ j = 6 then -1 else if i = 6 ∧ j = 5 then 1 else 0 := by
  classical
  rw [eq_pentagon_of_isFan hT]
  simp only [exchangeMatrix, Matrix.of_apply]
  have hin : ∀ k : Fin 7, (pentagon 0 true).IsInnerEdge k ↔ k = 5 ∨ k = 6 :=
    pentagon_forall_exists_sbtw_iff
  simp only [hin, pentagon_adjacency]
  revert i j
  decide

/-- Example.  The pentagon has a fan triangulation, and the entry of its exchange matrix for
the two diagonals is `-1`. -/
theorem exists_isFan_exchangeMatrix :
    ∃ T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7),
      IsFan T ∧ T.exchangeMatrix 5 6 = -1 := by
  have hT : IsFan (pentagon 0 true) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨pentagon 0 true, hT, (pentagon_exchangeMatrix _ hT 5 6).trans (by decide)⟩

/-- Link.  The rule of Fock and Goncharov for a polygon.  For the trivial group, that is, on a
disc with marked points on its boundary, the entry of the exchange matrix at two inner edges `i`
and `j` is `1` exactly when `i` comes right before `j` clockwise at a common end, the two being
sides of one face; it is `-1` exactly when `i` comes right after `j`; and it is `0` otherwise. -/
theorem exchangeMatrix_of_subsingleton [Subsingleton G] (T : IdealTriangulation G p cusp ι)
    {i j : ι}
    (hi : T.IsInnerEdge i) (hj : T.IsInnerEdge j) :
    (T.exchangeMatrix i j = 1 ↔ ∃ v x y : C, sbtw v x y ∧ T.label s(v, x) = some j ∧
        T.label s(v, y) = some i ∧ T.IsEdge s(x, y)) ∧
      (T.exchangeMatrix i j = -1 ↔ ∃ v x y : C, sbtw v x y ∧ T.label s(v, x) = some i ∧
        T.label s(v, y) = some j ∧ T.IsEdge s(x, y)) ∧
      (T.exchangeMatrix i j = 0 ∨ T.exchangeMatrix i j = 1 ∨ T.exchangeMatrix i j = -1) := by
  classical
  have hne : ∀ a b : ι, (T.cornerSet a b).Nonempty ↔ ∃ v x y : C, sbtw v x y ∧
      T.label s(v, x) = some a ∧ T.label s(v, y) = some b ∧ T.IsEdge s(x, y) :=
    fun a b => ⟨fun ⟨⟨v, x, y⟩, h⟩ => ⟨v, x, y, h⟩, fun ⟨v, x, y, h⟩ => ⟨⟨v, x, y⟩, h⟩⟩
  have hε : T.exchangeMatrix i j = -T.adjacency i j := by
    simp only [exchangeMatrix, Matrix.of_apply, if_pos (And.intro hi hj)]
  rw [hε, adjacency, cornerCount_of_subsingleton, cornerCount_of_subsingleton, ← hne, ← hne]
  by_cases h1 : (T.cornerSet i j).Nonempty
  · have h2 : ¬ (T.cornerSet j i).Nonempty := by
      rw [Set.not_nonempty_iff_eq_empty]
      exact cornerSet_eq_empty T h1
    simp [h1, h2]
  · by_cases h2 : (T.cornerSet j i).Nonempty <;> simp [h1, h2]

open ComplexConjugate in
/-- For points `z c` of the plane, the point `x` comes before the point `y` *clockwise* as seen from
the point `v`: the vectors from `v` to `x` and from `v` to `y` have a negative cross product. -/
def IsClockwise {C : Type*} (z : C → ℂ) (v x y : C) : Prop :=
  (conj (z x - z v) * (z y - z v)).im < 0

/-- Link.  The rule of Fock and Goncharov in their own setting, a convex polygon in the plane with
the vertices `z c`, in counterclockwise order, cut by diagonals; every triangulation for the trivial
group has such a polygon (`FareySet.IdealTriangulation.exists_convexPosition`).  The diagonals `i`
and `j` are adjacent if they share a vertex `v` and no diagonal from `v` lies between them.  The
entry `ε i j` is `1` exactly when they are adjacent and `i` comes before `j` clockwise at `v`, it is
`-1` exactly when they are adjacent and `i` comes after `j`, and otherwise it is `0`. -/
theorem exchangeMatrix_of_isClockwise [Subsingleton G] (T : IdealTriangulation G p cusp ι)
    {z : C → ℂ} (hz : ∀ v x y, IsClockwise z v x y ↔ sbtw v y x) {i j : ι}
    (hi : T.IsInnerEdge i) (hj : T.IsInnerEdge j) :
    (T.exchangeMatrix i j = 1 ↔ ∃ v x y, T.label s(v, x) = some i ∧ T.label s(v, y) = some j ∧
        IsClockwise z v x y ∧
          ∀ c, T.IsEdge s(v, c) → ¬ (IsClockwise z v x c ∧ IsClockwise z v c y)) ∧
      (T.exchangeMatrix i j = -1 ↔ ∃ v x y, T.label s(v, x) = some i ∧ T.label s(v, y) = some j ∧
        IsClockwise z v y x ∧
          ∀ c, T.IsEdge s(v, c) → ¬ (IsClockwise z v y c ∧ IsClockwise z v c x)) ∧
      (T.exchangeMatrix i j = 0 ∨ T.exchangeMatrix i j = 1 ∨ T.exchangeMatrix i j = -1) := by
  obtain ⟨h1, h2, h3⟩ := exchangeMatrix_of_subsingleton T hi hj
  have key : ∀ {v x y : C} {k l : ι}, sbtw v x y → T.label s(v, x) = some k →
      T.label s(v, y) = some l →
        (T.IsEdge s(x, y) ↔ ∀ c, T.IsEdge s(v, c) → ¬ (sbtw v c y ∧ sbtw v x c)) :=
    fun h hx hy => by
      simp only [T.isEdge_iff_forall_not_sbtw h (Option.isSome_of_eq_some hx)
        (Option.isSome_of_eq_some hy), and_comm]
  simp only [hz]
  refine ⟨h1.trans ⟨?_, ?_⟩, h2.trans ⟨?_, ?_⟩, h3⟩
  · rintro ⟨v, x, y, h, hx, hy, hxy⟩
    exact ⟨v, y, x, hy, hx, h, (key h hx hy).1 hxy⟩
  · rintro ⟨v, x, y, hx, hy, h, hn⟩
    exact ⟨v, y, x, h, hy, hx, (key h hy hx).2 hn⟩
  · rintro ⟨v, x, y, h, hx, hy, hxy⟩
    exact ⟨v, x, y, hx, hy, h, (key h hx hy).1 hxy⟩
  · rintro ⟨v, x, y, hx, hy, h, hn⟩
    exact ⟨v, x, y, h, hx, hy, (key h hx hy).2 hn⟩

/-- Value.  The convex pentagon in the plane with the vertices `0`, `2`, `3 + 2 i`, `1 + 3 i` and
`-1 + 2 i`, in counterclockwise order, cut by the two diagonals from the vertex `0`.  Clockwise at
this vertex the diagonal of index `6`, to `1 + 3 i`, comes before the diagonal of index `5`, to
`3 + 2 i`; so the entry `ε 6 5` is `1`, and `ε 5 6` is `-1`. -/
theorem pentagon_exchangeMatrix_of_isClockwise
    (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (hT : IsFan T)
    {z : Fin 5 → ℂ}
    (hz : z = ![0, 2, 3 + 2 * Complex.I, 1 + 3 * Complex.I, -1 + 2 * Complex.I]) :
    (∀ v x y, IsClockwise z v x y ↔ sbtw v y x) ∧ IsClockwise z 0 3 2 ∧
      T.exchangeMatrix 6 5 = 1 ∧ T.exchangeMatrix 5 6 = -1 := by
  have key : ∀ v x y : Fin 5, (![0, 2, 3, 1, -1] x - ![0, 2, 3, 1, -1] v : ℤ) *
      (![0, 0, 2, 3, 2] y - ![0, 0, 2, 3, 2] v) - (![0, 0, 2, 3, 2] x - ![0, 0, 2, 3, 2] v) *
        (![0, 2, 3, 1, -1] y - ![0, 2, 3, 1, -1] v) < 0 ↔ sbtw v y x := by
    simp only [Fin.sbtw_iff]
    decide
  have hz' : ∀ c : Fin 5, z c =
      ((![0, 2, 3, 1, -1] c : ℤ) : ℂ) + ((![0, 0, 2, 3, 2] c : ℤ) : ℂ) * Complex.I := by
    intro c
    subst hz
    fin_cases c <;> simp
  have h : ∀ v x y, IsClockwise z v x y ↔ sbtw v y x := fun v x y => by
    rw [← key, IsClockwise, hz', hz', hz', ← Int.cast_lt (R := ℝ)]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im, Int.cast_sub, Int.cast_mul, Int.cast_zero]
    ring_nf
  exact ⟨h, (h 0 3 2).2 (Fin.sbtw_iff.2 (by decide)),
    (pentagon_exchangeMatrix T hT 6 5).trans (by decide),
    (pentagon_exchangeMatrix T hT 5 6).trans (by decide)⟩

/-- Property.  A diagonal exchange in an edge that is a side of no self-folded triangle, before
or after, mutates the exchange matrix in the direction of that edge. -/
theorem exchangeMatrix_eq_matrixMutation [DecidableEq ι]
    {T T' : IdealTriangulation G p cusp ι} {i : ι} (hf : T.IsFlip T' i)
    (h : ∀ a b c : C, T.IsSelfFoldedTriangle a b c →
      T.label s(a, b) ≠ some i ∧ T.label s(b, c) ≠ some i ∧ T.label s(c, a) ≠ some i)
    (h' : ∀ a b c : C, T'.IsSelfFoldedTriangle a b c →
      T'.label s(a, b) ≠ some i ∧ T'.label s(b, c) ≠ some i ∧ T'.label s(c, a) ≠ some i) :
    T'.exchangeMatrix = Cluster.matrixMutation id T.exchangeMatrix i :=
  haveI := T.isFareyAction
  hf.exchangeMatrix_eq h h'

/-- Value.  After the diagonal exchange of the diagonal `5` of the fan triangulation of the
pentagon, the entry of the diagonals `5` and `6` of the exchange matrix is `1`. -/
theorem pentagon_exchangeMatrix_of_isFlip
    (T T' : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (hT : IsFan T)
    (hf : T.IsFlip T' 5) : T'.exchangeMatrix 5 6 = 1 ∧ T'.exchangeMatrix 6 5 = -1 := by
  rw [hf.exchangeMatrix_eq
    (fun a b c h => absurd h (pentagon_not_isSelfFoldedTriangle T a b c))
    (fun a b c h => absurd h (pentagon_not_isSelfFoldedTriangle T' a b c))]
  simp only [Cluster.matrixMutation, Matrix.of_apply, id, pentagon_exchangeMatrix T hT]
  decide


/-! ### The exchange form -/

section Form

variable [Fintype ι]

/-- Value.  The exchange form on the basis weights of two inner edges is the entry of the
exchange matrix. -/
theorem exchangeForm_single [DecidableEq ι] (T : IdealTriangulation G p cusp ι) {i j : ι}
    (hi : T.IsInnerEdge i) (hj : T.IsInnerEdge j) :
    T.exchangeForm (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1)
      (Pi.single (⟨j, hj⟩ : {i : ι // T.IsInnerEdge i}) 1) = T.exchangeMatrix i j :=
  T.exchangeForm_single_single hi hj

/-- Property.  The exchange form is alternating. -/
theorem exchangeForm_self (T : IdealTriangulation G p cusp ι) (a : {i : ι // T.IsInnerEdge i} → ℤ) :
    T.exchangeForm a a = 0 :=
  T.exchangeForm_self a

/-- Property.  The exchange form is skew-symmetric. -/
theorem exchangeForm_antisymm (T : IdealTriangulation G p cusp ι)
    (a b : {i : ι // T.IsInnerEdge i} → ℤ) : T.exchangeForm a b = -T.exchangeForm b a := by
  have h := T.exchangeForm_self (a + b)
  simp only [map_add, AddMonoidHom.add_apply] at h
  rw [T.exchangeForm_self a, T.exchangeForm_self b] at h
  linarith

/-- Link.  The exchange form is the opposite of the edge form on the inner edges, the form of
the adjacency matrix of Bonahon and Wong. -/
theorem exchangeForm_eq_neg_edgeFormInner (T : IdealTriangulation G p cusp ι)
    (a b : {i : ι // T.IsInnerEdge i} → ℤ) : T.exchangeForm a b = -T.edgeFormInner a b :=
  haveI := T.isFareyAction
  T.exchangeForm_apply a b

/-- Property.  The mutation of seeds of Fock and Goncharov.  After a diagonal exchange in an
inner edge `k` that is a side of no self-folded triangle, before or after, the entries of the
new exchange matrix at the inner edges are the values of the exchange form of the old seed on
the mutated basis of its lattice, `e' i = e i + [ε i k]₊ e k` for `i ≠ k` and `e' k = -e k`. -/
theorem exchangeForm_mutatedBasis [DecidableEq ι] {T T' : IdealTriangulation G p cusp ι} {k : ι}
    (hf : T.IsFlip T' k) (hk : T.IsInnerEdge k)
    (h : ∀ a b c : C, T.IsSelfFoldedTriangle a b c →
      T.label s(a, b) ≠ some k ∧ T.label s(b, c) ≠ some k ∧ T.label s(c, a) ≠ some k)
    (h' : ∀ a b c : C, T'.IsSelfFoldedTriangle a b c →
      T'.label s(a, b) ≠ some k ∧ T'.label s(b, c) ≠ some k ∧ T'.label s(c, a) ≠ some k)
    (e' : {i : ι // T.IsInnerEdge i} → {i : ι // T.IsInnerEdge i} → ℤ)
    (hk' : e' ⟨k, hk⟩ = -Pi.single ⟨k, hk⟩ 1)
    (he' : ∀ i : {i : ι // T.IsInnerEdge i}, i.1 ≠ k →
      e' i = Pi.single i 1 + max (T.exchangeMatrix i k) 0 • Pi.single ⟨k, hk⟩ 1)
    (i j : {i : ι // T.IsInnerEdge i}) :
    T.exchangeForm (e' i) (e' j) = T'.exchangeMatrix i j := by
  have := T.isFareyAction
  have hb : ∀ a b : {i : ι // T.IsInnerEdge i},
      T.exchangeForm (Pi.basisFun ℤ _ a) (Pi.basisFun ℤ _ b) * ((1 : ℕ) : ℤ) =
        T.exchangeMatrix.submatrix Subtype.val Subtype.val a b := fun a b => by
    rw [Pi.basisFun_apply, Pi.basisFun_apply, Nat.cast_one, mul_one,
      T.exchangeForm_single_single a.2 b.2, Matrix.submatrix_apply]
  have key := Cluster.form_mutatedBasis (d := fun _ => 1) (fun _ => Nat.one_pos)
    (fun a b => by
      rw [Nat.cast_one, mul_one, mul_one]
      exact T.exchangeMatrix_antisymm a b) (Pi.basisFun ℤ _) hb ⟨k, hk⟩ i j
  have he : ∀ a, e' a = Cluster.mutatedBasis (Pi.basisFun ℤ _)
      (T.exchangeMatrix.submatrix Subtype.val Subtype.val) ⟨k, hk⟩ a := fun a => by
    by_cases ha : a.1 = k
    · obtain rfl : a = ⟨k, hk⟩ := Subtype.ext ha
      rw [hk', Cluster.mutatedBasis_self, Pi.basisFun_apply]
    · rw [he' a ha, Cluster.mutatedBasis_of_ne _ _ fun hc => ha (congrArg Subtype.val hc),
        Pi.basisFun_apply, Pi.basisFun_apply, Matrix.submatrix_apply]
  rw [he i, he j, ← mul_one (T.exchangeForm _ _), ← Nat.cast_one (R := ℤ), key,
    hf.exchangeMatrix_eq h h']
  simp only [Cluster.matrixMutation, Matrix.of_apply, Matrix.submatrix_apply, id,
    Subtype.ext_iff]

/-- Value.  In the fan triangulation of the pentagon the exchange form on the basis weights of
the diagonals `5` and `6` is `-1`, and it is `1` in the other order. -/
theorem pentagon_exchangeForm
    (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (hT : IsFan T)
    (h5 : T.IsInnerEdge 5) (h6 : T.IsInnerEdge 6) :
    T.exchangeForm (Pi.single ⟨5, h5⟩ 1) (Pi.single ⟨6, h6⟩ 1) = -1 ∧
      T.exchangeForm (Pi.single ⟨6, h6⟩ 1) (Pi.single ⟨5, h5⟩ 1) = 1 := by
  rw [T.exchangeForm_single_single h5 h6, T.exchangeForm_single_single h6 h5,
    pentagon_exchangeMatrix T hT, pentagon_exchangeMatrix T hT]
  decide

end Form

/-! ### The quantum torus of the seed and the cluster coordinates -/

/-- The inner edges of the fan triangulation of the pentagon are its two diagonals. -/
theorem isInnerEdge_iff_of_isFan
    {T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)} (hT : IsFan T)
    (i : Fin 7) : T.IsInnerEdge i ↔ i = 5 ∨ i = 6 := by
  rw [eq_pentagon_of_isFan hT]
  exact pentagon_forall_exists_sbtw_iff i

section Torus

variable [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R]

/-- Property.  The cluster coordinates commute up to the power of `q` given by the exchange
matrix: `X i * X j = q ^ (2 * ε i j) • (X j * X i)`. -/
theorem xGen_mul_xGen (T : IdealTriangulation G p cusp ι) (q : Rˣ) (i j : ι) :
    T.xGen q i * T.xGen q j =
      ((q ^ (2 * T.exchangeMatrix i j) : Rˣ) : R) • (T.xGen q j * T.xGen q i) :=
  haveI := T.isFareyAction
  T.xGen_mul_xGen q i j

/-- Property.  The cluster coordinate of a boundary edge, which carries none, is `1`. -/
theorem xGen_eq_one_of_not_isInnerEdge (T : IdealTriangulation G p cusp ι) (q : Rˣ) {i : ι}
    (hi : ¬ T.IsInnerEdge i) : T.xGen (R := R) q i = 1 :=
  haveI := T.isFareyAction
  xGen_of_not_isInnerEdge T q hi

/-- Value.  The powers of the cluster coordinate of an inner edge are basis vectors of the
quantum torus of the seed, with coefficient `1`: `X i ^ n` is the image of the basis vector
attached to the weight that is `n` on `i` and `0` on the other inner edges, for every
integer `n`; for `n = 1` this is the coordinate itself. -/
theorem xGen_zpow (T : IdealTriangulation G p cusp ι) (q : Rˣ) {i : ι} (hi : T.IsInnerEdge i)
    (n : ℤ) :
    T.xGen (R := R) q i ^ n = toFractionField q T.exchangeForm
      (e q T.exchangeForm (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) n)) := by
  have := T.isFareyAction
  rw [xGen_of_isInnerEdge T q hi,
    FractionField.toFractionField_e_zpow _ (T.exchangeForm_self _), ← Pi.single_smul, smul_eq_mul,
    mul_one]

/-- Property.  The cluster coordinates are not zero, hence invertible. -/
theorem xGen_ne_zero (T : IdealTriangulation G p cusp ι) (q : Rˣ) (i : ι) :
    T.xGen (R := R) q i ≠ 0 :=
  haveI := T.isFareyAction
  T.xGen_ne_zero q i

omit [DecidableEq ι] in
/-- Property.  Every element of the skew field of fractions of the quantum torus of the seed is
a left fraction `Q⁻¹ * P` of two elements of the quantum torus. -/
theorem exists_eq_inv_mul (T : IdealTriangulation G p cusp ι) (q : Rˣ)
    (x : FractionField R q T.exchangeForm) :
    ∃ P Q : Skein.QuantumTorus R q T.exchangeForm, Q ≠ 0 ∧
      x = (toFractionField q T.exchangeForm Q : FractionField R q T.exchangeForm)⁻¹ *
        (toFractionField q T.exchangeForm P : FractionField R q T.exchangeForm) :=
  FractionField.exists_eq_inv_mul x

/-- Link.  The skew field of fractions of the quantum torus of the seed, with parameter `q`, is
the fraction algebra of the Chekhov–Fock algebra on the inner edges with parameter `q⁻¹`, the
cluster coordinate of an inner edge being the generator of that edge. -/
theorem exists_algEquiv_innerFractionAlgebra (T : IdealTriangulation G p cusp ι) (q : Rˣ) :
    ∃ J : FractionField R q T.exchangeForm ≃ₐ[R] T.InnerFractionAlgebra R q⁻¹,
      ∀ (i : ι) (hi : T.IsInnerEdge i), J (T.xGen q i) = T.innerFractionGen q⁻¹ i hi :=
  haveI := T.isFareyAction
  ⟨T.seedEquiv q, fun i hi => T.seedEquiv_xGen q i hi⟩

/-- Property.  The cluster coordinates of the inner edges generate the skew field of fractions
of the quantum torus of the seed: a subalgebra that contains them and is closed under inverses
is the whole skew field. -/
theorem eq_top_of_xGen_mem (T : IdealTriangulation G p cusp ι) (q : Rˣ)
    (S : Subalgebra R (FractionField R q T.exchangeForm))
    (h : ∀ i : ι, T.IsInnerEdge i → T.xGen q i ∈ S) (hinv : ∀ x ∈ S, x⁻¹ ∈ S) : S = ⊤ :=
  haveI := T.isFareyAction
  T.eq_top_of_xGen_mem q S h hinv

/-- Property.  The cluster coordinates of the inner edges satisfy no relations beyond the
commutation relations: for any enumeration of the inner edges, their ordered Laurent monomials
are linearly independent. -/
theorem linearIndependent_prod_xGen_zpow (T : IdealTriangulation G p cusp ι) (q : Rˣ)
    (l : List {h : ι // T.IsInnerEdge h}) (hl : l.Nodup) (hmem : ∀ h, h ∈ l) :
    LinearIndependent R fun a : {h : ι // T.IsInnerEdge h} → ℤ =>
      (l.map fun h : {h : ι // T.IsInnerEdge h} => T.xGen (R := R) q h ^ a h).prod :=
  haveI := T.isFareyAction
  T.linearIndependent_prod_xGen_zpow q l hl hmem

/-- Property.  The Casimirs.  If the row of an edge in the exchange matrix vanishes, its cluster
coordinate is central in the skew field of fractions of the quantum torus of the seed. -/
theorem xGen_mul_comm_of_exchangeMatrix_eq_zero (T : IdealTriangulation G p cusp ι) (q : Rˣ) {i : ι}
    (h : ∀ j, T.exchangeMatrix i j = 0) (x : FractionField R q T.exchangeForm) :
    T.xGen q i * x = x * T.xGen q i := by
  have hS : Subalgebra.centralizer R {T.xGen (R := R) q i} = ⊤ := by
    refine eq_top_of_xGen_mem T q _ (fun j _ => ?_) fun y hy => ?_
    · rw [Subalgebra.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      have key := xGen_mul_xGen (R := R) T q i j
      rw [h j, mul_zero, zpow_zero, Units.val_one, one_smul] at key
      exact key
    · rw [Subalgebra.mem_centralizer_iff] at hy ⊢
      intro z hz
      have hc : Commute z y := hy z hz
      exact hc.inv_right₀
  have hx : x ∈ Subalgebra.centralizer R {T.xGen (R := R) q i} := hS ▸ Algebra.mem_top
  rw [Subalgebra.mem_centralizer_iff] at hx
  exact hx _ rfl

/-- Value.  The Casimir of a puncture.  If the sides `ab` and `bc` of a self-folded triangle are
lifts of the edge `f`, the only edge that ends at the puncture inside the triangle, the cluster
coordinate of `f` is central in the skew field of fractions of the quantum torus of the seed. -/
theorem xGen_mul_comm_of_isSelfFoldedTriangle (T : IdealTriangulation G p cusp ι) (q : Rˣ)
    {a b c : C} {f : ι} (h : T.IsSelfFoldedTriangle a b c) (hab : T.label s(a, b) = some f)
    (hbc : T.label s(b, c) = some f) (x : FractionField R q T.exchangeForm) :
    T.xGen q f * x = x * T.xGen q f := by
  have := T.isFareyAction
  obtain ⟨l, hca⟩ := T.isEdge_iff_exists.mp h.2.2.2.1
  exact xGen_mul_comm_of_exchangeMatrix_eq_zero T q
    (fun j => (exchangeMatrix_of_isSelfFoldedTriangle T h hab hbc hca j).2.2) x

omit [DecidableEq ι] in
/-- Property.  The quantum Casimirs.  The basis vector of a weight in the kernel of the exchange
form is central in the skew field of fractions of the quantum torus of the seed. -/
theorem toFractionField_e_mul_comm_of_exchangeForm_eq_zero (T : IdealTriangulation G p cusp ι)
    (q : Rˣ) {a : {i : ι // T.IsInnerEdge i} → ℤ} (h : ∀ b, T.exchangeForm a b = 0)
    (x : FractionField R q T.exchangeForm) :
    toFractionField q T.exchangeForm (e q T.exchangeForm a) * x =
      x * toFractionField q T.exchangeForm (e q T.exchangeForm a) := by
  have hc : e q T.exchangeForm a ∈
      Subalgebra.center R (Skein.QuantumTorus R q T.exchangeForm) := by
    rw [e_mem_center_iff]
    intro b
    rw [exchangeForm_antisymm T b a, h b, neg_zero, sub_zero, zpow_zero]
  rw [Subalgebra.mem_center_iff] at hc
  obtain ⟨P, Q, hQ, rfl⟩ := exists_eq_inv_mul T q x
  have h1 : Commute (toFractionField q T.exchangeForm (e q T.exchangeForm a))
      (toFractionField q T.exchangeForm Q) := by
    show _ * _ = _ * _
    rw [← map_mul, ← map_mul, hc Q]
  have h2 : Commute (toFractionField q T.exchangeForm (e q T.exchangeForm a))
      (toFractionField q T.exchangeForm P) := by
    show _ * _ = _ * _
    rw [← map_mul, ← map_mul, hc P]
  exact (h1.inv_right₀.mul_right h2).eq

omit [DecidableEq ι] in
/-- Property.  The centre for generic `q`.  If no power of `q` with a nonzero exponent is `1`,
the centre of the quantum torus of the seed is spanned by the basis vectors of the weights in
the kernel of the exchange form. -/
theorem center_toSubmodule_of_orderOf_eq_zero (T : IdealTriangulation G p cusp ι) (q : Rˣ)
    (hq : orderOf q = 0) :
    Subalgebra.toSubmodule (Subalgebra.center R (Skein.QuantumTorus R q T.exchangeForm)) =
      Submodule.span R (e q T.exchangeForm '' {a | ∀ b, T.exchangeForm a b = 0}) := by
  have h2 : orderOf (q ^ 2) = 0 := by
    rw [orderOf_pow' q two_ne_zero, hq, Nat.zero_div]
  rw [center_toSubmodule_of_skew fun a b => exchangeForm_antisymm T b a, h2]
  simp only [Nat.cast_zero, zero_dvd_iff]

/-- Property.  The quantum Frobenius at a root of unity.  If `q ^ (2 * N) = 1`, in particular if
`q ^ N = 1`, the `N`-th power of every cluster coordinate is central in the skew field of
fractions of the quantum torus of the seed. -/
theorem xGen_pow_mul_comm_of_pow_eq_one (T : IdealTriangulation G p cusp ι) (q : Rˣ) {N : ℕ}
    (hq : q ^ (2 * N) = 1) (i : ι) (x : FractionField R q T.exchangeForm) :
    T.xGen q i ^ N * x = x * T.xGen q i ^ N := by
  have hS : Subalgebra.centralizer R {T.xGen (R := R) q i ^ N} = ⊤ := by
    refine eq_top_of_xGen_mem T q _ (fun j _ => ?_) fun y hy => ?_
    · rw [Subalgebra.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      have key : ∀ n : ℕ, T.xGen (R := R) q i ^ n * T.xGen q j =
          ((q ^ (2 * T.exchangeMatrix i j) : Rˣ) : R) ^ n • (T.xGen q j * T.xGen q i ^ n) := by
        intro n
        induction n with
        | zero => rw [pow_zero, pow_zero, one_smul, one_mul, mul_one]
        | succ n ih =>
          rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, xGen_mul_xGen T q i j,
            smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ', ← pow_succ]
      have hc : ((q ^ (2 * T.exchangeMatrix i j) : Rˣ) : R) ^ N = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_right_comm, zpow_mul,
          ← Nat.cast_ofNat (R := ℤ), ← Nat.cast_mul, zpow_natCast, hq, one_zpow, Units.val_one]
      have h := key N
      rw [hc, one_smul] at h
      exact h
    · rw [Subalgebra.mem_centralizer_iff] at hy ⊢
      intro z hz
      have hc : Commute z y := hy z hz
      exact hc.inv_right₀
  have hx : x ∈ Subalgebra.centralizer R {T.xGen (R := R) q i ^ N} := hS ▸ Algebra.mem_top
  rw [Subalgebra.mem_centralizer_iff] at hx
  exact hx _ rfl

/-- Property.  The skew field of fractions of the quantum torus of the seed carries the
antiautomorphism `∗` of the quantum torus of Fock and Goncharov, with `∗ X i = X i` and
`∗ q = q⁻¹`: for an injective ring endomorphism `σ` of the scalars with `σ q = q⁻¹`, there is
a ring antihomomorphism `s` of the skew field that is semilinear over `σ` and fixes the cluster
coordinate of every edge; if `σ` is an involution, so is `s`. -/
theorem exists_antiHom_apply_xGen (T : IdealTriangulation G p cusp ι) (q : Rˣ) (σ : R →+* R)
    (hσi : Function.Injective σ) (hσ : σ (q : R) = ((q⁻¹ : Rˣ) : R)) :
    ∃ s : FractionField R q T.exchangeForm →+* (FractionField R q T.exchangeForm)ᵐᵒᵖ,
      (∀ (r : R) (x : FractionField R q T.exchangeForm), s (r • x) = σ r • s x) ∧
        (∀ i : ι, s (T.xGen q i) = MulOpposite.op (T.xGen q i)) ∧
        ((∀ r : R, σ (σ r) = r) → ∀ x : FractionField R q T.exchangeForm,
          s (MulOpposite.unop (s x)) = MulOpposite.op x) := by
  have := T.isFareyAction
  set s := FractionField.antiHom (R := R) (q := q) σ hσi hσ T.exchangeForm_self with hs
  have hsmul : ∀ (r : R) (x : FractionField R q T.exchangeForm), s (r • x) = σ r • s x :=
    FractionField.antiHom_smul σ hσi hσ T.exchangeForm_self
  refine ⟨s, hsmul, fun i => ?_, fun hσσ x => ?_⟩
  · by_cases hi : T.IsInnerEdge i
    · rw [xGen_of_isInnerEdge T q hi]
      exact FractionField.antiHom_toFractionField_e σ hσi hσ T.exchangeForm_self _
    · rw [xGen_of_not_isInnerEdge T q hi, map_one, MulOpposite.op_one]
  · let t : FractionField R q T.exchangeForm →ₐ[R] FractionField R q T.exchangeForm :=
      { toFun := fun x => MulOpposite.unop (s (MulOpposite.unop (s x)))
        map_one' := by simp
        map_mul' := fun x y => by simp
        map_zero' := by simp
        map_add' := fun x y => by simp
        commutes' := fun r => by
          rw [Algebra.algebraMap_eq_smul_one, hsmul, MulOpposite.unop_smul, hsmul, hσσ]
          simp }
    have ht : t = AlgHom.id R _ := FractionField.algHom_ext_e fun a => by
      change MulOpposite.unop (s (MulOpposite.unop (s _))) = _
      rw [hs, FractionField.antiHom_toFractionField_e, MulOpposite.unop_op,
        FractionField.antiHom_toFractionField_e, MulOpposite.unop_op]
      rfl
    exact MulOpposite.unop_injective (DFunLike.congr_fun ht x)

/-- Property.  The antiautomorphism `∗` of Fock and Goncharov is determined by the cluster
coordinates: two ring antihomomorphisms of the skew field of fractions of the quantum torus of
the seed that are semilinear over the same endomorphism `σ` of the scalars and agree on the
cluster coordinates of the inner edges are equal. -/
theorem antiHom_ext_xGen (T : IdealTriangulation G p cusp ι) (q : Rˣ) (σ : R →+* R)
    (s t : FractionField R q T.exchangeForm →+* (FractionField R q T.exchangeForm)ᵐᵒᵖ)
    (hs : ∀ (r : R) (x : FractionField R q T.exchangeForm), s (r • x) = σ r • s x)
    (ht : ∀ (r : R) (x : FractionField R q T.exchangeForm), t (r • x) = σ r • t x)
    (h : ∀ i : ι, T.IsInnerEdge i → s (T.xGen q i) = t (T.xGen q i)) : s = t := by
  let S : Subalgebra R (FractionField R q T.exchangeForm) :=
    { (RingHom.eqLocus s t).toSubsemiring with
      algebraMap_mem' := fun r => by
        change s (algebraMap R _ r) = t (algebraMap R _ r)
        rw [Algebra.algebraMap_eq_smul_one, hs, ht, map_one, map_one] }
  have hS : S = ⊤ := eq_top_of_xGen_mem T q S h fun x (hx : s x = t x) => by
    change s x⁻¹ = t x⁻¹
    rw [map_inv₀, map_inv₀, hx]
  exact RingHom.ext fun x => (hS ▸ Algebra.mem_top : x ∈ S)

/-- Value.  Over the ring `ℤ[q, q⁻¹]` of Laurent polynomials, the ground ring of Fock and
Goncharov, with `q` the variable, the cluster coordinates satisfy the relations of the quantum
torus of the seed in the form that they give them:
`q ^ (-ε i j) • (X i * X j) = q ^ (-ε j i) • (X j * X i)`. -/
theorem laurent_smul_xGen_mul_xGen (T : IdealTriangulation G p cusp ι) (q : (LaurentPolynomial ℤ)ˣ)
    (hq : (q : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) (i j : ι) :
    (LaurentPolynomial.T (-T.exchangeMatrix i j) : LaurentPolynomial ℤ) •
        (T.xGen q i * T.xGen q j) =
      (LaurentPolynomial.T (-T.exchangeMatrix j i) : LaurentPolynomial ℤ) •
        (T.xGen q j * T.xGen q i) := by
  have hinv : ((q⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hq, ← LaurentPolynomial.T_add]; simp)
  have key : ∀ n : ℤ,
      ((q ^ n : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T n := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih => rw [zpow_add_one, Units.val_mul, ih, hq, ← LaurentPolynomial.T_add]
    | pred k ih =>
      rw [zpow_sub_one, Units.val_mul, ih, hinv, ← LaurentPolynomial.T_add, sub_eq_add_neg]
  rw [xGen_mul_xGen T q i j, smul_smul, ← key, ← key, ← Units.val_mul, ← zpow_add]
  congr 3
  have h := exchangeMatrix_antisymm T i j
  omega

/-- Value.  The involution of Fock and Goncharov over their ground ring `ℤ[q, q⁻¹]`, with `q`
the variable: there is exactly one ring antihomomorphism `∗` of the skew field of fractions of
the quantum torus of the seed that is semilinear over the involution of `ℤ[q, q⁻¹]` exchanging
`q` and `q⁻¹` and fixes the cluster coordinate of every edge; it is an involution. -/
theorem laurent_existsUnique_antiHom (T : IdealTriangulation G p cusp ι)
    (q : (LaurentPolynomial ℤ)ˣ) (hq : (q : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) :
    ∃! s : FractionField (LaurentPolynomial ℤ) q T.exchangeForm →+*
        (FractionField (LaurentPolynomial ℤ) q T.exchangeForm)ᵐᵒᵖ,
      (∀ (r : LaurentPolynomial ℤ) (x : FractionField (LaurentPolynomial ℤ) q T.exchangeForm),
        s (r • x) = LaurentPolynomial.invert r • s x) ∧
      (∀ i : ι, s (T.xGen q i) = MulOpposite.op (T.xGen q i)) ∧
      ∀ x : FractionField (LaurentPolynomial ℤ) q T.exchangeForm,
        s (MulOpposite.unop (s x)) = MulOpposite.op x := by
  have hσ : (LaurentPolynomial.invert (R := ℤ) : LaurentPolynomial ℤ →+* LaurentPolynomial ℤ)
      (q : LaurentPolynomial ℤ) = ((q⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) := by
    rw [Units.inv_eq_of_mul_eq_one_right (a := LaurentPolynomial.T (-1))
      (by rw [hq, ← LaurentPolynomial.T_add]; simp), hq]
    exact LaurentPolynomial.invert_T 1
  obtain ⟨s, h1, h2, h3⟩ := exists_antiHom_apply_xGen T q
    (LaurentPolynomial.invert (R := ℤ) : LaurentPolynomial ℤ →+* LaurentPolynomial ℤ)
    (LaurentPolynomial.invert (R := ℤ)).injective hσ
  refine ⟨s, ⟨h1, h2, h3 fun r => ?_⟩, fun t ht => ?_⟩
  · exact (LaurentPolynomial.invert (R := ℤ)).symm_apply_apply r
  · exact antiHom_ext_xGen T q _ t s ht.1 h1 fun i _ => by rw [ht.2.1 i, h2 i]

/-- Link.  The cluster coordinates of the inner edges of a triangulation are the cluster
coordinates of a seed in the sense of the quantum mutation, for the exchange matrix restricted
to the inner edges and multipliers `1`: the basis weights of the inner edges are a basis of the
lattice of the seed on which the exchange form takes the entries of the exchange matrix, and
the cluster coordinates are the generators of these basis weights. -/
theorem isSeedCoordinates_xGen (T : IdealTriangulation G p cusp ι) (q : Rˣ) :
    Cluster.IsSeedCoordinates q 1 (T.exchangeMatrix.submatrix Subtype.val Subtype.val)
      (fun h : {h : ι // T.IsInnerEdge h} => T.xGen (R := R) q h) :=
  haveI := T.isFareyAction
  T.isSeedCoordinates_xGen q fun _ => Iff.rfl

/-- Counterexample.  As soon as the triangulation has a boundary edge, the cluster coordinates
of all the edges are not the cluster coordinates of a seed, for any exchange matrix and any
multipliers: the coordinate of a boundary edge is `1`, which is the generator of no basis
vector.  The seed is indexed by the inner edges. -/
theorem not_isSeedCoordinates_xGen_of_not_isInnerEdge (T : IdealTriangulation G p cusp ι) (q : Rˣ)
    {i : ι} (hi : ¬ T.IsInnerEdge i) (d : ι → ℕ) (ε : Matrix ι ι ℤ) :
    ¬ Cluster.IsSeedCoordinates q d ε (T.xGen (R := R) q) := by
  have := T.isFareyAction
  rintro ⟨-, b, -, hb⟩
  have h1 := hb i
  rw [xGen_of_not_isInnerEdge T q hi, ← map_one (toFractionField q T.exchangeForm),
    ← e_zero (q := q) (ω := T.exchangeForm)] at h1
  exact b.ne_zero i (e_injective (toFractionField_injective h1)).symm

/-- Property.  The quantum mutation of Fock and Goncharov on the cluster coordinates.  For a
diagonal exchange in an edge `k` that is a side of no self-folded triangle, before or after,
there is an isomorphism `μ` from the skew field of fractions of the quantum torus of the new
seed onto that of the old one with `μ (X' k) = (X k)⁻¹` and, for every other inner edge `i`,
`μ (X' i) = X i * ((1 + q X k) (1 + q ^ 3 X k) ⋯ (1 + q ^ (2 |ε i k| - 1) X k))` if `ε i k ≤ 0`
and `μ (X' i) = X i * ((1 + q (X k)⁻¹) ⋯ (1 + q ^ (2 |ε i k| - 1) (X k)⁻¹))⁻¹` if
`ε i k > 0`; for `ε i k = 0` both products are empty. -/
theorem exists_algEquiv_xGen_of_isFlip {T T' : IdealTriangulation G p cusp ι} {k : ι}
    (hf : T.IsFlip T' k)
    (h : ∀ a b c : C, T.IsSelfFoldedTriangle a b c →
      T.label s(a, b) ≠ some k ∧ T.label s(b, c) ≠ some k ∧ T.label s(c, a) ≠ some k)
    (h' : ∀ a b c : C, T'.IsSelfFoldedTriangle a b c →
      T'.label s(a, b) ≠ some k ∧ T'.label s(b, c) ≠ some k ∧ T'.label s(c, a) ≠ some k)
    (q : Rˣ) :
    ∃ μ : FractionField R q T'.exchangeForm ≃ₐ[R] FractionField R q T.exchangeForm,
      μ (T'.xGen q k) = (T.xGen q k)⁻¹ ∧ ∀ i : ι, T.IsInnerEdge i → i ≠ k →
        μ (T'.xGen q i) = T.xGen q i *
          if T.exchangeMatrix i k ≤ 0 then
            ((List.range (T.exchangeMatrix i k).natAbs).map fun a : ℕ =>
              1 + (q : R) ^ (2 * a + 1) • T.xGen q k).prod
          else
            (((List.range (T.exchangeMatrix i k).natAbs).map fun a : ℕ =>
              1 + (q : R) ^ (2 * a + 1) • (T.xGen q k)⁻¹).prod)⁻¹ := by
  have := T.isFareyAction
  obtain ⟨Θ, ⟨hcomp, hflip, hre⟩, -⟩ :=
    existsUnique_innerCoordinateChange (G := G) (p := p) (cusp := cusp) (ι := ι) (R := R) q⁻¹
  have hcc : IsCoordinateChange q⁻¹ Θ := isCoordinateChange_of_innerFlipHom q⁻¹ Θ hcomp hflip hre
  have hk := hf.isInnerEdge
  have hk' := hf.symm.isInnerEdge
  have hin : ∀ j : ι, T'.IsInnerEdge j ↔ T.IsInnerEdge j := fun j => (hf.isInnerEdge_iff j).symm
  obtain ⟨h1, h2⟩ := hcc.apply_of_forall_isSelfFoldedTriangle hk hk' hf h h'
  have hmut := isQuantumXMutation_of_flip q hk hk' hin (hf.exchangeMatrix_eq h h') (Θ T T') h1 h2
  refine ⟨_, hmut.one_left.2.2.2.2.2.1, fun i hi hne => ?_⟩
  have h3 := hmut.one_left.2.2.2.2.2.2 ⟨i, hi⟩ fun hc => hne (congrArg Subtype.val hc)
  split_ifs with hε
  · exact h3.1 hε
  · exact h3.2 (not_le.mp hε).le

end Torus

section Pentagon

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Value.  In the skew field of fractions of the quantum torus of the fan triangulation of the
pentagon the cluster coordinates of the two diagonals satisfy
`X 5 * X 6 = q ^ (-2) • (X 6 * X 5)`. -/
theorem pentagon_xGen_mul_xGen
    (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (hT : IsFan T)
    (q : Rˣ) :
    T.xGen q 5 * T.xGen q 6 = ((q ^ (-2 : ℤ) : Rˣ) : R) • (T.xGen q 6 * T.xGen q 5) := by
  have h5 : T.IsInnerEdge 5 := (isInnerEdge_iff_of_isFan hT 5).2 (Or.inl rfl)
  have h6 : T.IsInnerEdge 6 := (isInnerEdge_iff_of_isFan hT 6).2 (Or.inr rfl)
  rw [xGen_mul_xGen T q 5 6, pentagon_exchangeMatrix T hT]
  rfl

/-- Value.  The cluster coordinates of the sides of the pentagon, which are boundary edges, are
`1`. -/
theorem pentagon_xGen_eq_one
    (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (hT : IsFan T)
    (q : Rˣ) (i : Fin 7) (h5 : i ≠ 5) (h6 : i ≠ 6) : T.xGen (R := R) q i = 1 :=
  xGen_of_not_isInnerEdge T q fun h => (isInnerEdge_iff_of_isFan hT i).1 h |>.elim h5 h6

/-- Non-example.  The quantum torus of the fan triangulation of the pentagon is not commutative
when `q ^ 4 ≠ 1`: the cluster coordinates of the two diagonals do not commute. -/
theorem pentagon_xGen_not_commute
    (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (hT : IsFan T)
    (q : Rˣ) (hq : q ^ 4 ≠ 1) : T.xGen (R := R) q 5 * T.xGen q 6 ≠ T.xGen q 6 * T.xGen q 5 := by
  intro h
  have h5 : T.IsInnerEdge 5 := (isInnerEdge_iff_of_isFan hT 5).2 (Or.inl rfl)
  have h6 : T.IsInnerEdge 6 := (isInnerEdge_iff_of_isFan hT 6).2 (Or.inr rfl)
  rw [xGen_of_isInnerEdge T q h5, xGen_of_isInnerEdge T q h6] at h
  have h1 : toFractionField (R := R) q T.exchangeForm (e q T.exchangeForm (Pi.single ⟨5, h5⟩ 1)) *
      toFractionField q T.exchangeForm (e q T.exchangeForm (Pi.single ⟨6, h6⟩ 1)) =
      (1 : R) • (toFractionField q T.exchangeForm (e q T.exchangeForm (Pi.single ⟨6, h6⟩ 1)) *
        toFractionField q T.exchangeForm (e q T.exchangeForm (Pi.single ⟨5, h5⟩ 1))) := by
    rw [one_smul]
    exact h
  have h2 := coe_zpow_eq_mul_of_toFractionField_mul_eq_smul h1
  rw [exchangeForm_single_single, exchangeForm_single_single, pentagon_exchangeMatrix T hT,
    pentagon_exchangeMatrix T hT, one_mul] at h2
  have h3 : q ^ (-1 : ℤ) = q ^ (1 : ℤ) := Units.ext h2
  rw [zpow_one, zpow_neg_one] at h3
  refine hq ?_
  have h4 : q ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 1 [← h3]
    exact inv_mul_cancel q
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h4, one_pow]

/-- Value.  The condition on `q` for central `N`-th powers cannot be dropped: in the fan
triangulation of the pentagon the `N`-th power of the cluster coordinate of the diagonal `5`
commutes with the cluster coordinate of the diagonal `6` exactly when `q ^ (2 * N) = 1`. -/
theorem pentagon_xGen_pow_mul_comm_iff
    (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (hT : IsFan T)
    (q : Rˣ) (N : ℕ) :
    T.xGen (R := R) q 5 ^ N * T.xGen q 6 = T.xGen q 6 * T.xGen q 5 ^ N ↔ q ^ (2 * N) = 1 := by
  have h5 : T.IsInnerEdge 5 := (isInnerEdge_iff_of_isFan hT 5).2 (Or.inl rfl)
  have h6 : T.IsInnerEdge 6 := (isInnerEdge_iff_of_isFan hT 6).2 (Or.inr rfl)
  have hN : (Pi.single ⟨5, h5⟩ (N : ℤ) : {i : Fin 7 // T.IsInnerEdge i} → ℤ) =
      (N : ℤ) • Pi.single ⟨5, h5⟩ 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [← zpow_natCast (T.xGen q 5) N, ← zpow_one (T.xGen q 6), xGen_zpow T q h5,
    xGen_zpow T q h6, ← map_mul, ← map_mul, toFractionField_injective.eq_iff]
  change Commute _ _ ↔ _
  rw [commute_e_iff, hN, map_zsmul, AddMonoidHom.smul_apply, map_zsmul,
    (pentagon_exchangeForm T hT h5 h6).1, (pentagon_exchangeForm T hT h5 h6).2, smul_eq_mul,
    smul_eq_mul, mul_neg, mul_one, ← neg_add', ← two_mul, zpow_neg, inv_eq_one, ← Nat.cast_ofNat,
    ← Nat.cast_mul, zpow_natCast]

/-- At a root of unity the quantum binomial theorem has two terms: if `y * x = q ^ 2 • (x * y)`
in an algebra over a domain and `q ^ 2` is a primitive `N`-th root of unity, then
`(x + y) ^ N = x ^ N + y ^ N`. -/
theorem add_pow_of_qcomm_of_isPrimitiveRoot {A : Type*} [Ring A] [Algebra R A] {x y : A}
    (q : Rˣ) (hrel : y * x = ((q : R) ^ 2) • (x * y)) {N : ℕ} (hN : 0 < N)
    (hq : IsPrimitiveRoot ((q : R) ^ 2) N) : (x + y) ^ N = x ^ N + y ^ N := by
  -- the quantum integers `[j]` with `0 < j < N` do not vanish, and `[N] = 0`
  have hint : ∀ j : ℕ, ((q : R) - ((q⁻¹ : Rˣ) : R)) * QuantumGroup.qInt q (j : ℤ) =
      ((q⁻¹ : Rˣ) : R) ^ j * (((q : R) ^ 2) ^ j - 1) := by
    intro j
    have e1 : ((q ^ (j : ℤ) : Rˣ) : R) = (q : R) ^ j := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
    have e2 : ((q ^ (-(j : ℤ)) : Rˣ) : R) = ((q⁻¹ : Rˣ) : R) ^ j := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    have e3 : ((q⁻¹ : Rˣ) : R) ^ j * (q : R) ^ j = 1 := by
      rw [← mul_pow, Units.inv_mul, one_pow]
    rw [QuantumGroup.sub_inv_mul_qInt, e1, e2, ← pow_mul, mul_comm 2 j, pow_mul, mul_sub, mul_one,
      pow_two, ← mul_assoc, e3, one_mul]
  have hne : ∀ j : ℕ, 0 < j → j < N → QuantumGroup.qInt q (j : ℤ) ≠ 0 := by
    intro j hj hjN h0
    have h := hint j
    rw [h0, mul_zero] at h
    have h1 : ((q : R) ^ 2) ^ j - 1 = 0 := by
      rcases mul_eq_zero.mp h.symm with h2 | h2
      · exact absurd h2 (pow_ne_zero _ (Units.ne_zero _))
      · exact h2
    exact hq.pow_ne_one_of_pos_of_lt (Nat.pos_iff_ne_zero.mp hj) hjN (sub_eq_zero.mp h1)
  have hfac : ∀ j : ℕ, j < N → QuantumGroup.qFactorial q j ≠ 0 := by
    intro j
    induction j with
    | zero => intro _; rw [QuantumGroup.qFactorial_zero]; exact one_ne_zero
    | succ j ih =>
      intro hj
      rw [QuantumGroup.qFactorial_succ]
      exact mul_ne_zero (ih (by omega)) (by exact_mod_cast hne (j + 1) (by omega) hj)
  rcases Nat.lt_or_ge 1 N with hN1 | hN1
  · have hq2 : (q : R) ^ 2 ≠ 1 := by
      have h := hq.pow_ne_one_of_pos_of_lt one_ne_zero hN1
      rwa [pow_one] at h
    have hsub : (q : R) - ((q⁻¹ : Rˣ) : R) ≠ 0 := by
      intro h
      apply hq2
      rw [pow_two]
      nth_rewrite 2 [sub_eq_zero.mp h]
      exact Units.mul_inv q
    have hzero : QuantumGroup.qFactorial q N = 0 := by
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      have h := hint (M + 1)
      rw [hq.pow_eq_one, sub_self, mul_zero] at h
      rw [QuantumGroup.qFactorial_succ]
      have h0 : QuantumGroup.qInt q ((M : ℤ) + 1) = 0 := by
        have h' := (mul_eq_zero.mp h).resolve_left hsub
        exact_mod_cast h'
      rw [h0, mul_zero]
    rw [QuantumGroup.add_pow_of_qcomm q hrel N, Finset.sum_eq_add N 0 (by omega)]
    · rw [Nat.sub_self, Nat.mul_zero, pow_zero, one_mul, QuantumGroup.qBinomial_self, one_smul,
        pow_zero, mul_one, Nat.zero_mul, pow_zero, one_mul, QuantumGroup.qBinomial_zero_right,
        one_smul, pow_zero, one_mul, Nat.sub_zero]
    · intro s hs hs'
      rw [Finset.mem_range] at hs
      have hb := QuantumGroup.qBinomial_mul_qFactorial q (show s ≤ N by omega)
      rw [hzero] at hb
      have h0 := (mul_eq_zero.mp hb).resolve_right
        (mul_ne_zero (hfac s (by omega)) (hfac (N - s) (by omega)))
      rw [h0, mul_zero, zero_smul]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · obtain rfl : N = 1 := by omega
    rw [pow_one, pow_one, pow_one]

/-- Value.  The example of Fock and Goncharov at roots of unity.  In the skew field of fractions
of the quantum torus of the fan triangulation of the pentagon, whose lattice is spanned by the
basis weights of the two diagonals, if `q ^ 2` is a primitive `N`-th root of unity then
`(X 5 + X 6) ^ N = X 5 ^ N + X 6 ^ N`. -/
theorem pentagon_add_pow_xGen
    (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (hT : IsFan T)
    (q : Rˣ) {N : ℕ} (hN : 0 < N) (hq : IsPrimitiveRoot ((q : R) ^ 2) N) :
    (T.xGen q 5 + T.xGen q 6) ^ N = T.xGen q 5 ^ N + T.xGen q 6 ^ N := by
  have hrel : T.xGen q 6 * T.xGen q 5 = ((q : R) ^ 2) • (T.xGen q 5 * T.xGen q 6) := by
    rw [pentagon_xGen_mul_xGen T hT q, smul_smul]
    have : (q : R) ^ 2 * ((q ^ (-2 : ℤ) : Rˣ) : R) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
      simp
    rw [this, one_smul]
  exact add_pow_of_qcomm_of_isPrimitiveRoot q hrel hN hq

/-- Value.  In the quantum torus of the fan triangulation of the pentagon the basis vector of
the sum of the basis weights of the two diagonals is the Weyl ordered product
`q • (X 5 * X 6)` of their cluster coordinates. -/
theorem pentagon_toFractionField_e
    (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (hT : IsFan T)
    (q : Rˣ) (h5 : T.IsInnerEdge 5) (h6 : T.IsInnerEdge 6) :
    (toFractionField q T.exchangeForm
        (e q T.exchangeForm (Pi.single ⟨5, h5⟩ 1 + Pi.single ⟨6, h6⟩ 1)) :
      FractionField R q T.exchangeForm) = (q : R) • (T.xGen q 5 * T.xGen q 6) := by
  rw [xGen_of_isInnerEdge T q h5, xGen_of_isInnerEdge T q h6]
  have key := FractionField.toFractionField_e_mul (R := R) (q := q) (ω := T.exchangeForm)
    (Pi.single (⟨5, h5⟩ : {i : Fin 7 // T.IsInnerEdge i}) 1) (Pi.single ⟨6, h6⟩ 1)
  rw [exchangeForm_single_single, pentagon_exchangeMatrix T hT] at key
  have e1 : (if (5 : Fin 7) = 5 ∧ (6 : Fin 7) = 6 then (-1 : ℤ)
      else if (5 : Fin 7) = 6 ∧ (6 : Fin 7) = 5 then 1 else 0) = -1 := by decide
  rw [e1] at key
  refine (?_ : _ = (q : R) • (toFractionField (R := R) q T.exchangeForm
    (e q T.exchangeForm (Pi.single ⟨5, h5⟩ 1)) * toFractionField q T.exchangeForm
    (e q T.exchangeForm (Pi.single ⟨6, h6⟩ 1))))
  rw [key, smul_smul, ← Units.val_mul, zpow_neg_one, mul_inv_cancel, Units.val_one, one_smul]

/-- Value.  The quantum mutation on the pentagon.  For a diagonal exchange of the fan
triangulation in the diagonal `6`, there is an isomorphism `μ` from the skew field of fractions
of the quantum torus of the new seed onto that of the old one with `μ (X' 6) = (X 6)⁻¹` and
`μ (X' 5) = X 5 * (1 + q X 6)`; for a diagonal exchange in the diagonal `5`, there is one with
`μ (X' 5) = (X 5)⁻¹` and `μ (X' 6) = X 6 * (1 + q (X 5)⁻¹)⁻¹`. -/
theorem pentagon_exists_algEquiv_xGen
    (T T' : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (hT : IsFan T)
    (q : Rˣ) :
    (T.IsFlip T' 6 →
      ∃ μ : FractionField R q T'.exchangeForm ≃ₐ[R] FractionField R q T.exchangeForm,
        μ (T'.xGen q 6) = (T.xGen q 6)⁻¹ ∧
          μ (T'.xGen q 5) = T.xGen q 5 * (1 + (q : R) • T.xGen q 6)) ∧
      (T.IsFlip T' 5 →
        ∃ μ : FractionField R q T'.exchangeForm ≃ₐ[R] FractionField R q T.exchangeForm,
          μ (T'.xGen q 5) = (T.xGen q 5)⁻¹ ∧
            μ (T'.xGen q 6) = T.xGen q 6 * (1 + (q : R) • (T.xGen q 5)⁻¹)⁻¹) := by
  have h5 : T.IsInnerEdge 5 := (isInnerEdge_iff_of_isFan hT 5).2 (Or.inl rfl)
  have h6 : T.IsInnerEdge 6 := (isInnerEdge_iff_of_isFan hT 6).2 (Or.inr rfl)
  have e56 : T.exchangeMatrix 5 6 = -1 := (pentagon_exchangeMatrix T hT 5 6).trans (by decide)
  have e65 : T.exchangeMatrix 6 5 = 1 := (pentagon_exchangeMatrix T hT 6 5).trans (by decide)
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · obtain ⟨μ, h1, h2⟩ := exists_algEquiv_xGen_of_isFlip (R := R) hf
      (fun a b c hs => absurd hs (pentagon_not_isSelfFoldedTriangle T a b c))
      (fun a b c hs => absurd hs (pentagon_not_isSelfFoldedTriangle T' a b c)) q
    refine ⟨μ, h1, ?_⟩
    rw [h2 5 h5 (by decide), e56]
    simp
  · obtain ⟨μ, h1, h2⟩ := exists_algEquiv_xGen_of_isFlip (R := R) hf
      (fun a b c hs => absurd hs (pentagon_not_isSelfFoldedTriangle T a b c))
      (fun a b c hs => absurd hs (pentagon_not_isSelfFoldedTriangle T' a b c)) q
    refine ⟨μ, h1, ?_⟩
    rw [h2 6 h6 (by decide), e65]
    simp

end Pentagon

end Seed

section CoordinateChange

/-- A family of Chekhov–Fock coordinate changes exists for the triangulations of every Farey
set, over every commutative domain and for every unit `κ`. -/
theorem exists_isCoordinateChange {X : Type*} [TopologicalSpace X] {G : Type*} {C : Type*}
    [Group G] [CircularOrder C] [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E]
    [SimplyConnectedSpace E] {p : E → X} {cusp : C → Filter E} (n : ℕ) (R : Type*) [CommRing R]
    [IsDomain R]
    (κ : Rˣ) :
    ∃ Θ : ∀ T T' : IdealTriangulation G p cusp (Fin n),
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ, IsCoordinateChange κ Θ := by
  by_cases hne : Nonempty (IdealTriangulation G p cusp (Fin n))
  swap
  · exact ⟨fun T => (hne ⟨T⟩).elim, fun T => (hne ⟨T⟩).elim, fun T => (hne ⟨T⟩).elim,
      fun T => (hne ⟨T⟩).elim, fun T => (hne ⟨T⟩).elim⟩
  obtain ⟨T₁⟩ := hne
  have := T₁.isFareyAction
  obtain ⟨Θ, ⟨h1, h2, h3⟩, -⟩ :=
    existsUnique_innerCoordinateChange (G := G) (p := p) (cusp := cusp) (ι := Fin n) (R := R) κ
  exact ⟨Θ, isCoordinateChange_of_innerFlipHom κ Θ h1 h2 h3⟩

variable {X : Type*} [TopologicalSpace X] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → X} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
  [IsDomain R] {κ : Rˣ}
  {Θ Θ' : ∀ T T' : IdealTriangulation G p cusp ι,
    T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}

/-- Going to another triangulation and back by a family of coordinate changes is the identity. -/
theorem apply_apply_of_isCoordinateChange (hΘ : IsCoordinateChange κ Θ)
    (T T' : IdealTriangulation G p cusp ι) (x : T.InnerFractionAlgebra R κ) :
    Θ T T' (Θ T' T x) = x :=
  (hΘ.2.1 T T' T x).symm.trans (hΘ.1 T x)

/-- In a family of coordinate changes, the coordinate change from `T` to `T'` is the inverse of
the one from `T'` to `T`. -/
theorem symm_eq_of_isCoordinateChange (hΘ : IsCoordinateChange κ Θ)
    (T T' : IdealTriangulation G p cusp ι) : (Θ T T').symm = Θ T' T := by
  ext x
  apply (Θ T T').injective
  rw [AlgEquiv.apply_symm_apply, apply_apply_of_isCoordinateChange hΘ]

variable {T T' : IdealTriangulation G p cusp ι} {i h : ι}

/-- The coordinate change of a diagonal exchange in the edge `i` matches the generators of an
edge that has no corner with `i`. -/
theorem apply_innerFractionGen_of_cornerCount_eq_zero (hΘ : IsCoordinateChange κ Θ)
    (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i) (hh : T.IsInnerEdge h)
    (hh' : T'.IsInnerEdge h) (hne : h ≠ i) (h1 : T.cornerCount h i = 0)
    (h2 : T.cornerCount i h = 0) :
    Θ T T' (T'.innerFractionGen κ h hh') = T.innerFractionGen κ h hh := by
  have h0 : T.adjacency h i = 0 := by
    unfold adjacency
    rw [h1, h2, sub_self]
  exact ((hΘ.2.2.2 T T' i hi hi' hf).2 h hh hh' hne).2.2.1 h0 h2

/-- The coordinate change of a diagonal exchange in the edge `i`, on the generator of an edge
`h` with adjacency number `1`: one factor `1 + κ Y i`. -/
theorem apply_innerFractionGen_of_adjacency_eq_one (hΘ : IsCoordinateChange κ Θ)
    (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i) (hh : T.IsInnerEdge h)
    (hh' : T'.IsInnerEdge h) (hne : h ≠ i) (h1 : T.adjacency h i = 1) :
    Θ T T' (T'.innerFractionGen κ h hh') =
      (1 + (κ : R) • T.innerFractionGen κ i hi) * T.innerFractionGen κ h hh := by
  have key := ((hΘ.2.2.2 T T' i hi hi' hf).2 h hh hh' hne).1 (by rw [h1]; exact zero_lt_one)
  rw [key, h1]
  simp

/-- The coordinate change of a diagonal exchange in the edge `i`, on the generator of an edge
`h` with adjacency number `-1`: the inverse of one factor `1 + κ (Y i)⁻¹`. -/
theorem apply_innerFractionGen_of_adjacency_eq_neg_one (hΘ : IsCoordinateChange κ Θ)
    (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i) (hh : T.IsInnerEdge h)
    (hh' : T'.IsInnerEdge h) (hne : h ≠ i) (h1 : T.adjacency h i = -1) :
    Θ T T' (T'.innerFractionGen κ h hh') =
      (1 + (κ : R) • (T.innerFractionGen κ i hi)⁻¹)⁻¹ * T.innerFractionGen κ h hh := by
  have key := ((hΘ.2.2.2 T T' i hi hi' hf).2 h hh hh' hne).2.1 (by rw [h1]; decide)
  rw [key, h1]
  simp

/-- The coordinate change of a diagonal exchange in the edge `i`, on the generator of an edge
`h` with adjacency number `2`: the two factors `1 + κ Y i` and `1 + κ ^ 3 Y i`. -/
theorem apply_innerFractionGen_of_adjacency_eq_two (hΘ : IsCoordinateChange κ Θ)
    (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i) (hh : T.IsInnerEdge h)
    (hh' : T'.IsInnerEdge h) (hne : h ≠ i) (h2 : T.adjacency h i = 2) :
    Θ T T' (T'.innerFractionGen κ h hh') =
      (1 + (κ : R) • T.innerFractionGen κ i hi) *
        (1 + (κ : R) ^ 3 • T.innerFractionGen κ i hi) * T.innerFractionGen κ h hh := by
  have key := ((hΘ.2.2.2 T T' i hi hi' hf).2 h hh hh' hne).1 (by rw [h2]; decide)
  rw [key, h2]
  have t : (2 : ℤ).toNat = 2 := rfl
  rw [t]
  simp [List.range_succ]

/-- The coordinate change of a diagonal exchange in the edge `i`, on the generator of an edge
`h` with adjacency number `-2`: the inverse of the two factors `1 + κ (Y i)⁻¹` and
`1 + κ ^ 3 (Y i)⁻¹`. -/
theorem apply_innerFractionGen_of_adjacency_eq_neg_two (hΘ : IsCoordinateChange κ Θ)
    (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i) (hh : T.IsInnerEdge h)
    (hh' : T'.IsInnerEdge h) (hne : h ≠ i) (h2 : T.adjacency h i = -2) :
    Θ T T' (T'.innerFractionGen κ h hh') =
      ((1 + (κ : R) • (T.innerFractionGen κ i hi)⁻¹) *
        (1 + (κ : R) ^ 3 • (T.innerFractionGen κ i hi)⁻¹))⁻¹ * T.innerFractionGen κ h hh := by
  have key := ((hΘ.2.2.2 T T' i hi hi' hf).2 h hh hh' hne).2.1 (by rw [h2]; decide)
  rw [key, h2]
  have t : (- -2 : ℤ).toNat = 2 := rfl
  rw [t]
  simp [List.range_succ]

/-- The classical case `κ = 1`: the coordinate change of a diagonal exchange in the edge `i`
multiplies the coordinate of any other inner edge `h` by `1 + Y i` once for every corner from
`h` to `i` and divides it by `1 + (Y i)⁻¹` once for every corner from `i` to `h`, as the shear
coordinates of Thurston change.  All the cases of Bonahon and Liu are in this one formula: an
edge that is two adjacent sides of the square is multiplied by
`(1 + Y i) * (1 + (Y i)⁻¹)⁻¹ = Y i`. -/
theorem apply_innerFractionGen_of_one
    {Θ₁ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R 1 ≃ₐ[R] T.InnerFractionAlgebra R 1}
    (hΘ : IsCoordinateChange 1 Θ₁) (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i)
    (hi' : T'.IsInnerEdge i) (hh : T.IsInnerEdge h) (hh' : T'.IsInnerEdge h) (hne : h ≠ i) :
    Θ₁ T T' (T'.innerFractionGen 1 h hh') =
      (1 + T.innerFractionGen 1 i hi) ^ T.cornerCount h i *
        ((1 + (T.innerFractionGen 1 i hi)⁻¹) ^ T.cornerCount i h)⁻¹ *
          T.innerFractionGen 1 h hh := by
  have := T.isFareyAction
  obtain ⟨-, hrest⟩ := hΘ.2.2.2 T T' i hi hi' hf
  obtain ⟨c1, c2, c3, c4⟩ := hrest h hh hh' hne
  obtain ⟨p1, p2, p3⟩ := hf.cornerCount_of_adjacency h
  have hσ : T.adjacency h i = (T.cornerCount h i : ℤ) - T.cornerCount i h := rfl
  have key : ∀ (n : ℕ) (y : T.InnerFractionAlgebra R 1),
      ((List.range n).map fun k : ℕ => 1 + ((1 : Rˣ) : R) ^ (2 * k + 1) • y).prod =
        (1 + y) ^ n := by
    intro n y
    simp
  rcases lt_trichotomy (T.adjacency h i) 0 with hlt | heq | hgt
  · have hb := p2 hlt
    have ha : T.cornerCount h i = 0 := by omega
    have hn : (-T.adjacency h i).toNat = T.cornerCount i h := by omega
    rw [c2 hlt, key, ha, hn, pow_zero, one_mul]
  · rcases p3 heq with hb | hb
    · have ha : T.cornerCount h i = 0 := by omega
      rw [c3 heq hb, ha, hb, pow_zero, pow_zero, inv_one, one_mul, one_mul]
    · have ha : T.cornerCount h i = 1 := by omega
      have hY := innerFractionGen_ne_zero (1 : Rˣ) T i hi
      have h1 : 1 + (T.innerFractionGen (R := R) 1 i hi)⁻¹ ≠ 0 := by
        intro h0
        have h2 : (1 : R) • (1 : T.InnerFractionAlgebra R 1) +
            (1 : R) • T.innerFractionGen 1 i hi + (0 : R) • T.innerFractionGen 1 i hi ^ 2 = 0 := by
          rw [one_smul, one_smul, zero_smul, add_zero]
          have h3 := congrArg (fun x => T.innerFractionGen (R := R) 1 i hi * x) h0
          simp only [mul_add, mul_one, mul_inv_cancel₀ hY, mul_zero] at h3
          rw [add_comm]
          exact h3
        exact one_ne_zero (innerFractionGen_quadratic 1 T i hi _ _ _ h2).1
      have h4 : (1 + T.innerFractionGen (R := R) 1 i hi) *
          (1 + (T.innerFractionGen (R := R) 1 i hi)⁻¹)⁻¹ = T.innerFractionGen 1 i hi := by
        rw [mul_inv_eq_iff_eq_mul₀ h1, mul_add, mul_one, mul_inv_cancel₀ hY, add_comm]
      rw [c4 heq (by omega), ha, hb, pow_one, pow_one, h4]
  · have hb := p1 hgt
    have ha : (T.adjacency h i).toNat = T.cornerCount h i := by omega
    rw [c1 hgt, key, ha, hb, pow_zero, inv_one, mul_one]

/-- The relations decide which sides get the factor `1 + κ Y i`.  Let `h₁` and `h₂` be inner
edges with `σ h₁ i = 1` and `σ h₂ i = -1`, for instance two sides of the square of the exchange,
one on either side of the diagonal: a family of coordinate changes multiplies `Y h₁` by
`1 + κ Y i` and `Y h₂` by `(1 + κ (Y i)⁻¹)⁻¹`.  If `κ ^ 4 ≠ 1`, the two factors cannot be
exchanged: no homomorphism of algebras multiplies `Y h₁` by the factor of `Y h₂` and `Y h₂` by
the factor of `Y h₁`. -/
theorem not_exists_algHom_of_factors_exchanged (hΘ : IsCoordinateChange κ Θ)
    (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i) {h₁ h₂ : ι}
    (hh₁ : T.IsInnerEdge h₁) (hh₁' : T'.IsInnerEdge h₁) (hh₂ : T.IsInnerEdge h₂)
    (hh₂' : T'.IsInnerEdge h₂) (n₁ : h₁ ≠ i) (n₂ : h₂ ≠ i) (s₁ : T.adjacency h₁ i = 1)
    (s₂ : T.adjacency h₂ i = -1) (hκ : (κ : R) ^ 4 ≠ 1) :
    ¬ ∃ Ψ : T'.InnerFractionAlgebra R κ →ₐ[R] T.InnerFractionAlgebra R κ,
      Ψ (T'.innerFractionGen κ h₁ hh₁') =
        Θ T T' (T'.innerFractionGen κ h₂ hh₂') * (T.innerFractionGen κ h₂ hh₂)⁻¹ *
          T.innerFractionGen κ h₁ hh₁ ∧
      Ψ (T'.innerFractionGen κ h₂ hh₂') =
        Θ T T' (T'.innerFractionGen κ h₁ hh₁') * (T.innerFractionGen κ h₁ hh₁)⁻¹ *
          T.innerFractionGen κ h₂ hh₂ := by
  rintro ⟨Ψ, e1, e2⟩
  rw [apply_innerFractionGen_of_adjacency_eq_neg_one hΘ hf hi hi' hh₂ hh₂' n₂ s₂,
    mul_inv_cancel_right₀ (innerFractionGen_ne_zero κ T h₂ hh₂)] at e1
  rw [apply_innerFractionGen_of_adjacency_eq_one hΘ hf hi hi' hh₁ hh₁' n₁ s₁,
    mul_inv_cancel_right₀ (innerFractionGen_ne_zero κ T h₁ hh₁)] at e2
  refine hκ (Skein.pow_four_eq_one_of_factors_exchanged Ψ κ (κ ^ (2 * T.adjacency h₁ h₂))
    (κ ^ (2 * T'.adjacency h₁ h₂)) (innerFractionGen_quadratic κ T i hi)
    (innerFractionGen_ne_zero κ T h₁ hh₁) (innerFractionGen_ne_zero κ T h₂ hh₂)
    (innerFractionGen_ne_zero κ T' h₁ hh₁') ?_ ?_
    (innerFractionGen_mul_comm κ T h₁ h₂ hh₁ hh₂)
    (innerFractionGen_mul_comm κ T' h₁ h₂ hh₁' hh₂') e1 e2)
  · rw [innerFractionGen_mul_comm κ T h₁ i hh₁ hi, s₁]
    norm_num
  · rw [innerFractionGen_mul_comm κ T i h₂ hi hh₂, T.adjacency_antisymm i h₂, s₂]
    norm_num

/-- No family of coordinate changes matches the generators of the exchanged edge: a family that
sends `Y i` to `Y i` on a diagonal exchange in `i` is not one. -/
theorem not_isCoordinateChange_of_apply_eq (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i)
    (hi' : T'.IsInnerEdge i)
    (h : Θ T T' (T'.innerFractionGen κ i hi') = T.innerFractionGen κ i hi) :
    ¬ IsCoordinateChange κ Θ := by
  intro hΘ
  have h1 := (hΘ.2.2.2 T T' i hi hi' hf).1
  rw [h] at h1
  exact inv_innerFractionGen_ne κ T i hi h1.symm

/-- A family that fails: a family of coordinate changes preceded by automorphisms that invert
the generator of an exchanged edge is not a family of coordinate changes. -/
theorem not_isCoordinateChange_trans (hΘ : IsCoordinateChange κ Θ) (hf : T.IsFlip T' i)
    (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i)
    (c : ∀ S : IdealTriangulation G p cusp ι,
      S.InnerFractionAlgebra R κ ≃ₐ[R] S.InnerFractionAlgebra R κ)
    (hc : c T' (T'.innerFractionGen κ i hi') = (T'.innerFractionGen κ i hi')⁻¹) :
    ¬ IsCoordinateChange κ fun S S' => (c S').trans (Θ S S') := by
  refine not_isCoordinateChange_of_apply_eq hf hi hi' ?_
  change Θ T T' (c T' (T'.innerFractionGen κ i hi')) = _
  rw [hc, map_inv₀, (hΘ.2.2.2 T T' i hi hi' hf).1, inv_inv]

/-- Two families of coordinate changes agree on every diagonal exchange: the formulas determine
the isomorphism. -/
theorem eq_of_isCoordinateChange (hΘ : IsCoordinateChange κ Θ)
    (hΘ' : IsCoordinateChange κ Θ') (hf : T.IsFlip T' i) : Θ T T' = Θ' T T' := by
  have := T.isFareyAction
  have hi : T.IsInnerEdge i := hf.isInnerEdge
  have hi' : T'.IsInnerEdge i := hf.symm.isInnerEdge
  obtain ⟨a1, a2⟩ := hΘ.2.2.2 T T' i hi hi' hf
  obtain ⟨b1, b2⟩ := hΘ'.2.2.2 T T' i hi hi' hf
  have : Fintype {i : ι // T'.IsInnerEdge i} := Fintype.ofFinite _
  have key : (Θ T T' : T'.InnerFractionAlgebra R κ →ₐ[R] T.InnerFractionAlgebra R κ) =
      (Θ' T T' : T'.InnerFractionAlgebra R κ →ₐ[R] T.InnerFractionAlgebra R κ) := by
    refine Skein.QuantumTorus.FractionField.algHom_ext_single ?_
    rintro ⟨h, hh'⟩
    change Θ T T' (T'.innerFractionGen κ h hh') = Θ' T T' (T'.innerFractionGen κ h hh')
    by_cases hne : h = i
    · subst hne
      rw [a1, b1]
    · have hh : T.IsInnerEdge h := (hf.isInnerEdge_iff h).2 hh'
      obtain ⟨a3, a4, a5, a6⟩ := a2 h hh hh' hne
      obtain ⟨b3, b4, b5, b6⟩ := b2 h hh hh' hne
      rcases lt_trichotomy 0 (T.adjacency h i) with h0 | h0 | h0
      · rw [a3 h0, b3 h0]
      · by_cases hc : T.cornerCount i h = 0
        · rw [a5 h0.symm hc, b5 h0.symm hc]
        · rw [a6 h0.symm hc, b6 h0.symm hc]
      · rw [a4 h0, b4 h0]
  exact AlgEquiv.coe_toAlgHom_injective key

/-- Going back from a re-indexed triangulation, a family of coordinate changes sends the
generator of the edge `α i` of `T` to the generator of the edge `i` of `T.reindex α`. -/
theorem apply_innerFractionGen_of_reindex (hΘ : IsCoordinateChange κ Θ)
    (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (i : ι) (hi : T.IsInnerEdge (α i))
    (hi' : (T.reindex α).IsInnerEdge i) :
    Θ (T.reindex α) T (T.innerFractionGen κ (α i) hi) =
      (T.reindex α).innerFractionGen κ i hi' := by
  rw [← hΘ.2.2.1 T α i hi hi', apply_apply_of_isCoordinateChange hΘ]

/-- Two families of coordinate changes agree on every re-indexing: the values on the generators
determine the isomorphism. -/
theorem eq_of_isCoordinateChange_reindex (hΘ : IsCoordinateChange κ Θ)
    (hΘ' : IsCoordinateChange κ Θ') (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) :
    Θ T (T.reindex α) = Θ' T (T.reindex α) := by
  have : Fintype {i : ι // (T.reindex α).IsInnerEdge i} := Fintype.ofFinite _
  have key : (Θ T (T.reindex α) :
      (T.reindex α).InnerFractionAlgebra R κ →ₐ[R] T.InnerFractionAlgebra R κ) =
      (Θ' T (T.reindex α) :
        (T.reindex α).InnerFractionAlgebra R κ →ₐ[R] T.InnerFractionAlgebra R κ) := by
    refine Skein.QuantumTorus.FractionField.algHom_ext_single ?_
    rintro ⟨h, hh'⟩
    have hh : T.IsInnerEdge (α h) := (isInnerEdge_reindex_iff T α h).1 hh'
    exact (hΘ.2.2.1 T α h hh hh').trans (hΘ'.2.2.1 T α h hh hh').symm
  exact AlgEquiv.coe_toAlgHom_injective key

/-- The fraction algebra on the inner edges of a triangulation has an automorphism that inverts
every generator. -/
theorem exists_algEquiv_apply_innerFractionGen_eq_inv (S : IdealTriangulation G p cusp ι) (κ : Rˣ) :
    ∃ c : S.InnerFractionAlgebra R κ ≃ₐ[R] S.InnerFractionAlgebra R κ,
      ∀ (i : ι) (hi : S.IsInnerEdge i),
        c (S.innerFractionGen κ i hi) = (S.innerFractionGen κ i hi)⁻¹ := by
  have key : ∀ a : {i : ι // S.IsInnerEdge i} → ℤ,
      Skein.QuantumTorus.FractionField.monomialEquiv (R := R) (q := κ) (ω := S.edgeFormInner)
        (ω' := S.edgeFormInner) (AddEquiv.neg _)
        (fun a b => by rw [AddEquiv.neg_apply, AddEquiv.neg_apply, map_neg, map_neg,
          AddMonoidHom.neg_apply, neg_neg])
        (Skein.QuantumTorus.toFractionField κ S.edgeFormInner
          (Skein.QuantumTorus.e κ S.edgeFormInner a)) =
      (Skein.QuantumTorus.toFractionField κ S.edgeFormInner
        (Skein.QuantumTorus.e κ S.edgeFormInner a))⁻¹ := by
    intro a
    rw [Skein.QuantumTorus.FractionField.monomialEquiv_e,
      Skein.QuantumTorus.FractionField.inv_toFractionField_e, edgeFormInner_apply, edgeForm_self,
      zpow_zero, Units.val_one, one_smul]
    rfl
  exact ⟨_, fun i hi => key _⟩

/-- The clause on re-indexings does not follow from the others. On a surface with boundary,
that is, when some triangulation has an inner edge `i` and a boundary edge `j`, every family of
coordinate changes `Θ` can be altered into a family `Θ'` that is still the identity on each
triangulation, compatible with composition and equal to `Θ` on every diagonal exchange, and yet
is not a family of coordinate changes: it inverts a generator on the re-indexing that exchanges
`i` and `j`. -/
theorem exists_not_isCoordinateChange_of_isFlip_eq (hΘ : IsCoordinateChange κ Θ)
    (T₀ : IdealTriangulation G p cusp ι) {i j : ι} (hi : T₀.IsInnerEdge i)
    (hj : ¬ T₀.IsInnerEdge j) :
    ∃ Θ' : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ,
      (∀ (T : IdealTriangulation G p cusp ι) (x : T.InnerFractionAlgebra R κ), Θ' T T x = x) ∧
      (∀ (T T' T'' : IdealTriangulation G p cusp ι) (x : T''.InnerFractionAlgebra R κ),
        Θ' T T'' x = Θ' T T' (Θ' T' T'' x)) ∧
      (∀ (T T' : IdealTriangulation G p cusp ι) (k : ι), T.IsFlip T' k → Θ' T T' = Θ T T') ∧
      ¬ IsCoordinateChange κ Θ' := by
  classical
  have := T₀.isFareyAction
  obtain ⟨a, ha⟩ := exists_algEquiv_apply_innerFractionGen_eq_inv (R := R) T₀ κ
  let φ : ∀ S : IdealTriangulation G p cusp ι,
      S.InnerFractionAlgebra R κ ≃ₐ[R] S.InnerFractionAlgebra R κ := fun S =>
    if S.IsInnerEdge i then (Θ T₀ S).trans (a.trans (Θ S T₀)) else AlgEquiv.refl
  have φpos : ∀ S : IdealTriangulation G p cusp ι, S.IsInnerEdge i →
      ∀ x, φ S x = Θ S T₀ (a (Θ T₀ S x)) := by
    intro S hS x
    simp only [φ, if_pos hS]
    rfl
  have φneg : ∀ S : IdealTriangulation G p cusp ι, ¬ S.IsInnerEdge i → ∀ x, φ S x = x := by
    intro S hS x
    simp only [φ, if_neg hS]
    rfl
  have φneg' : ∀ S : IdealTriangulation G p cusp ι, ¬ S.IsInnerEdge i →
      ∀ x, (φ S).symm x = x := by
    intro S hS x
    apply (φ S).injective
    rw [AlgEquiv.apply_symm_apply, φneg S hS]
  refine ⟨fun S S' => (φ S').symm.trans ((Θ S S').trans (φ S)), fun T x => ?_,
    fun T T' T'' x => ?_, fun T T' k hf => ?_, fun hΘ' => ?_⟩
  · change φ T (Θ T T ((φ T).symm x)) = x
    rw [hΘ.1, AlgEquiv.apply_symm_apply]
  · change φ T (Θ T T'' ((φ T'').symm x)) =
      φ T (Θ T T' ((φ T').symm (φ T' (Θ T' T'' ((φ T'').symm x)))))
    rw [AlgEquiv.symm_apply_apply, ← hΘ.2.1]
  · ext x
    change φ T (Θ T T' ((φ T').symm x)) = Θ T T' x
    by_cases hT : T.IsInnerEdge i
    · have hT' : T'.IsInnerEdge i := (hf.isInnerEdge_iff i).1 hT
      have e : ∀ y, φ T (Θ T T' y) = Θ T T' (φ T' y) := by
        intro y
        rw [φpos T hT, φpos T' hT', ← hΘ.2.1, ← hΘ.2.1]
      rw [e, AlgEquiv.apply_symm_apply]
    · have hT' : ¬ T'.IsInnerEdge i := fun h => hT ((hf.isInnerEdge_iff i).2 h)
      rw [φneg T hT, φneg' T' hT']
  · have h1 : T₀.IsInnerEdge (Equiv.swap i j j) := by rw [Equiv.swap_apply_right]; exact hi
    have h1' : (T₀.reindex (Equiv.swap i j)).IsInnerEdge j :=
      (isInnerEdge_reindex_iff T₀ _ j).2 h1
    have hP : ¬ (T₀.reindex (Equiv.swap i j)).IsInnerEdge i := by
      rw [isInnerEdge_reindex_iff, Equiv.swap_apply_left]
      exact hj
    have e1 := hΘ'.2.2.1 T₀ (Equiv.swap i j) j h1 h1'
    change φ T₀ (Θ T₀ (T₀.reindex (Equiv.swap i j))
      ((φ (T₀.reindex (Equiv.swap i j))).symm
        ((T₀.reindex (Equiv.swap i j)).innerFractionGen κ j h1'))) = _ at e1
    rw [φneg' _ hP, hΘ.2.2.1 T₀ _ j h1 h1', φpos T₀ hi, hΘ.1, hΘ.1, ha] at e1
    exact inv_innerFractionGen_ne κ T₀ _ h1 e1

/-- The family is unique: two families of coordinate changes are equal, because the diagonal
exchanges and the re-indexings lead from any triangulation to any other. -/
theorem isCoordinateChange_unique (hΘ : IsCoordinateChange κ Θ)
    (hΘ' : IsCoordinateChange κ Θ') : Θ = Θ' := by
  by_cases hne : Nonempty (IdealTriangulation G p cusp ι)
  swap
  · funext T
    exact (hne ⟨T⟩).elim
  obtain ⟨T₁⟩ := hne
  have := T₁.isFareyAction
  obtain ⟨Θ₀, ⟨c1, c2, c3⟩, huniq⟩ :=
    existsUnique_innerCoordinateChange (G := G) (p := p) (cusp := cusp) (ι := ι) (R := R) κ
  have h0 : IsCoordinateChange κ Θ₀ := isCoordinateChange_of_innerFlipHom κ Θ₀ c1 c2 c3
  have key : ∀ Ψ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ,
      IsCoordinateChange κ Ψ → Ψ = Θ₀ := by
    intro Ψ hΨ
    refine huniq Ψ ⟨fun T T' T'' x => (hΨ.2.1 T T' T'' x).symm, fun T T' i h x => ?_,
      fun T α x => ?_⟩
    · rw [eq_of_isCoordinateChange hΨ h0 h]
      exact c2 T T' i h x
    · rw [eq_of_isCoordinateChange_reindex hΨ h0 T α]
      exact c3 T α x
  rw [key Θ hΘ, key Θ' hΘ']

/-- **The theorem of Chekhov–Fock and Liu** (Bonahon–Liu, Theorem 23): for the triangulations
of every Farey set there is exactly one family of coordinate changes, over every commutative
domain and for every unit `κ`. -/
theorem existsUnique_isCoordinateChange {X : Type*} [TopologicalSpace X] {G : Type*} {C : Type*}
    [Group G] [CircularOrder C] [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E]
    [SimplyConnectedSpace E] {p : E → X} {cusp : C → Filter E} (n : ℕ) (R : Type*) [CommRing R]
    [IsDomain R]
    (κ : Rˣ) :
    ∃! Θ : ∀ T T' : IdealTriangulation G p cusp (Fin n),
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ, IsCoordinateChange κ Θ := by
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange (G := G) (p := p) (cusp := cusp) n R κ
  exact ⟨Θ, hΘ, fun Θ' hΘ' => isCoordinateChange_unique hΘ' hΘ⟩

end CoordinateChange

section Square

variable {X : Type*} [TopologicalSpace X] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → X} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
  [IsDomain R] {κ : Rˣ}
  {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
    T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}
  {T T' : IdealTriangulation G p cusp ι} {i h : ι} {v₁ v₂ v₃ v₄ : C}

omit [Fintype ι] in
/-- The adjacency number of an edge `h` with the diagonal `i` of a square `v₁ v₂ v₃ v₄`, and the
number of corners from `i` to `h`, read on the sides of the square: the sides `v₂ v₃` and
`v₄ v₁`, which come before the diagonal counterclockwise around their common vertex, count `1`,
and the sides `v₁ v₂` and `v₃ v₄`, which come after it, count `-1`; the corners from `i` to `h`
are those at the sides `v₁ v₂` and `v₃ v₄`. -/
theorem adjacency_cornerCount_of_isLiftedSquare (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hl : T.label s(v₂, v₄) = some i) {a b c d : ι} (ha : T.label s(v₁, v₂) = some a)
    (hb : T.label s(v₂, v₃) = some b) (hc : T.label s(v₃, v₄) = some c)
    (hd : T.label s(v₄, v₁) = some d) (h : ι) :
    T.adjacency h i = ((if h = b then 1 else 0) + (if h = d then 1 else 0) : ℤ) -
        ((if h = a then 1 else 0) + (if h = c then 1 else 0)) ∧
      T.cornerCount i h = (if h = a then 1 else 0) + (if h = c then 1 else 0) := by
  have := T.isFareyAction
  refine ⟨?_, hq.cornerCount_left hl ha hc h⟩
  unfold adjacency
  rw [hq.cornerCount_right hl hb hd h, hq.cornerCount_left hl ha hc h]
  push_cast
  rfl

/-- Bonahon–Liu, Theorem 23 (c), the edges away from the square: the coordinate change of a
diagonal exchange in the edge `i`, inside the square `v₁ v₂ v₃ v₄` with diagonal `v₂ v₄`,
matches the generators of an edge `h` that is not a side of the square. -/
theorem apply_innerFractionGen_of_not_side (hΘ : IsCoordinateChange κ Θ) (hf : T.IsFlip T' i)
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hl : T.label s(v₂, v₄) = some i)
    (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i) (hh : T.IsInnerEdge h)
    (hh' : T'.IsInnerEdge h) (hne : h ≠ i) (n1 : T.label s(v₁, v₂) ≠ some h)
    (n2 : T.label s(v₂, v₃) ≠ some h) (n3 : T.label s(v₃, v₄) ≠ some h)
    (n4 : T.label s(v₄, v₁) ≠ some h) :
    Θ T T' (T'.innerFractionGen κ h hh') = T.innerFractionGen κ h hh := by
  have := T.isFareyAction
  obtain ⟨a, ha⟩ := T.isEdge_iff_exists.mp hq.2.2.1
  obtain ⟨b, hb⟩ := T.isEdge_iff_exists.mp hq.2.2.2.1
  obtain ⟨c, hc⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.1
  obtain ⟨d, hd⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.2.1
  have e1 : h ≠ a := fun e => n1 (by rw [ha, e])
  have e2 : h ≠ b := fun e => n2 (by rw [hb, e])
  have e3 : h ≠ c := fun e => n3 (by rw [hc, e])
  have e4 : h ≠ d := fun e => n4 (by rw [hd, e])
  refine apply_innerFractionGen_of_cornerCount_eq_zero hΘ hf hi hi' hh hh' hne ?_ ?_
  · rw [hq.cornerCount_right hl hb hd h, if_neg e2, if_neg e4]
  · rw [hq.cornerCount_left hl ha hc h, if_neg e1, if_neg e3]

/-- Case 1 of Bonahon and Liu, the factor: if exactly one side of the square is a lift of the
edge `h`, and it is the side `v₂ v₃`, which comes before the diagonal `v₂ v₄` counterclockwise
around `v₂`, then the coordinate change sends `Y h` to `(1 + κ Y i) Y h`. -/
theorem apply_innerFractionGen_of_side_before (hΘ : IsCoordinateChange κ Θ)
    (hf : T.IsFlip T' i) (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hl : T.label s(v₂, v₄) = some i)
    (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i) (hh : T.IsInnerEdge h)
    (hh' : T'.IsInnerEdge h) (n1 : T.label s(v₁, v₂) ≠ some h)
    (s2 : T.label s(v₂, v₃) = some h) (n3 : T.label s(v₃, v₄) ≠ some h)
    (n4 : T.label s(v₄, v₁) ≠ some h) :
    Θ T T' (T'.innerFractionGen κ h hh') =
      (1 + (κ : R) • T.innerFractionGen κ i hi) * T.innerFractionGen κ h hh := by
  have := T.isFareyAction
  obtain ⟨a, ha⟩ := T.isEdge_iff_exists.mp hq.2.2.1
  obtain ⟨c, hc⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.1
  obtain ⟨d, hd⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.2.1
  have e1 : h ≠ a := fun e => n1 (by rw [ha, e])
  have e3 : h ≠ c := fun e => n3 (by rw [hc, e])
  have e4 : h ≠ d := fun e => n4 (by rw [hd, e])
  have hne : h ≠ i := fun e => (hf.label_side_ne hq hl).2.1 (by rw [s2, e])
  refine apply_innerFractionGen_of_adjacency_eq_one hΘ hf hi hi' hh hh' hne ?_
  rw [(adjacency_cornerCount_of_isLiftedSquare hq hl ha s2 hc hd h).1, if_pos rfl, if_neg e1,
    if_neg e3, if_neg e4]
  norm_num

/-- Case 1 of Bonahon and Liu, the inverse factor: if exactly one side of the square is a lift
of the edge `h`, and it is the side `v₁ v₂`, which comes after the diagonal `v₂ v₄`
counterclockwise around `v₂`, then the coordinate change sends `Y h` to
`(1 + κ (Y i)⁻¹)⁻¹ Y h`. -/
theorem apply_innerFractionGen_of_side_after (hΘ : IsCoordinateChange κ Θ)
    (hf : T.IsFlip T' i) (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hl : T.label s(v₂, v₄) = some i)
    (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i) (hh : T.IsInnerEdge h)
    (hh' : T'.IsInnerEdge h) (s1 : T.label s(v₁, v₂) = some h)
    (n2 : T.label s(v₂, v₃) ≠ some h) (n3 : T.label s(v₃, v₄) ≠ some h)
    (n4 : T.label s(v₄, v₁) ≠ some h) :
    Θ T T' (T'.innerFractionGen κ h hh') =
      (1 + (κ : R) • (T.innerFractionGen κ i hi)⁻¹)⁻¹ * T.innerFractionGen κ h hh := by
  have := T.isFareyAction
  obtain ⟨b, hb⟩ := T.isEdge_iff_exists.mp hq.2.2.2.1
  obtain ⟨c, hc⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.1
  obtain ⟨d, hd⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.2.1
  have e2 : h ≠ b := fun e => n2 (by rw [hb, e])
  have e3 : h ≠ c := fun e => n3 (by rw [hc, e])
  have e4 : h ≠ d := fun e => n4 (by rw [hd, e])
  have hne : h ≠ i := fun e => (hf.label_side_ne hq hl).1 (by rw [s1, e])
  refine apply_innerFractionGen_of_adjacency_eq_neg_one hΘ hf hi hi' hh hh' hne ?_
  rw [(adjacency_cornerCount_of_isLiftedSquare hq hl s1 hb hc hd h).1, if_pos rfl, if_neg e2,
    if_neg e3, if_neg e4]
  norm_num

/-- Cases 2 and 4 of Bonahon and Liu, the two factors: if the two opposite sides `v₂ v₃` and
`v₄ v₁` of the square, which come before the diagonal counterclockwise around `v₂` and `v₄`, are
lifts of the edge `h`, and the other two sides are not, then the coordinate change sends `Y h`
to `(1 + κ Y i) (1 + κ ^ 3 Y i) Y h`. -/
theorem apply_innerFractionGen_of_opposite_sides_before (hΘ : IsCoordinateChange κ Θ)
    (hf : T.IsFlip T' i) (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hl : T.label s(v₂, v₄) = some i)
    (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i) (hh : T.IsInnerEdge h)
    (hh' : T'.IsInnerEdge h) (n1 : T.label s(v₁, v₂) ≠ some h)
    (s2 : T.label s(v₂, v₃) = some h) (n3 : T.label s(v₃, v₄) ≠ some h)
    (s4 : T.label s(v₄, v₁) = some h) :
    Θ T T' (T'.innerFractionGen κ h hh') =
      (1 + (κ : R) • T.innerFractionGen κ i hi) *
        (1 + (κ : R) ^ 3 • T.innerFractionGen κ i hi) * T.innerFractionGen κ h hh := by
  have := T.isFareyAction
  obtain ⟨a, ha⟩ := T.isEdge_iff_exists.mp hq.2.2.1
  obtain ⟨c, hc⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.1
  have e1 : h ≠ a := fun e => n1 (by rw [ha, e])
  have e3 : h ≠ c := fun e => n3 (by rw [hc, e])
  have hne : h ≠ i := fun e => (hf.label_side_ne hq hl).2.1 (by rw [s2, e])
  refine apply_innerFractionGen_of_adjacency_eq_two hΘ hf hi hi' hh hh' hne ?_
  rw [(adjacency_cornerCount_of_isLiftedSquare hq hl ha s2 hc s4 h).1, if_pos rfl, if_neg e1,
    if_neg e3]
  norm_num

/-- Cases 2' and 4 of Bonahon and Liu, the two inverse factors: if the two opposite sides
`v₁ v₂` and `v₃ v₄` of the square, which come after the diagonal counterclockwise around `v₂`
and `v₄`, are lifts of the edge `h`, and the other two sides are not, then the coordinate change
sends `Y h` to `((1 + κ (Y i)⁻¹) (1 + κ ^ 3 (Y i)⁻¹))⁻¹ Y h`. -/
theorem apply_innerFractionGen_of_opposite_sides_after (hΘ : IsCoordinateChange κ Θ)
    (hf : T.IsFlip T' i) (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hl : T.label s(v₂, v₄) = some i)
    (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i) (hh : T.IsInnerEdge h)
    (hh' : T'.IsInnerEdge h) (s1 : T.label s(v₁, v₂) = some h)
    (n2 : T.label s(v₂, v₃) ≠ some h) (s3 : T.label s(v₃, v₄) = some h)
    (n4 : T.label s(v₄, v₁) ≠ some h) :
    Θ T T' (T'.innerFractionGen κ h hh') =
      ((1 + (κ : R) • (T.innerFractionGen κ i hi)⁻¹) *
        (1 + (κ : R) ^ 3 • (T.innerFractionGen κ i hi)⁻¹))⁻¹ * T.innerFractionGen κ h hh := by
  have := T.isFareyAction
  obtain ⟨b, hb⟩ := T.isEdge_iff_exists.mp hq.2.2.2.1
  obtain ⟨d, hd⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.2.1
  have e2 : h ≠ b := fun e => n2 (by rw [hb, e])
  have e4 : h ≠ d := fun e => n4 (by rw [hd, e])
  have hne : h ≠ i := fun e => (hf.label_side_ne hq hl).1 (by rw [s1, e])
  refine apply_innerFractionGen_of_adjacency_eq_neg_two hΘ hf hi hi' hh hh' hne ?_
  rw [(adjacency_cornerCount_of_isLiftedSquare hq hl s1 hb s3 hd h).1, if_pos rfl, if_neg e2,
    if_neg e4]
  norm_num

/-- Cases 3, 3', 5 and 5' of Bonahon and Liu, where a triangle is self-folded before or after
the exchange: if two adjacent sides of the square, one of `v₁ v₂`, `v₃ v₄` and one of `v₂ v₃`,
`v₄ v₁`, are lifts of the edge `h`, then the coordinate change sends `Y h` to `Y i * Y h`. -/
theorem apply_innerFractionGen_of_adjacent_sides (hΘ : IsCoordinateChange κ Θ)
    (hf : T.IsFlip T' i) (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hl : T.label s(v₂, v₄) = some i)
    (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i) (hh : T.IsInnerEdge h)
    (hh' : T'.IsInnerEdge h)
    (h1 : T.label s(v₁, v₂) = some h ∨ T.label s(v₃, v₄) = some h)
    (h2 : T.label s(v₂, v₃) = some h ∨ T.label s(v₄, v₁) = some h) :
    Θ T T' (T'.innerFractionGen κ h hh') =
      T.innerFractionGen κ i hi * T.innerFractionGen κ h hh := by
  have := T.isFareyAction
  obtain ⟨a, ha⟩ := T.isEdge_iff_exists.mp hq.2.2.1
  obtain ⟨b, hb⟩ := T.isEdge_iff_exists.mp hq.2.2.2.1
  obtain ⟨c, hc⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.1
  obtain ⟨d, hd⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.2.1
  obtain ⟨s1, s2, s3, s4⟩ := hf.label_side_ne hq hl
  obtain ⟨t1, t2, t3, t4⟩ := hf.not_three_sides hq hl ha hb hc hd
  obtain ⟨hσ, hcc⟩ := adjacency_cornerCount_of_isLiftedSquare hq hl ha hb hc hd h
  have hne : h ≠ i := by
    rintro rfl
    rcases h1 with e | e
    · exact s1 e
    · exact s3 e
  have h1' : h = a ∨ h = c := by
    rcases h1 with e | e
    · exact Or.inl (Option.some.inj (e.symm.trans ha))
    · exact Or.inr (Option.some.inj (e.symm.trans hc))
  have h2' : h = b ∨ h = d := by
    rcases h2 with e | e
    · exact Or.inl (Option.some.inj (e.symm.trans hb))
    · exact Or.inr (Option.some.inj (e.symm.trans hd))
  have u1 : h = a → h = b → h = c → False := fun x y z => t1 ⟨x.symm.trans y, y.symm.trans z⟩
  have u2 : h = a → h = b → h = d → False := fun x y z => t2 ⟨x.symm.trans y, y.symm.trans z⟩
  have u3 : h = c → h = d → h = a → False := fun x y z => t3 ⟨x.symm.trans y, y.symm.trans z⟩
  have u4 : h = c → h = d → h = b → False := fun x y z => t4 ⟨x.symm.trans y, y.symm.trans z⟩
  have key : T.adjacency h i = 0 ∧ T.cornerCount i h ≠ 0 := by
    rw [hσ, hcc]
    split_ifs <;>
      first
        | exact (u1 ‹h = a› ‹h = b› ‹h = c›).elim
        | exact (u2 ‹h = a› ‹h = b› ‹h = d›).elim
        | exact (u3 ‹h = c› ‹h = d› ‹h = a›).elim
        | exact (u4 ‹h = c› ‹h = d› ‹h = b›).elim
        | exact (h1'.elim ‹¬h = a› ‹¬h = c›).elim
        | exact (h2'.elim ‹¬h = b› ‹¬h = d›).elim
        | norm_num
  exact ((hΘ.2.2.2 T T' i hi hi' hf).2 h hh hh' hne).2.2.2 key.1 key.2

/-- Link with the statement on the inner edges of a marked surface, which asks for the product
of factors when `σ h i ≥ 0` and for the inverse product when `σ h i < 0`.  On a diagonal
exchange inside a square `v₁ v₂ v₃ v₄` with diagonal `v₂ v₄` no two adjacent sides of which are
lifts of one edge, a family of coordinate changes sends the generator of an edge `h` with
`σ h i ≥ 0` to the product of the `σ h i` factors times `Y h`, also when `σ h i = 0`. -/
theorem apply_innerFractionGen_of_isLiftedSquare (hΘ : IsCoordinateChange κ Θ)
    (hf : T.IsFlip T' i) (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hl : T.label s(v₂, v₄) = some i)
    (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i) (hh : T.IsInnerEdge h)
    (hh' : T'.IsInnerEdge h) (hne : h ≠ i)
    (n1 : T.label s(v₁, v₂) ≠ T.label s(v₂, v₃)) (n2 : T.label s(v₂, v₃) ≠ T.label s(v₃, v₄))
    (n3 : T.label s(v₃, v₄) ≠ T.label s(v₄, v₁)) (n4 : T.label s(v₄, v₁) ≠ T.label s(v₁, v₂))
    (h0 : 0 ≤ T.adjacency h i) :
    Θ T T' (T'.innerFractionGen κ h hh') =
      ((List.range (T.adjacency h i).toNat).map
        fun k : ℕ => 1 + (κ : R) ^ (2 * k + 1) • T.innerFractionGen κ i hi).prod *
          T.innerFractionGen κ h hh := by
  have := T.isFareyAction
  have a2 := (hΘ.2.2.2 T T' i hi hi' hf).2 h hh hh' hne
  rcases h0.lt_or_eq with hpos | hz
  · exact a2.1 hpos
  · have hc := (hq.cornerCount_of_adjacent_ne hl n1 n2 n3 n4 h).1 h0
    rw [← hz, Int.toNat_zero, List.range_zero, List.map_nil, List.prod_nil, one_mul]
    exact a2.2.2.1 hz.symm hc

end Square

section Hexagon

open Polygon

/-- Case 1 of Bonahon and Liu on a hexagon.  In the hexagon cut by the three diagonals from one
vertex, of indices `6`, `7`, `8`, the exchange of the middle diagonal `7` has the two other
diagonals as sides of its square, with adjacency numbers `1` and `-1`, and every family of
coordinate changes sends `Y 6` to `(1 + κ Y 7) Y 6` and `Y 8` to `(1 + κ (Y 7)⁻¹)⁻¹ Y 8`. -/
theorem exists_isFlip_apply_innerFractionGen_of_adjacency_eq_one_neg_one :
    ∃ (T T' : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 6))) (Fin 6) (Fin 9))
      (h6 : T.IsInnerEdge 6) (h7 : T.IsInnerEdge 7) (h8 : T.IsInnerEdge 8)
      (h6' : T'.IsInnerEdge 6) (h8' : T'.IsInnerEdge 8),
      T.IsFlip T' 7 ∧ T.adjacency 6 7 = 1 ∧ T.adjacency 8 7 = -1 ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (κ : Rˣ)
        (Θ : ∀ T T' : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 6))) (Fin 6) (Fin 9),
          T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ),
        IsCoordinateChange κ Θ →
          Θ T T' (T'.innerFractionGen κ 6 h6') =
            (1 + (κ : R) • T.innerFractionGen κ 7 h7) * T.innerFractionGen κ 6 h6 ∧
          Θ T T' (T'.innerFractionGen κ 8 h8') =
            (1 + (κ : R) • (T.innerFractionGen κ 7 h7)⁻¹)⁻¹ * T.innerFractionGen κ 8 h8 := by
  have hin : ∀ b, ∀ i : Fin 9, i = 6 ∨ i = 7 ∨ i = 8 → (hexagon b).IsInnerEdge i :=
    fun b i hi => (hexagon_forall_exists_sbtw_iff b i).2 hi
  refine ⟨hexagon true, hexagon false, hin _ 6 (by decide), hin _ 7 (by decide),
    hin _ 8 (by decide), hin _ 6 (by decide), hin _ 8 (by decide), hexagon_isFlip,
    hexagon_adjacency_six_seven, hexagon_adjacency_eight_seven, fun R _ _ κ Θ hΘ => ⟨?_, ?_⟩⟩
  · exact apply_innerFractionGen_of_adjacency_eq_one hΘ hexagon_isFlip _
      (hin _ 7 (by decide)) _ _ (by decide) hexagon_adjacency_six_seven
  · exact apply_innerFractionGen_of_adjacency_eq_neg_one hΘ hexagon_isFlip _
      (hin _ 7 (by decide)) _ _ (by decide) hexagon_adjacency_eight_seven

end Hexagon

section Digon

open PuncturedPolygon

/-- On the once-punctured digon cut by the two arcs from the marked points to the puncture, the
inner edges are these two arcs, of indices `2` and `3`. -/
theorem digon_isInnerEdge_iff (i : Fin 4) : digon.IsInnerEdge i ↔ i = 2 ∨ i = 3 := by
  refine ⟨fun hi => ?_, fun hi x y hxy => digon_exists_sbtw_of_label hi hxy⟩
  by_contra hne
  have h01 : ∀ j : Fin 4, ¬ (j = 2 ∨ j = 3) → j = 0 ∨ j = 1 := by decide
  obtain ⟨x, y, hxy, hz⟩ := digon_exists_label_forall_not_sbtw (h01 i hne)
  obtain ⟨z, hz'⟩ := hi x y hxy
  exact hz z hz'

/-- A diagonal exchange with a self-folded triangle, Case 3 of Bonahon and Liu. There are a
Farey set and two of its triangulations `T`, `T'` with four edges, obtained from each other by
the diagonal exchange in the edge `3`, such that: the inner edges of `T` are `2` and `3`; in the
square `v₁ v₂ v₃ v₄` of the exchange, the two adjacent sides `v₃ v₄` and `v₄ v₁` are lifts of
the edge `2`; the adjacency number of `2` and `3` is `0` and there is one corner from `3` to
`2`; and every family of coordinate changes sends the generator of the edge `2` to `Y₃ * Y₂`.
(The once-punctured digon, cut by the two arcs from the marked points to the puncture.) -/
theorem exists_isFlip_apply_innerFractionGen_eq_mul :
    ∃ (G : Type) (C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C)
      (X E : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace E) (_ : MulAction G E)
      (_ : SimplyConnectedSpace E) (p : E → X) (cusp : C → Filter E)
      (T T' : IdealTriangulation G p cusp (Fin 4)) (v₁ v₂ v₃ v₄ : C),
      T.IsFlip T' 3 ∧ (∀ i : Fin 4, T.IsInnerEdge i ↔ i = 2 ∨ i = 3) ∧
      T.IsLiftedSquare v₁ v₂ v₃ v₄ ∧ T.label s(v₂, v₄) = some 3 ∧
      T.label s(v₃, v₄) = some 2 ∧ T.label s(v₄, v₁) = some 2 ∧
      T.adjacency 2 3 = 0 ∧ T.cornerCount 3 2 = 1 ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (κ : Rˣ)
        (Θ : ∀ S S' : IdealTriangulation G p cusp (Fin 4),
          S'.InnerFractionAlgebra R κ ≃ₐ[R] S.InnerFractionAlgebra R κ),
        IsCoordinateChange κ Θ →
        ∀ (h2 : T.IsInnerEdge 2) (h3 : T.IsInnerEdge 3) (h2' : T'.IsInnerEdge 2),
          Θ T T' (T'.innerFractionGen κ 2 h2') =
            T.innerFractionGen κ 3 h3 * T.innerFractionGen κ 2 h2 := by
  have hq := digon_isLiftedSquare
  obtain ⟨l3, l0, l1, l2, l2'⟩ := digon_label_square
  obtain ⟨T', hf, -⟩ := hq.exists_isFlip l3 (by rw [l0]; decide) (by rw [l1]; decide)
    (by rw [l2]; decide) (by rw [l2']; decide)
  obtain ⟨hσ, hc⟩ := adjacency_cornerCount_of_isLiftedSquare hq l3 l0 l1 l2 l2' 2
  refine ⟨Multiplicative ℤ, Cusp 2, inferInstance, inferInstance, inferInstance,
    _, _, _, _, _, _, _, _, digon, T',
    vertex 2 0, vertex 2 1, vertex 2 2, puncture 2, hf, digon_isInnerEdge_iff, hq, l3, l2, l2',
    ?_, ?_, fun R _ _ κ Θ hΘ h2 h3 h2' => ?_⟩
  · rw [hσ]
    decide
  · rw [hc]
    decide
  · exact apply_innerFractionGen_of_adjacent_sides hΘ hf hq l3 h3 hf.symm.isInnerEdge h2 h2'
      (Or.inr l2) (Or.inr l2')

end Digon

section Sphere

open Modular

/-- Case 5 of Bonahon and Liu, the sphere with three punctures. There are a Farey set and two of
its triangulations with three edges, obtained from each other by the diagonal exchange in the
edge `0`, such that: every edge is an inner edge; all the adjacency numbers vanish, and there is
a corner from each edge to each other edge; and every family of coordinate changes sends the
generators of the edges `1` and `2` to `Y₀ * Y₁` and `Y₀ * Y₂`. (The sphere with three
punctures and its Farey triangulation.) -/
theorem exists_isFlip_apply_innerFractionGen_eq_mul_of_adjacency_eq_zero :
    ∃ (G : Type) (C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C)
      (X E : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace E) (_ : MulAction G E)
      (_ : SimplyConnectedSpace E) (p : E → X) (cusp : C → Filter E)
      (T T' : IdealTriangulation G p cusp (Fin 3)),
      T.IsFlip T' 0 ∧ (∀ i : Fin 3, T.IsInnerEdge i) ∧ (∀ i j : Fin 3, T.adjacency i j = 0) ∧
      (∀ i j : Fin 3, i ≠ j → T.cornerCount i j = 1) ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (κ : Rˣ)
        (Θ : ∀ S S' : IdealTriangulation G p cusp (Fin 3),
          S'.InnerFractionAlgebra R κ ≃ₐ[R] S.InnerFractionAlgebra R κ),
        IsCoordinateChange κ Θ →
        ∀ (h0 : T.IsInnerEdge 0) (h1 : T.IsInnerEdge 1) (h2 : T.IsInnerEdge 2)
          (h1' : T'.IsInnerEdge 1) (h2' : T'.IsInnerEdge 2),
          Θ T T' (T'.innerFractionGen κ 1 h1') =
              T.innerFractionGen κ 0 h0 * T.innerFractionGen κ 1 h1 ∧
            Θ T T' (T'.innerFractionGen κ 2 h2') =
              T.innerFractionGen κ 0 h0 * T.innerFractionGen κ 2 h2 := by
  obtain ⟨T', hf, -⟩ := exists_isFlip_thricePuncturedSphere
  have hin : ∀ i : Fin 3, thricePuncturedSphere.IsInnerEdge i := by
    intro i a b hab
    have hne : a ≠ b := (thricePuncturedSphere.isEdge_of_label_eq_some hab).ne
    induction a using cusp_cases with
    | hp =>
      induction b using cusp_cases with
      | hp => exact absurd rfl hne
      | hv s =>
        refine ⟨ofRat (s - 1), ?_⟩
        rw [Modular.sbtw_iff, ofRat_lt_ofRat]
        exact Or.inr (Or.inl ⟨by linarith, ofRat_lt_infty s⟩)
    | hv r =>
      induction b using cusp_cases with
      | hp =>
        refine ⟨ofRat (r + 1), ?_⟩
        rw [Modular.sbtw_iff, ofRat_lt_ofRat]
        exact Or.inl ⟨by linarith, ofRat_lt_infty _⟩
      | hv s =>
        have hrs : r ≠ s := fun e => hne (by rw [e])
        rcases lt_or_gt_of_ne hrs with h | h
        · refine ⟨ofRat ((r + s) / 2), ?_⟩
          rw [Modular.sbtw_iff, ofRat_lt_ofRat, ofRat_lt_ofRat]
          exact Or.inl ⟨by linarith, by linarith⟩
        · refine ⟨infty, ?_⟩
          rw [Modular.sbtw_iff, ofRat_lt_ofRat]
          exact Or.inr (Or.inr ⟨h, ofRat_lt_infty r⟩)
  refine ⟨sanov, Cusp, inferInstance, inferInstance, inferInstance,
    _, _, _, _, _, _, _, _,
    thricePuncturedSphere, T',
    hf, hin, adjacency_thricePuncturedSphere, fun i j hij => ?_,
    fun R _ _ κ Θ hΘ h0 h1 h2 h1' h2' => ?_⟩
  · rw [cornerCount_thricePuncturedSphere, if_neg hij]
  · have key := (hΘ.2.2.2 _ _ 0 h0 hf.symm.isInnerEdge hf).2
    have c1 : thricePuncturedSphere.cornerCount 0 1 ≠ 0 := by
      rw [cornerCount_thricePuncturedSphere]
      decide
    have c2 : thricePuncturedSphere.cornerCount 0 2 ≠ 0 := by
      rw [cornerCount_thricePuncturedSphere]
      decide
    exact ⟨(key 1 h1 h1' (by decide)).2.2.2 (adjacency_thricePuncturedSphere 1 0) c1,
      (key 2 h2 h2' (by decide)).2.2.2 (adjacency_thricePuncturedSphere 2 0) c2⟩

end Sphere

section Annulus

open Annulus

/-- On the annulus with one marked point on each boundary circle, the inner edges are the two
arcs that join the marked points, of indices `2` and `3`. -/
theorem annulus_isInnerEdge_iff (k : ℤ) (b : Bool) (i : Fin 4) :
    (tri k b).IsInnerEdge i ↔ i = 2 ∨ i = 3 := by
  refine ⟨fun hi => ?_, fun hi x y hxy => exists_sbtw_of_label k b hi hxy⟩
  by_contra hne
  have h01 : ∀ j : Fin 4, ¬ (j = 2 ∨ j = 3) → j = 0 ∨ j = 1 := by decide
  have h01 := h01 i hne
  obtain ⟨x, y, hxy, hz⟩ := exists_label_forall_not_sbtw k b h01
  obtain ⟨z, hz'⟩ := hi x y hxy
  exact hz z hz'

/-- The exchange matrix of the annulus with one marked point on each boundary circle, cut by
the arcs of winding numbers `k`, of index `2`, and `k + 1`, of index `3`: the boundary circles
`0` and `1` have zero rows and columns, and the two arcs are joined by two arrows. -/
theorem annulus_exchangeMatrix (k : ℤ) :
    (tri k true).exchangeMatrix = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 2; 0, 0, -2, 0] := by
  have h0 : ¬ (tri k true).IsInnerEdge 0 := by rw [annulus_isInnerEdge_iff]; decide
  have h1 : ¬ (tri k true).IsInnerEdge 1 := by rw [annulus_isInnerEdge_iff]; decide
  have h2 : (tri k true).IsInnerEdge 2 := by rw [annulus_isInnerEdge_iff]; decide
  have h3 : (tri k true).IsInnerEdge 3 := by rw [annulus_isInnerEdge_iff]; decide
  have a32 : (tri k true).adjacency 3 2 = 2 := adjacency_spokes k true
  have a23 : (tri k true).adjacency 2 3 = -2 := adjacency_spokes_rev k true
  have a22 : (tri k true).adjacency 2 2 = 0 := sub_self _
  have a33 : (tri k true).adjacency 3 3 = 0 := sub_self _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exchangeMatrix, h0, h1, h2, h3, a32, a23, a22, a33]

/-- The coordinate change of the diagonal exchange in the annulus, in the arc of index `2`: the
generator of the arc `2` is inverted and the generator of the arc `3`, with adjacency number
`2`, is multiplied by two factors, with the powers `κ` and `κ ^ 3`. -/
theorem annulus_apply_innerFractionGen {R : Type*} [CommRing R] [IsDomain R] (κ : Rˣ)
    (Θ : ∀ T T' : ModelTriangulation (Multiplicative ℤ) Cusp (Fin 4),
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ)
    (hΘ : IsCoordinateChange κ Θ) (k : ℤ)
    (h2 : (tri k true).IsInnerEdge 2) (h3 : (tri k true).IsInnerEdge 3)
    (h2' : (tri (k + 1) false).IsInnerEdge 2) (h3' : (tri (k + 1) false).IsInnerEdge 3) :
    Θ (tri k true) (tri (k + 1) false) ((tri (k + 1) false).innerFractionGen κ 2 h2') =
        ((tri k true).innerFractionGen κ 2 h2)⁻¹ ∧
      Θ (tri k true) (tri (k + 1) false) ((tri (k + 1) false).innerFractionGen κ 3 h3') =
        (1 + (κ : R) • (tri k true).innerFractionGen κ 2 h2) *
          (1 + (κ : R) ^ 3 • (tri k true).innerFractionGen κ 2 h2) *
            (tri k true).innerFractionGen κ 3 h3 :=
  ⟨(hΘ.2.2.2 _ _ 2 h2 h2' (tri_isFlip k true)).1,
    apply_innerFractionGen_of_adjacency_eq_two hΘ (tri_isFlip k true) h2 h2' h3 h3' (by decide)
      (adjacency_spokes k true)⟩

/-- The coordinate change of the exchange back in the annulus: the generator of the arc `3`,
with adjacency number `-2`, is multiplied by the inverse of two factors in the inverse of the
generator of the arc `2`. -/
theorem annulus_apply_innerFractionGen_symm {R : Type*} [CommRing R] [IsDomain R] (κ : Rˣ)
    (Θ : ∀ T T' : ModelTriangulation (Multiplicative ℤ) Cusp (Fin 4),
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ)
    (hΘ : IsCoordinateChange κ Θ) (k : ℤ)
    (h2 : (tri k true).IsInnerEdge 2) (h3 : (tri k true).IsInnerEdge 3)
    (h2' : (tri (k + 1) false).IsInnerEdge 2) (h3' : (tri (k + 1) false).IsInnerEdge 3) :
    Θ (tri (k + 1) false) (tri k true) ((tri k true).innerFractionGen κ 3 h3) =
      ((1 + (κ : R) • ((tri (k + 1) false).innerFractionGen κ 2 h2')⁻¹) *
        (1 + (κ : R) ^ 3 • ((tri (k + 1) false).innerFractionGen κ 2 h2')⁻¹))⁻¹ *
          (tri (k + 1) false).innerFractionGen κ 3 h3' :=
  apply_innerFractionGen_of_adjacency_eq_neg_two hΘ (tri_isFlip k true).symm h2' h2 h3' h3
    (by decide) (adjacency_spokes_rev (k + 1) false)

/-- Not every family of isomorphisms is a family of coordinate changes: on the annulus, over
every commutative domain and for every unit `κ`, some family is not one. -/
theorem annulus_exists_not_isCoordinateChange (R : Type*) [CommRing R] [IsDomain R] (κ : Rˣ) :
    ∃ Θ : ∀ T T' : ModelTriangulation (Multiplicative ℤ) Cusp (Fin 4),
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ,
      ¬ IsCoordinateChange κ Θ := by
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange (G := Multiplicative ℤ)
    (p := modelProj (Multiplicative ℤ) Cusp (Fin 4))
    (cusp := modelCusp (Multiplicative ℤ) Cusp (Fin 4)) 4 R κ
  have h2 : (tri 0 true).IsInnerEdge 2 := by rw [annulus_isInnerEdge_iff]; decide
  have h2' : (tri (0 + 1) false).IsInnerEdge 2 := by rw [annulus_isInnerEdge_iff]; decide
  choose c hc using fun S : ModelTriangulation (Multiplicative ℤ) Cusp (Fin 4) =>
    exists_algEquiv_apply_innerFractionGen_eq_inv (R := R) S κ
  exact ⟨fun S S' => (c S').trans (Θ S S'), not_isCoordinateChange_trans hΘ (tri_isFlip 0 true)
    h2 h2' c (hc _ 2 h2')⟩

/-- A surface with adjacency number `2`. There are a Farey set and two of its triangulations
with four edges, obtained from each other by the diagonal exchange in the edge `2`, such that:
the inner edges are `2` and `3`; the adjacency number of `3` and `2` is `2` before and `-2`
after the exchange; and the exchange matrix has the entries `2` and `-2` at the two inner
edges. (The annulus with one marked point on each boundary circle.) -/
theorem exists_isFlip_adjacency_eq_two :
    ∃ (G : Type) (C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C)
      (X E : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace E) (_ : MulAction G E)
      (_ : SimplyConnectedSpace E) (p : E → X) (cusp : C → Filter E)
      (T T' : IdealTriangulation G p cusp (Fin 4)),
      T.IsFlip T' 2 ∧ T'.IsFlip T 2 ∧ (∀ i : Fin 4, T.IsInnerEdge i ↔ i = 2 ∨ i = 3) ∧
      (∀ i : Fin 4, T'.IsInnerEdge i ↔ i = 2 ∨ i = 3) ∧
      T.adjacency 3 2 = 2 ∧ T'.adjacency 3 2 = -2 ∧
      T.exchangeMatrix = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 2; 0, 0, -2, 0] := by
  have hf : (tri 0 true).IsFlip (tri (0 + 1) false) 2 := tri_isFlip 0 true
  exact ⟨Multiplicative ℤ, Cusp, inferInstance, inferInstance, inferInstance,
    _, _, _, _, _, _, _, _,
    tri 0 true, tri (0 + 1) false, hf, ⟨fun h => hf.1 h.symm, fun s j hj => (hf.2 s j hj).symm⟩,
    annulus_isInnerEdge_iff 0 true, annulus_isInnerEdge_iff (0 + 1) false,
    adjacency_spokes 0 true, adjacency_spokes_rev (0 + 1) false, annulus_exchangeMatrix 0⟩

/-- The coordinate change with two factors. On such a surface, with `3` and `2` of adjacency
number `2`, every family of coordinate changes sends the generator of the edge `3` to
`(1 + κ Y₂) (1 + κ ^ 3 Y₂) Y₃` under the diagonal exchange in the edge `2`. -/
theorem exists_isFlip_apply_innerFractionGen :
    ∃ (G : Type) (C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C)
      (X E : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace E) (_ : MulAction G E)
      (_ : SimplyConnectedSpace E) (p : E → X) (cusp : C → Filter E)
      (T T' : IdealTriangulation G p cusp (Fin 4)),
      T.IsFlip T' 2 ∧ T.adjacency 3 2 = 2 ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (κ : Rˣ)
        (Θ : ∀ S S' : IdealTriangulation G p cusp (Fin 4),
          S'.InnerFractionAlgebra R κ ≃ₐ[R] S.InnerFractionAlgebra R κ),
        IsCoordinateChange κ Θ →
        ∀ (h2 : T.IsInnerEdge 2) (h3 : T.IsInnerEdge 3) (h3' : T'.IsInnerEdge 3),
          Θ T T' (T'.innerFractionGen κ 3 h3') =
            (1 + (κ : R) • T.innerFractionGen κ 2 h2) *
              (1 + (κ : R) ^ 3 • T.innerFractionGen κ 2 h2) * T.innerFractionGen κ 3 h3 :=
  ⟨Multiplicative ℤ, Cusp, inferInstance, inferInstance, inferInstance,
    _, _, _, _, _, _, _, _,
    tri 0 true, tri (0 + 1) false, tri_isFlip 0 true, adjacency_spokes 0 true,
    fun _ _ _ κ Θ hΘ h2 h3 h3' =>
      (annulus_apply_innerFractionGen κ Θ hΘ 0 h2 h3
        ((annulus_isInnerEdge_iff (0 + 1) false 2).2 (Or.inl rfl)) h3').2⟩

/-- The coordinate change with two inverse factors. On such a surface, with `3` and `2` of
adjacency number `-2`, every family of coordinate changes sends the generator of the edge `3`
to `((1 + κ Y₂⁻¹) (1 + κ ^ 3 Y₂⁻¹))⁻¹ Y₃` under the diagonal exchange in the edge `2`. -/
theorem exists_isFlip_apply_innerFractionGen_of_adjacency_eq_neg_two :
    ∃ (G : Type) (C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C)
      (X E : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace E) (_ : MulAction G E)
      (_ : SimplyConnectedSpace E) (p : E → X) (cusp : C → Filter E)
      (T T' : IdealTriangulation G p cusp (Fin 4)),
      T.IsFlip T' 2 ∧ T.adjacency 3 2 = -2 ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (κ : Rˣ)
        (Θ : ∀ S S' : IdealTriangulation G p cusp (Fin 4),
          S'.InnerFractionAlgebra R κ ≃ₐ[R] S.InnerFractionAlgebra R κ),
        IsCoordinateChange κ Θ →
        ∀ (h2 : T.IsInnerEdge 2) (h3 : T.IsInnerEdge 3) (h3' : T'.IsInnerEdge 3),
          Θ T T' (T'.innerFractionGen κ 3 h3') =
            ((1 + (κ : R) • (T.innerFractionGen κ 2 h2)⁻¹) *
              (1 + (κ : R) ^ 3 • (T.innerFractionGen κ 2 h2)⁻¹))⁻¹ *
                T.innerFractionGen κ 3 h3 :=
  ⟨Multiplicative ℤ, Cusp, inferInstance, inferInstance, inferInstance,
    _, _, _, _, _, _, _, _,
    tri (0 + 1) false, tri 0 true, (tri_isFlip 0 true).symm, adjacency_spokes_rev (0 + 1) false,
    fun _ _ _ κ Θ hΘ h2 h3 h3' =>
      annulus_apply_innerFractionGen_symm κ Θ hΘ 0
        ((annulus_isInnerEdge_iff 0 true 2).2 (Or.inl rfl)) h3' h2 h3⟩

/-- Not every family of isomorphisms is a family of coordinate changes: over every commutative
domain and for every unit `κ`, some Farey set has a family that is not one. -/
theorem exists_not_isCoordinateChange (R : Type*) [CommRing R] [IsDomain R] (κ : Rˣ) :
    ∃ (G : Type) (C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C)
      (X E : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace E) (_ : MulAction G E)
      (_ : SimplyConnectedSpace E) (p : E → X) (cusp : C → Filter E)
      (Θ : ∀ T T' : IdealTriangulation G p cusp (Fin 4),
        T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ),
      ¬ IsCoordinateChange κ Θ := by
  obtain ⟨Θ, hΘ⟩ := annulus_exists_not_isCoordinateChange R κ
  exact ⟨Multiplicative ℤ, Cusp, inferInstance, inferInstance, inferInstance,
    _, _, _, _, _, _, _, _,
    Θ, hΘ⟩

/-- The value on a re-indexing. On such a surface, with the inner edges `2` and `3`,
re-indexing by the exchange of `2` and `3` gives another triangulation, and every family of
coordinate changes sends the generator of its edge `2` to the generator of the edge `3`. -/
theorem exists_apply_innerFractionGen_reindex :
    ∃ (G : Type) (C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C)
      (X E : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace E) (_ : MulAction G E)
      (_ : SimplyConnectedSpace E) (p : E → X) (cusp : C → Filter E)
      (T : IdealTriangulation G p cusp (Fin 4)),
      (∀ i : Fin 4, T.IsInnerEdge i ↔ i = 2 ∨ i = 3) ∧ T.reindex (Equiv.swap 2 3) ≠ T ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (κ : Rˣ)
        (Θ : ∀ S S' : IdealTriangulation G p cusp (Fin 4),
          S'.InnerFractionAlgebra R κ ≃ₐ[R] S.InnerFractionAlgebra R κ),
        IsCoordinateChange κ Θ →
        ∀ (h3 : T.IsInnerEdge 3) (h2' : (T.reindex (Equiv.swap 2 3)).IsInnerEdge 2),
          Θ T (T.reindex (Equiv.swap 2 3))
              ((T.reindex (Equiv.swap 2 3)).innerFractionGen κ 2 h2') =
            T.innerFractionGen κ 3 h3 := by
  refine ⟨Multiplicative ℤ, Cusp, inferInstance, inferInstance, inferInstance,
    _, _, _, _, _, _, _, _,
    tri 0 true, annulus_isInnerEdge_iff 0 true, ?_, fun R _ _ κ Θ hΘ h3 h2' => ?_⟩
  · intro h
    obtain ⟨s, hs⟩ := (tri 0 true).exists_label_eq 2
    have h' : ((tri 0 true).label s).map (Equiv.swap (2 : Fin 4) 3).symm =
        (tri 0 true).label s :=
      congrArg (fun S : ModelTriangulation (Multiplicative ℤ) Cusp (Fin 4) => S.label s) h
    rw [hs] at h'
    revert h'
    decide
  · exact hΘ.2.2.1 (tri 0 true) (Equiv.swap 2 3) 2 h3 h2'

/-- Uniqueness on a surface. There is a Farey set with a triangulation with four edges whose
inner edges are `2` and `3`; over every commutative domain and for every unit `κ` it has
exactly one family of coordinate changes. -/
theorem exists_existsUnique_isCoordinateChange :
    ∃ (G : Type) (C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C)
      (X E : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace E) (_ : MulAction G E)
      (_ : SimplyConnectedSpace E) (p : E → X) (cusp : C → Filter E)
      (T : IdealTriangulation G p cusp (Fin 4)),
      (∀ i : Fin 4, T.IsInnerEdge i ↔ i = 2 ∨ i = 3) ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (κ : Rˣ),
        ∃! Θ : ∀ S S' : IdealTriangulation G p cusp (Fin 4),
          S'.InnerFractionAlgebra R κ ≃ₐ[R] S.InnerFractionAlgebra R κ,
          IsCoordinateChange κ Θ :=
  ⟨Multiplicative ℤ, Cusp, inferInstance, inferInstance, inferInstance,
    _, _, _, _, _, _, _, _,
    tri 0 true, annulus_isInnerEdge_iff 0 true, fun R _ _ κ =>
      existsUnique_isCoordinateChange 4 R κ⟩

end Annulus

section SelfFoldedSquare

open Annulus

variable {X : Type*} [TopologicalSpace X] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → X} {cusp : C → Filter E} {ι : Type*} {T T' : IdealTriangulation G p cusp ι} {i : ι}
  {v₁ v₂ v₃ v₄ : C}

/-- Property.  The condition on self-folded triangles in a diagonal exchange, said on the
square.  Let `T'` be obtained from `T` by the diagonal exchange in the edge `i`, inside the
square `v₁ v₂ v₃ v₄` of `T` with diagonal `v₂ v₄`.  The edge `i` is a side of no self-folded
triangle of `T` and of no self-folded triangle of `T'` exactly when no two adjacent sides of the
square are lifts of one edge. -/
theorem forall_isSelfFoldedTriangle_iff_of_isFlip (hf : T.IsFlip T' i)
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i) :
    ((∀ a b c : C, T.IsSelfFoldedTriangle a b c →
          T.label s(a, b) ≠ some i ∧ T.label s(b, c) ≠ some i ∧ T.label s(c, a) ≠ some i) ∧
        ∀ a b c : C, T'.IsSelfFoldedTriangle a b c →
          T'.label s(a, b) ≠ some i ∧ T'.label s(b, c) ≠ some i ∧ T'.label s(c, a) ≠ some i) ↔
      T.label s(v₁, v₂) ≠ T.label s(v₂, v₃) ∧ T.label s(v₂, v₃) ≠ T.label s(v₃, v₄) ∧
        T.label s(v₃, v₄) ≠ T.label s(v₄, v₁) ∧ T.label s(v₄, v₁) ≠ T.label s(v₁, v₂) := by
  have := T.isFareyAction
  refine ⟨fun h => hf.label_ne_of_forall_isSelfFoldedTriangle hq hi h.1 h.2, ?_⟩
  -- the two faces along a lift of the diagonal of a square, for any triangulation
  have face : ∀ {S : IdealTriangulation G p cusp ι} {w₁ w₂ w₃ w₄ x y z : C},
      sbtw w₂ w₃ w₄ → sbtw w₄ w₁ w₂ → S.IsEdge s(w₁, w₂) → S.IsEdge s(w₂, w₃) →
      S.IsEdge s(w₃, w₄) → S.IsEdge s(w₄, w₁) → S.label s(w₂, w₄) = some i →
      sbtw x y z → S.IsEdge s(y, z) → S.IsEdge s(z, x) → S.label s(x, y) = some i →
      (S.label s(y, z) = S.label s(w₄, w₁) ∧ S.label s(z, x) = S.label s(w₁, w₂)) ∨
        (S.label s(y, z) = S.label s(w₂, w₃) ∧ S.label s(z, x) = S.label s(w₃, w₄)) := by
    intro S w₁ w₂ w₃ w₄ x y z q1 q2 e12 e23 e34 e41 hd hxyz eyz ezx hxy
    obtain ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := S.exists_smul_eq_mk hd hxy
    · have hz : z = g • w₁ := by
        refine S.face_unique (x := g • w₄) (y := g • w₂) hxyz.cyclic_left
          ((sbtw_smul_iff g).mpr q2) eyz ezx ?_ ?_
        · unfold IsEdge
          rw [S.label_smul_mk]
          exact e41
        · unfold IsEdge
          rw [S.label_smul_mk]
          exact e12
      subst hz
      exact Or.inl ⟨S.label_smul_mk g w₄ w₁, S.label_smul_mk g w₁ w₂⟩
    · have hz : z = g • w₃ := by
        refine S.face_unique (x := g • w₂) (y := g • w₄) hxyz.cyclic_left
          ((sbtw_smul_iff g).mpr q1) eyz ezx ?_ ?_
        · unfold IsEdge
          rw [S.label_smul_mk]
          exact e23
        · unfold IsEdge
          rw [S.label_smul_mk]
          exact e34
      subst hz
      exact Or.inr ⟨S.label_smul_mk g w₂ w₃, S.label_smul_mk g w₃ w₄⟩
  -- hence a self-folded triangle with a side `i` has the two other sides on one edge
  have key : ∀ {S S' : IdealTriangulation G p cusp ι} {w₁ w₂ w₃ w₄ : C}, S.IsFlip S' i →
      S.IsLiftedSquare w₁ w₂ w₃ w₄ → S.label s(w₂, w₄) = some i →
      S.label s(w₂, w₃) ≠ S.label s(w₃, w₄) → S.label s(w₄, w₁) ≠ S.label s(w₁, w₂) →
      ∀ a b c : C, S.IsSelfFoldedTriangle a b c →
        S.label s(a, b) ≠ some i ∧ S.label s(b, c) ≠ some i ∧ S.label s(c, a) ≠ some i := by
    intro S S' w₁ w₂ w₃ w₄ hS hqS hd n23 n41
    obtain ⟨s1, s2, s3, s4⟩ := hS.label_side_ne hqS hd
    obtain ⟨q1, q2, -⟩ := hS.isLiftedSquare hqS hd
    obtain ⟨-, -, e12, e23, e34, e41, -⟩ := hqS
    have aux : ∀ {x y z : C}, sbtw x y z → S.IsEdge s(y, z) → S.IsEdge s(z, x) →
        (S.label s(x, y) = S.label s(y, z) ∨ S.label s(y, z) = S.label s(z, x) ∨
          S.label s(z, x) = S.label s(x, y)) → S.label s(x, y) ≠ some i := by
      intro x y z hxyz eyz ezx heq hxy
      rcases face q1 q2 e12 e23 e34 e41 hd hxyz eyz ezx hxy with ⟨a, b⟩ | ⟨a, b⟩
      · rcases heq with h | h | h
        · exact s4 (a.symm.trans (h.symm.trans hxy))
        · exact n41 (a.symm.trans (h.trans b))
        · exact s1 (b.symm.trans (h.trans hxy))
      · rcases heq with h | h | h
        · exact s2 (a.symm.trans (h.symm.trans hxy))
        · exact n23 (a.symm.trans (h.trans b))
        · exact s3 (b.symm.trans (h.trans hxy))
    rintro a b c ⟨habc, eab, ebc, eca, heq⟩
    exact ⟨aux habc ebc eca heq, aux habc.cyclic_left eca eab (by tauto),
      aux habc.cyclic_right eab ebc (by tauto)⟩
  rintro ⟨n12, n23, n34, n41⟩
  obtain ⟨s1, s2, s3, s4⟩ := hf.label_side_ne hq hi
  have hq' := hf.isLiftedSquare hq hi
  have hd := hf.label_diagonal hq hi
  have hd' : T'.label s(v₃, v₁) = some i := by rwa [Sym2.eq_swap]
  have l12 := hf.label_eq_of_label_ne hq.2.2.1 s1
  have l23 := hf.label_eq_of_label_ne hq.2.2.2.1 s2
  have l34 := hf.label_eq_of_label_ne hq.2.2.2.2.1 s3
  have l41 := hf.label_eq_of_label_ne hq.2.2.2.2.2.1 s4
  refine ⟨key hf hq hi n23 n41, key hf.symm hq' hd' ?_ ?_⟩
  · rw [l34, l41]
    exact n34
  · rw [l12, l23]
    exact n12

/-- Non-example.  The triangulations of the annulus with one marked point on each boundary
circle, a surface without punctures, have no self-folded triangle. -/
theorem annulus_not_isSelfFoldedTriangle (k : ℤ) (b : Bool) (x y z : Cusp) :
    ¬ (tri k b).IsSelfFoldedTriangle x y z := by
  rintro ⟨hs, e1, e2, e3, h⟩
  obtain ⟨n1, n2, n3⟩ := tri_label_ne k b hs e1 e2 e3
  rcases h with h | h | h
  · exact n1 h
  · exact n2 h
  · exact n3 h

open PuncturedPolygon in
/-- Example.  A self-folded triangle whose folded edge and loop are both inner edges.  On the
once-punctured digon, the diagonal exchange of one of the two arcs to the puncture gives a
triangulation with a self-folded triangle: its folded edge is the other arc, of index `2`, its
loop is the new edge, of index `3`, both are inner edges, there is one corner from each of them
to the other, and the entry of the exchange matrix for them is `0`. -/
theorem exists_isSelfFoldedTriangle_exchangeMatrix :
    ∃ (G : Type) (C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C)
      (X E : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace E) (_ : MulAction G E)
      (_ : SimplyConnectedSpace E) (p : E → X) (cusp : C → Filter E)
      (T : IdealTriangulation G p cusp (Fin 4)) (a b c : C),
      T.IsSelfFoldedTriangle a b c ∧ T.label s(a, b) = some 2 ∧ T.label s(b, c) = some 2 ∧
      T.label s(c, a) = some 3 ∧ T.IsInnerEdge 2 ∧ T.IsInnerEdge 3 ∧
      T.cornerCount 2 3 = 1 ∧ T.cornerCount 3 2 = 1 ∧ T.exchangeMatrix 2 3 = 0 := by
  have hq := digon_isLiftedSquare
  obtain ⟨l3, l0, l1, l2, l2'⟩ := digon_label_square
  obtain ⟨T', hf, m3⟩ := hq.exists_isFlip l3 (by rw [l0]; decide) (by rw [l1]; decide)
    (by rw [l2]; decide) (by rw [l2']; decide)
  have m2 : T'.label s(vertex 2 2, puncture 2) = some 2 := (hf.2 _ 2 (by decide)).mp l2
  have m2' : T'.label s(puncture 2, vertex 2 0) = some 2 := (hf.2 _ 2 (by decide)).mp l2'
  have hsf : T'.IsSelfFoldedTriangle (vertex 2 2) (puncture 2) (vertex 2 0) :=
    ⟨hq.2.1, T'.isEdge_of_label_eq_some m2, T'.isEdge_of_label_eq_some m2',
      T'.isEdge_of_label_eq_some m3, Or.inl (m2.trans m2'.symm)⟩
  obtain ⟨c1, c2, c3⟩ := exchangeMatrix_of_isSelfFoldedTriangle T' hsf m2 m2' m3 3
  refine ⟨Multiplicative ℤ, Cusp 2, inferInstance, inferInstance, inferInstance,
    _, _, _, _, _, _, _, _, T',
    vertex 2 2, puncture 2, vertex 2 0, hsf, m2, m2', m3,
    (hf.isInnerEdge_iff 2).mp ((digon_isInnerEdge_iff 2).mpr (Or.inl rfl)),
    (hf.isInnerEdge_iff 3).mp ((digon_isInnerEdge_iff 3).mpr (Or.inr rfl)), ?_, ?_, c3⟩
  · rw [c1]
    decide
  · rw [c2]
    decide

end SelfFoldedSquare

/-! ### The torus with one puncture -/

section PuncturedTorus

open Modular Skein.QuantumTorus

/-- On the torus with one puncture, a surface without boundary cut into two triangles by three
edges, every edge of every triangulation is an inner edge. -/
theorem puncturedTorus_isInnerEdge (T : ModelTriangulation torusGroup Cusp (Fin 3)) (i : Fin 3) :
    T.IsInnerEdge i :=
  fun _ _ h => exists_sbtw_of_ne (T.isEdge_of_label_eq_some h).ne

/-- Non-example.  The torus with one puncture.  The group of `puncturedTorus`, the commutator
subgroup of the modular group, acts transitively on the cusps, so that the surface has one
puncture; its three edges are inner edges; and, although the surface has a puncture, no face is
self-folded: the three sides of a face are lifts of three different edges. -/
theorem puncturedTorus_not_isSelfFoldedTriangle :
    MulAction.IsPretransitive torusGroup Cusp ∧ (∀ i : Fin 3, puncturedTorus.IsInnerEdge i) ∧
      ∀ a b c : Cusp, ¬ puncturedTorus.IsSelfFoldedTriangle a b c := by
  refine ⟨inferInstance, puncturedTorus_isInnerEdge _, ?_⟩
  rintro a b c ⟨-, e1, e2, e3, h⟩
  rw [isEdge_puncturedTorus] at e1 e2 e3
  rcases h with h | h | h
  · exact torusLabel_ne e1 e2 e3 h
  · exact torusLabel_ne e2 e3 e1 h
  · exact torusLabel_ne e3 e1 e2 h

/-- Value.  The exchange matrix of the torus with one puncture is the matrix (45) of Fock and
Goncharov: the two faces have the same cyclic order of their sides, so that the entries off the
diagonal are `2` and `-2`. -/
theorem puncturedTorus_exchangeMatrix :
    puncturedTorus.exchangeMatrix = !![0, 2, -2; -2, 0, 2; 2, -2, 0] := by
  ext i j
  simp only [exchangeMatrix, Matrix.of_apply, puncturedTorus_isInnerEdge, and_self, if_true,
    adjacency_puncturedTorus]
  revert i j
  decide

/-- Value.  A diagonal exchange of the torus with one puncture, in any of its three edges,
changes the sign of the exchange matrix, as Fock and Goncharov note after (45). -/
theorem puncturedTorus_exchangeMatrix_of_isFlip
    {T' : ModelTriangulation torusGroup Cusp (Fin 3)}
    {k : Fin 3} (hf : puncturedTorus.IsFlip T' k) :
    T'.exchangeMatrix = -puncturedTorus.exchangeMatrix := by
  have key : ∀ h j : Fin 3, T'.adjacency h j = -puncturedTorus.adjacency h j := by
    intro h j
    by_cases hj : j = k
    · subst hj
      exact hf.adjacency_right h
    · by_cases hh : h = k
      · subst hh
        have e := hf.adjacency_right j
        unfold adjacency at e ⊢
        linarith
      · rw [hf.adjacency_of_ne hh hj, cornerCount_puncturedTorus, cornerCount_puncturedTorus,
          adjacency_puncturedTorus, adjacency_puncturedTorus, adjacency_puncturedTorus]
        clear hf
        revert h j k
        decide
  ext h j
  simp only [exchangeMatrix, Matrix.of_apply, Matrix.neg_apply, puncturedTorus_isInnerEdge,
    and_self, if_true, key, neg_neg]

/-- Example.  The torus with one puncture has a diagonal exchange, in the edge `1`, and the
exchange matrix after it is the opposite of the matrix (45). -/
theorem exists_isFlip_puncturedTorus_exchangeMatrix :
    ∃ T' : ModelTriangulation torusGroup Cusp (Fin 3), puncturedTorus.IsFlip T' 1 ∧
      T'.exchangeMatrix = !![0, -2, 2; 2, 0, -2; -2, 2, 0] := by
  obtain ⟨T', hf, -⟩ := exists_isFlip_puncturedTorus
  refine ⟨T', hf, ?_⟩
  rw [puncturedTorus_exchangeMatrix_of_isFlip hf, puncturedTorus_exchangeMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Value.  The cluster coordinates of the three edges of the torus with one puncture satisfy
`X i * X (i + 1) = q ^ 4 • (X (i + 1) * X i)`, the indices being read modulo `3`. -/
theorem puncturedTorus_xGen_mul_xGen (q : Rˣ) (i : Fin 3) :
    puncturedTorus.xGen q i * puncturedTorus.xGen q (i + 1) =
      ((q ^ 4 : Rˣ) : R) • (puncturedTorus.xGen q (i + 1) * puncturedTorus.xGen q i) := by
  have h : puncturedTorus.exchangeMatrix i (i + 1) = 2 := by
    rw [puncturedTorus_exchangeMatrix]
    revert i
    decide
  rw [xGen_mul_xGen, h]
  rfl

/-- Value.  The Casimir of the puncture of the torus.  The weight `1` on each of the three
edges is in the kernel of the exchange form, since the rows of the matrix (45) add up to zero,
and its basis vector, the product of the three cluster coordinates up to a power of `q`, is
central in the skew field of fractions of the quantum torus of the seed. -/
theorem puncturedTorus_toFractionField_e_mul_comm (q : Rˣ)
    (x : FractionField R q puncturedTorus.exchangeForm) :
    toFractionField q puncturedTorus.exchangeForm (e q puncturedTorus.exchangeForm fun _ => 1) *
        x =
      x * toFractionField q puncturedTorus.exchangeForm
        (e q puncturedTorus.exchangeForm fun _ => 1) := by
  refine toFractionField_e_mul_comm_of_exchangeForm_eq_zero puncturedTorus q (fun b => ?_) x
  have h1 : ∀ i : Fin 3, Function.extend Subtype.val
      (fun _ : {i : Fin 3 // puncturedTorus.IsInnerEdge i} => (1 : ℤ)) 0 i = 1 := fun i =>
    Subtype.val_injective.extend_apply _ _ ⟨i, puncturedTorus_isInnerEdge _ i⟩
  show ∑ i, ∑ j, puncturedTorus.exchangeMatrix i j *
    (Function.extend Subtype.val (fun _ : {i : Fin 3 // puncturedTorus.IsInnerEdge i} => (1 : ℤ))
      0 i * Function.extend Subtype.val b 0 j) = 0
  simp only [h1, one_mul, puncturedTorus_exchangeMatrix, Fin.sum_univ_three, Int.reduceNeg,
    Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    zero_mul, Matrix.cons_val_one, zero_add, Matrix.cons_val, neg_mul, add_zero]
  ring

/-- Value.  The coordinate change of the diagonal exchange of the torus with one puncture in
the edge `1`, Case 4 of Bonahon and Liu, where the opposite sides of the square are lifts of one
edge: every family of coordinate changes inverts the generator of the edge `1` and multiplies
the generator of the edge `2`, of adjacency number `2`, by the two factors `1 + κ Y₁` and
`1 + κ ^ 3 Y₁`. -/
theorem puncturedTorus_apply_innerFractionGen (κ : Rˣ)
    (Θ : ∀ T T' : ModelTriangulation torusGroup Cusp (Fin 3),
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ)
    (hΘ : IsCoordinateChange κ Θ) {T' : ModelTriangulation torusGroup Cusp (Fin 3)}
    (hf : puncturedTorus.IsFlip T' 1) (h1 : puncturedTorus.IsInnerEdge 1)
    (h2 : puncturedTorus.IsInnerEdge 2) (h1' : T'.IsInnerEdge 1) (h2' : T'.IsInnerEdge 2) :
    Θ puncturedTorus T' (T'.innerFractionGen κ 1 h1') =
        (puncturedTorus.innerFractionGen κ 1 h1)⁻¹ ∧
      Θ puncturedTorus T' (T'.innerFractionGen κ 2 h2') =
        (1 + (κ : R) • puncturedTorus.innerFractionGen κ 1 h1) *
          (1 + (κ : R) ^ 3 • puncturedTorus.innerFractionGen κ 1 h1) *
            puncturedTorus.innerFractionGen κ 2 h2 :=
  ⟨(hΘ.2.2.2 _ _ 1 h1 h1' hf).1,
    apply_innerFractionGen_of_adjacency_eq_two hΘ hf h1 h1' h2 h2' (by decide)
      ((adjacency_puncturedTorus 2 1).trans (by decide))⟩

/-- Value.  In the same diagonal exchange, every family of coordinate changes multiplies the
generator of the edge `0`, of adjacency number `-2`, by the inverse of the two factors
`1 + κ Y₁⁻¹` and `1 + κ ^ 3 Y₁⁻¹`, as in Case 4 of Bonahon and Liu. -/
theorem puncturedTorus_apply_innerFractionGen_zero (κ : Rˣ)
    (Θ : ∀ T T' : ModelTriangulation torusGroup Cusp (Fin 3),
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ)
    (hΘ : IsCoordinateChange κ Θ) {T' : ModelTriangulation torusGroup Cusp (Fin 3)}
    (hf : puncturedTorus.IsFlip T' 1) (h0 : puncturedTorus.IsInnerEdge 0)
    (h1 : puncturedTorus.IsInnerEdge 1) (h0' : T'.IsInnerEdge 0) (h1' : T'.IsInnerEdge 1) :
    Θ puncturedTorus T' (T'.innerFractionGen κ 0 h0') =
      ((1 + (κ : R) • (puncturedTorus.innerFractionGen κ 1 h1)⁻¹) *
        (1 + (κ : R) ^ 3 • (puncturedTorus.innerFractionGen κ 1 h1)⁻¹))⁻¹ *
          puncturedTorus.innerFractionGen κ 0 h0 :=
  apply_innerFractionGen_of_adjacency_eq_neg_two hΘ hf h1 h1' h0 h0' (by decide)
    ((adjacency_puncturedTorus 0 1).trans (by decide))

end PuncturedTorus

/-! ### The exchange matrix of the glued surface -/

section SurfaceExchangeMatrix

variable {X : Type*} [TopologicalSpace X] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → X} {cusp : C → Filter E} {ι : Type*}

/-- Link.  The exchange matrix of Fock and Goncharov is the exchange matrix of Muller without
the rows of the boundary edges.  An ideal triangulation `T` with finitely many edges covers the
ideal triangulation `T₀` of the surface glued from finitely many triangles along a table `side`
of their sides: the map `π` sends a corner of a lifted face to the corner of a triangle with the
same indices of sides, is invariant under the group, reaches every corner, and identifies two
corners only when an element of the group maps one to the other.  The inner edges of `T` are the
edges of `T₀` that are not boundary edges, the columns of Muller's matrix; on the inner edges
the exchange matrix of `T` is the signed count of corners of the table, which Muller counts
clockwise at the vertices, as Fock and Goncharov do for polygons.  (Their formula (44) counts
clockwise around the triangles, which gives the opposite matrix.)  When no triangle of the table is
self-folded this count is the skew-adjacency matrix of `T₀`, and the row of an inner edge of `T` is
its row in the exchange matrix `Surface.IdealTriangulation.exchangeMatrix` of `T₀`; at a self-folded
triangle the two differ, the row of the folded edge being zero here and the row of the loop there.
-/
theorem exists_surface_exchangeMatrix [Finite ι] [DecidableEq ι]
    (T : IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (side : Fin n → Fin 3 → ι)
      (T₀ : Surface.IdealTriangulation (Surface.IdealRealization side) (Fin n) ι)
      (π : C × C × C → Fin n × Fin 3),
      T₀.side = side ∧
      (∀ i j p, p ∈ T.cornerSet i j →
        side (π p).1 (π p).2 = i ∧ side (π p).1 ((π p).2 + 2) = j) ∧
      (∀ i j p (g : G), p ∈ T.cornerSet i j → π (g • p) = π p) ∧
      (∀ c, ∃ i j, ∃ p ∈ T.cornerSet i j, π p = c) ∧
      (∀ i j i' j' p p', p ∈ T.cornerSet i j → p' ∈ T.cornerSet i' j' → π p = π p' →
        ∃ g : G, g • p = p') ∧
      (∀ i, T.IsInnerEdge i ↔ ¬ T₀.IsBoundaryEdge i) ∧
      (∀ i j, T.IsInnerEdge i → T.IsInnerEdge j →
        T.exchangeMatrix i j = Surface.skewAdjacency side i j) ∧
      ((∀ f, Function.Injective (side f)) →
        (∀ i j, T.IsInnerEdge i → T.IsInnerEdge j →
          T.exchangeMatrix i j = T₀.skewAdjacency i j) ∧
        ∀ (i j : ι) (hj : ¬ T₀.IsBoundaryEdge j), T.IsInnerEdge i →
          T.exchangeMatrix i j = T₀.exchangeMatrix i ⟨j, hj⟩) := by
  have := T.isFareyAction
  obtain ⟨n, side, T₀, π, hside, hadj, hπ, hinv, hsurj, hinj, hb⟩ :=
    T.exists_surface_lift_isBoundaryEdge
  have key : ∀ i j, T.IsInnerEdge i → T.IsInnerEdge j →
      T.exchangeMatrix i j = Surface.skewAdjacency side i j := by
    intro i j hi hj
    rw [exchangeMatrix, Matrix.of_apply, if_pos ⟨hi, hj⟩, hadj]
    change -∑ f, ∑ k : Fin 3,
      ((Pi.single i 1 : ι → ℤ) (side f (k + 1)) * (Pi.single j 1 : ι → ℤ) (side f k) -
        (Pi.single i 1 : ι → ℤ) (side f k) * (Pi.single j 1 : ι → ℤ) (side f (k + 1))) =
      ∑ f, ∑ k : Fin 3,
        ((if side f k = i ∧ side f (k + 1) = j then 1 else 0) -
          (if side f k = j ∧ side f (k + 1) = i then 1 else 0))
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.single_apply, ite_and]
    split_ifs <;> simp
  refine ⟨n, side, T₀, π, hside, hπ, hinv, hsurj, hinj, hb, key, fun hfold => ?_⟩
  have key' : ∀ i j, T.IsInnerEdge i → T.IsInnerEdge j →
      T.exchangeMatrix i j = T₀.skewAdjacency i j := by
    intro i j hi hj
    rw [T₀.skewAdjacency_eq, hside]
    exact key i j hi hj
  exact ⟨key', fun i j hj hi => key' i j hi ((hb j).mpr hj)⟩

/-- Link, for the surface of the structure.  Let `T` be the lift of the ideal triangulation
`T₀` of a space `S` through the corner map `π`: any surface of the last field of the structure,
not only the one glued from the lifted faces.  Then the inner edges of `T` are the edges of `T₀`
that are not boundary edges; on the inner edges the exchange matrix of `T` is the signed count
of corners of `T₀`; and when `T₀` has no self-folded triangle this count is the skew-adjacency
matrix of `T₀`, and the row of an inner edge of `T` is its row in the exchange matrix
`Surface.IdealTriangulation.exchangeMatrix` of `T₀`. -/
theorem exchangeMatrix_eq_of_isLiftOf [DecidableEq ι] (T : IdealTriangulation G p cusp ι)
    {S : Type*} [TopologicalSpace S] {n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3} (h : IsLiftOf T T₀ π) :
    (∀ i, T.IsInnerEdge i ↔ ¬ T₀.IsBoundaryEdge i) ∧
      (∀ i j, T.IsInnerEdge i → T.IsInnerEdge j →
        T.exchangeMatrix i j = Surface.skewAdjacency T₀.side i j) ∧
      ((∀ f, Function.Injective (T₀.side f)) →
        (∀ i j, T.IsInnerEdge i → T.IsInnerEdge j →
          T.exchangeMatrix i j = T₀.skewAdjacency i j) ∧
        ∀ (i j : ι) (hj : ¬ T₀.IsBoundaryEdge j), T.IsInnerEdge i →
          T.exchangeMatrix i j = T₀.exchangeMatrix i ⟨j, hj⟩) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hb : ∀ i, T.IsInnerEdge i ↔ ¬ T₀.IsBoundaryEdge i :=
    T.forall_exists_sbtw_iff_not_isBoundaryEdge_of_corner_map T₀ π h1 h2 h3 h4
  have key : ∀ i j, T.IsInnerEdge i → T.IsInnerEdge j →
      T.exchangeMatrix i j = Surface.skewAdjacency T₀.side i j := by
    intro i j hi hj
    rw [exchangeMatrix, Matrix.of_apply, if_pos ⟨hi, hj⟩,
      T.adjacency_eq_edgeForm_of_corner_map T₀ π h1 h2 h3 h4]
    change -∑ f, ∑ k : Fin 3,
      ((Pi.single i 1 : ι → ℤ) (T₀.side f (k + 1)) * (Pi.single j 1 : ι → ℤ) (T₀.side f k) -
        (Pi.single i 1 : ι → ℤ) (T₀.side f k) * (Pi.single j 1 : ι → ℤ) (T₀.side f (k + 1))) =
      ∑ f, ∑ k : Fin 3,
        ((if T₀.side f k = i ∧ T₀.side f (k + 1) = j then 1 else 0) -
          (if T₀.side f k = j ∧ T₀.side f (k + 1) = i then 1 else 0))
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.single_apply, ite_and]
    split_ifs <;> simp
  refine ⟨hb, key, fun hfold => ?_⟩
  have key' : ∀ i j, T.IsInnerEdge i → T.IsInnerEdge j →
      T.exchangeMatrix i j = T₀.skewAdjacency i j := by
    intro i j hi hj
    rw [T₀.skewAdjacency_eq]
    exact key i j hi hj
  exact ⟨key', fun i j hj hi => key' i j hi ((hb j).mpr hj)⟩

end SurfaceExchangeMatrix

end ClusterSeedSanity

end FareySet
