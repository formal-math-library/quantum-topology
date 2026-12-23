/-
Edge bases of a bipartite graph in a planar algebra, after S. Morrison and K. Walker.
-/
import Canon.PlanarAlgebra.Shaded.PrincipalGraph

/-!
# Edge bases of a bipartite graph in a planar algebra

A subfactor planar algebra of finite depth maps to the planar algebra of its principal graph. The
map depends on a choice: a minimal projection for every vertex, and for every edge, in each of its
two directions, a map between the projections at its ends, one of them with a further strand. These
maps are to form orthonormal bases.

All points of a disc lie on its top edge. An element whose first `b` points are outgoing and whose
last `a` points are incoming is a map from `a` strands to `b` strands. Two maps are composed by
joining the incoming points of the first one to the outgoing points of the second one.

## Main definitions

* `Published.PlanarAlgebra.join`: two elements joined along some of their points.
* `Published.PlanarAlgebra.EdgeBasis`: minimal projections at the vertices and orthonormal bases at
  the edges of a bipartite graph.
-/

noncomputable section

open ShadedPlanar

universe u v

namespace Published.PlanarAlgebra

/-- The tangle that joins two discs along `j` strings: the second disc lies on the right of the
first one, and its first `j` points are joined to the last `j` points of the first disc. -/
def joinTangle (s : Bool) {k l m j : ℕ} (hk : j ≤ 2 * k) (hl : j ≤ 2 * l) (hm : k + l = m + j) :
    Picture (fun i : Bool => ((s, bif i then l else k) : Colour)) (s, m) where
  word := Slice.disc 0 false :: Slice.disc (2 * k) true :: maxes (2 * k - j) j
  valid := by
    refine ⟨⟨Nat.le_refl 0, by simp [shade]⟩, ⟨by simp [Slice.inp, Slice.out],
      by simp [shade]⟩, ?_⟩
    have h := valid_maxes (fun i : Bool => ((s, bif i then l else k) : Colour)) s
      (p := 2 * k - j) (a := 2 * m) (by omega) j
    convert h using 1
    simp [Slice.inp, Slice.out]
    omega
  nodup := by simp [discs_cons, discs_maxes, Slice.name?]
  mem i := by cases i <;> simp [discs_cons, Slice.name?]

variable {P : Colour → Type u} (O : Operations P)

/-- Two elements joined along `j` strings: the last `j` points of `x` are joined to the first `j`
points of `y`. -/
def join {s : Bool} {k l m : ℕ} (j : ℕ) (x : P (s, k)) (y : P (s, l)) (hk : j ≤ 2 * k)
    (hl : j ≤ 2 * l) (hm : k + l = m + j) : P (s, m) :=
  O.act (joinTangle s hk hl hm) fun
    | false => x
    | true => y

variable {V : Type v} {G : BipartiteMultigraph V}

/-- Half the number of points of a map from `d v` strands and one more strand to `d w` strands. -/
def mid (d : V → ℕ) (v w : V) : ℕ :=
  (d v + d w + 1) / 2

section Edge

variable {d : V → ℕ} (hd : ∀ v, (d v).bodd = G.side v) {v w : V} (i : Fin (G.adj v w))

include hd i in
/-- The ends of an edge lie on different sides, so that the map of an edge has an even number of
points. -/
theorem two_mul_mid : 2 * mid d v w = d v + d w + 1 := by
  have h := G.side_ne v w (by have := i.2; omega)
  rw [← hd, ← hd] at h
  have hv := Nat.bodd_add_div2 (d v)
  have hw := Nat.bodd_add_div2 (d w)
  unfold mid
  cases h1 : (d v).bodd <;> cases h2 : (d w).bodd <;> simp_all <;> omega

/-- The composite `x y*` of two maps from the strands at `v` and one more strand to the strands at
`w`. -/
def mulStar (x y : P (false, mid d v w)) : P (false, d w) :=
  join O (d v + 1) x (O.star y) (by have := two_mul_mid hd i; omega)
    (by have := two_mul_mid hd i; omega) (by have := two_mul_mid hd i; omega)

/-- The composite `x* y` of two maps from the strands at `v` and one more strand to the strands at
`w`. -/
def starMul (x y : P (false, mid d v w)) : P (false, d v + 1) :=
  join O (d w) (O.star x) y (by have := two_mul_mid hd i; omega)
    (by have := two_mul_mid hd i; omega) (by have := two_mul_mid hd i; omega)

/-- The adjoint of a map `x` from the strands at `v` and one more strand to the strands at `w`, with
the further strand bent around the right to the other end, followed by a map `p` of the strands at
`v`. It is a map from the strands at `w` and one more strand to the strands at `v`. -/
def bend (p : P (false, d v)) (x : P (false, mid d v w)) : P (false, mid d w v) :=
  join O (d v) p (O.star x) (by omega) (by have := two_mul_mid hd i; omega)
    (by have := two_mul_mid hd i; have := two_mul_mid hd (i.cast (G.adj_comm v w)); omega)

end Edge

variable [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]

/-- An *edge basis* of a finite bipartite graph in a planar algebra. It consists of a minimal
projection `p` for every vertex, on an even number of strands on the side `+` and on an odd number
of strands on the side `-`, and of a map `b` from the strands at `v` and one more strand to the
strands at `w` for every edge from `v` to `w`, such that

* the maps of the edges from `v` to `w` are orthonormal: `b b*` is the projection at `w`, and
  `b b'*` is zero for two different edges,
* the maps of all edges at `v` are complete: the sum of the `b* b` is the projection at `v` with a
  further strand,
* the map of an edge in the other direction is the adjoint with the further strand bent to the other
  end, times the square root of the ratio of the traces of the projections at `v` and at `w`.

For a subfactor planar algebra of finite depth and its principal graph, with the projections that
the vertices stand for, these are the choices on which the map to the graph planar algebra depends.

See more: standard notion (Jones and Penneys, The embedding theorem for finite depth subfactor planar algebras,
arXiv:1007.3173, §§3–4 (after Morrison and Walker, 2010))
Convention: the further strand is the last one on the right; the maps are normalised by `b b* = p`, not by the trace, and this forces the factor at the reversed edge; the graph may be any finite bipartite graph, and projections at different vertices may be equivalent. -/
structure EdgeBasis [Fintype V] (G : BipartiteMultigraph V) where
  /-- The number of strands of the projection at a vertex. -/
  depth : V → ℕ
  bodd_depth : ∀ v, (depth v).bodd = G.side v
  /-- The projection at a vertex. -/
  proj : ∀ v, P (false, depth v)
  isMinimalProjection : ∀ v, O.IsMinimalProjection (proj v)
  /-- The map of an edge from `v` to `w`, from the strands at `v` and one more strand to the strands
  at `w`. -/
  box : ∀ v w, Fin (G.adj v w) → P (false, mid depth v w)
  mulStar_box : ∀ v w i j,
    mulStar O bodd_depth i (box v w i) (box v w j) = if i = j then proj w else 0
  sum_starMul_box : ∀ v,
    ∑ w, ∑ i, starMul O bodd_depth i (box v w i) (box v w i) = O.incl (proj v)
  box_reverse : ∀ v w i, box w v (i.cast (G.adj_comm v w)) =
    (√((O.rightTrace (proj v)).re / (O.rightTrace (proj w)).re) : ℂ) •
      bend O bodd_depth i (proj v) (box v w i)

/-- The weight of a vertex: the trace of its projection. -/
def EdgeBasis.weight {O : Operations P} [Fintype V] (B : EdgeBasis O G) (v : V) : ℝ :=
  (O.rightTrace (B.proj v)).re

end Published.PlanarAlgebra
