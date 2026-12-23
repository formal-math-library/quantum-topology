import Canon.Tangle.Higher.Framing

/-!
# Simplices of the spaces of framed tangles

For natural numbers `r`, `e`, `n`, a framed `n`-dimensional tangle in `ℝ^r × ℝ^e × ℝ^n` is an
embedded `n`-dimensional bordism in `ℝ^r × ℝ^(e+n)`, cut in all of the `e + n` box directions,
together with a framing of its manifold: a nullhomotopy of the Gauss map to the Grassmannian of
`(r + e)`-planes of `ℝ^(r+e+n)`, ending at the coordinate plane `ℝ^r × ℝ^e × 0`.  This file
defines the smooth families of such tangles over the extended simplices
(`HigherTangle.TangSimplex`); their simplicial structure is in `Canon.Tangle.Higher.Tang`.

## Main definitions

* `HigherTangle.TangSimplex r e n k l`: the `l`-simplices of the level `k`.
-/

namespace HigherTangle

/-- An `l`-simplex of the level `k` of the `(e+n)`-uple simplicial space of framed
`n`-dimensional tangles in `ℝ^r × ℝ^e × ℝ^n`.  It consists of an `l`-simplex of the space of
`n`-dimensional bordisms embedded in `ℝ^r × ℝ^(e+n)` with intervals in all of the `e + n` box
directions, that is a smooth family of manifolds `M_s` over the extended simplex, and of a framing
of every fibre `M_s` as a submanifold of codimension `r + e` of `ℝ^(r+e+n)` with base plane
`ℝ^r × ℝ^e × 0`, such that the homotopies of the fibres form one continuous map in the point of
the manifold, the parameter `s` and the time.

The first `e` directions deloop. A manifold of dimension `n` cannot be cut there, so it misses the
intervals of these directions: a level with a single interval in one of them holds only the empty
tangle, and with two intervals in each, `k i = 1`, the manifold lies between the walls. A framed
point, for `n = 0`, is thus a cell of dimension `e`, and the cells of smaller dimension are trivial.

See more: lurie-classification-tft-cobordism-hypothesis p.105
See more: ayala-francis-cobordism-hypothesis p.18
Convention: the tangles are the embedded bordisms of Calaque and Scheimbauer in `ℝ^r` times an open box, with `ℝ^r` in place of the open unit disk; the framing is Lurie's nullhomotopy of the Gauss map, based at the plane of the first `r + e` coordinates, and families of framings are continuous. -/
structure TangSimplex (r e n : ℕ) (k : Fin (e + n) → ℕ) (l : ℕ)
    extends HigherBord.PBordSimplex r n (e + n) k l where
  /-- A framing of each fibre. -/
  framing (s : HigherBord.ExtSimplex l) :
    Framing (StableFraming.self _) (r + e) (fibre M s) (basePlane r e n)
  /-- The framings of the fibres are jointly continuous. -/
  continuous_framing : Continuous fun p :
      {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × HigherBord.ExtSimplex l // q.1 ∈ fibre M q.2} ×
        unitInterval => (framing p.1.1.2).toFun ⟨p.1.1.1, p.1.2⟩ p.2

end HigherTangle
