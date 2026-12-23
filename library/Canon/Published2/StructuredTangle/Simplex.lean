import Canon.Published2.StructuredTangle.NormalStructure

/-!
# Families of tangles with a tangential structure

An `n`-dimensional tangle in `ℝ^r × ℝ^e × ℝ^n`, cut in the last `e + n` directions, has a normal
plane of dimension `r + e` at each of its points.  For a space `P` with a map `θ` to the
Grassmannian of these planes, a `(P, θ)`-structure on the tangle is a lift of the normal planes to
`P`.

## Main definitions

* `Published2.StructuredTangle.Simplex θ k l`: families of tangles with a `(P, θ)`-structure.
-/

open HigherBord HigherTangle

namespace Published2.StructuredTangle

/-- A **family of tangles with a `(P, θ)`-structure** over the extended `l`-simplex, an `l`-simplex
of the space of such tangles with `k i + 1` intervals in the `i`-th direction: a smooth family of
`n`-dimensional bordisms embedded in `ℝ^r × ℝ^(e+n)`, with a lift of the normal planes of every
member to `P`, jointly continuous in the point and the parameter.

See more: schommer-pries-invertible-tft p.21
See more: lurie-classification-tft-cobordism-hypothesis p.109
Convention: families of tangles and their intervals are those of the framed tangles of the library; normal planes in place of the tangent planes of the first source. -/
structure Simplex {r e n : ℕ} {P : Type} [TopologicalSpace P]
    (θ : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))))
    (k : Fin (e + n) → ℕ) (l : ℕ) extends PBordSimplex r n (e + n) k l where
  /-- The structure of each member. -/
  struct (s : ExtSimplex l) : NormalStructure (StableFraming.self _) θ (fibre M s)
  /-- The lifts of the members are jointly continuous. -/
  continuous_struct : Continuous fun p :
      {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l // q.1 ∈ fibre M q.2} =>
        (struct p.1.2).lift ⟨p.1.1, p.2⟩

end Published2.StructuredTangle
