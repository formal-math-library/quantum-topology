/-
The inclusions into the collage of a map and its two projections.
-/
import Canon.Published2.Collage

/-!
# The maps of a collage

The collage of a map `f : A ⟶ B` of simplicial sets contains `A` and `B`, and it is mapped to `B`
and to the interval `Δ[1]`.

## Main definitions

* `Published2.Collage.source f`: the inclusion of `A` at the time `0`.
* `Published2.Collage.target f`: the inclusion of `B` at the time `1`.
* `Published2.Collage.toTarget f`: the projection to `B`.
* `Published2.Collage.time f`: the projection to `Δ[1]`.
-/

universe u

open CategoryTheory Simplicial

namespace Published2.Collage

variable {A B : SSet.{u}} (f : A ⟶ B)

/-- The *inclusion of the source* `A` into the collage of `f : A ⟶ B`, as the part over the vertex
`0` of `Δ[1]`.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.579.
See more: Riehl–Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853, Definition 3.3.1;
coll(f,B) before Lemma 3.3.4 -/
def source : A ⟶ collage f :=
  SSet.collage.inl f (𝟙 B)

/-- The *inclusion of the target* `B` into the collage of `f : A ⟶ B`, as the part over the vertex
`1` of `Δ[1]`.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.579.
See more: Riehl–Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853, Definition 3.3.1;
coll(f,B) before Lemma 3.3.4 -/
def target : B ⟶ collage f :=
  SSet.collage.inr f (𝟙 B)

/-- The *projection to the target*: it sends a simplex of the collage of `f : A ⟶ B`, which consists
of a map `[n] → [1]`, a simplex of `B` and a partial lift to `A`, to the simplex of `B`.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.579.
See more: Riehl–Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853, Definition 3.3.1;
coll(f,B) before Lemma 3.3.4 -/
def toTarget : collage f ⟶ B where
  app _ := ↾SSet.CollageSimplex.c
  naturality _ _ _ := rfl

/-- The *projection to the interval* `Δ[1]`, which records the time of a simplex of the collage: the
vertices from `A` have the time `0` and those from `B` the time `1`.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.579.
See more: Riehl–Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853, Definition 3.3.1;
coll(f,B) before Lemma 3.3.4 -/
def time : collage f ⟶ Δ[1] :=
  SSet.collage.proj f (𝟙 B)

end Published2.Collage
