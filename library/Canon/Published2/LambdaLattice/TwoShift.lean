import Canon.Lemmas.Links2.LambdaLattice.TwoShift

/-!
# The 2-shift of a λ-lattice

Every algebra `A i j` of a λ-lattice of commuting squares is isomorphic to the algebra
`A (i + 2) (j + 2)` two steps further along both indices. The isomorphism is written with the
vertical expectations and the Jones projections alone, so no trace is needed. For the higher
relative commutants of a subfactor it is the canonical shift by two steps of the tower.

## Main definition

* `Published2.LambdaLattice.twoShift L hij`: the 2-shift map from `A i j` to `A (i + 2) (j + 2)`,
  for `i ≤ j`.
-/

namespace Published2.LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The **2-shift map** `S i j` of a λ-lattice of commuting squares with modulus `d`, for `i ≤ j`:
the isomorphism of star-algebras from `A i j` onto `A (i + 2) (j + 2)` that sends `x` to
`d ^ (2 j - 2 i + 2)` times the vertical expectation, from `A i (j + 2)` to `A (i + 1) (j + 2)`, of
the product `e (i + 1) e (i + 2) ⋯ e j * x * e (j + 1) e j ⋯ e (i + 1)`.

See more: chen-standard-lambda-lattices p.11
See more: chen-standard-lambda-lattices p.12 -/
noncomputable def twoShift (L : CommutingSquareLattice 𝔄) {i j : ℕ} (hij : i ≤ j) :
    L.alg i j ≃⋆ₐ[ℂ] L.alg (i + 2) (j + 2) :=
  StarAlgEquiv.ofBijective (F := L.alg i j →⋆ₐ[ℂ] L.alg (i + 2) (j + 2))
    { toFun := fun x => ⟨((L.modulus : ℂ) ^ (2 * (j - i) + 2) • L.condL i (j + 2)
        ⟨jonesWord L i j * x * star (jonesWord L i (j + 1)), jonesWord_mul_mul_star_mem x⟩ :
          L.alg (i + 1) (j + 2)), slide_mem hij x⟩
      map_one' := Subtype.ext (slide_one hij)
      map_mul' := fun x y => Subtype.ext (slide_mul hij x y)
      map_zero' := Subtype.ext (slide_zero hij)
      map_add' := fun x y => Subtype.ext (slide_add hij x y)
      commutes' := fun c => Subtype.ext (slide_algebraMap hij c)
      map_star' := fun x => Subtype.ext (slide_star hij x) }
    (slide_bijective hij)

end Published2.LambdaLattice
