/-
The isomorphism between the two forms of the Birman–Wenzl–Murakami algebra.
-/
import Canon.Lemmas.Links2.BMW.Forms

/-!
# The two forms of the Birman–Wenzl–Murakami algebra

The skein relation of the algebra is written as `g + g⁻¹ = z (1 + e)`, after Birman and Wenzl, or as
`g - g⁻¹ = z (e - 1)`, after Goodman and Hauschild. When `-1` has a square root the two algebras are
isomorphic.

## Main definitions

* `Published2.BMW.toBirmanWenzl`: the isomorphism from the second form to the first.
-/

namespace Published2.BMW

variable {R : Type*} [CommRing R]

/-- The isomorphism between the two forms of the Birman–Wenzl–Murakami algebra on `n` strands, over
a commutative ring with a unit `j` such that `j² = -1`. It goes from the algebra of Goodman and
Hauschild with the parameters `λ = j⁻¹ a`, `δ = -((a + a⁻¹) / z - 1)` and `j⁻¹ z` to the algebra of
Birman and Wenzl with the parameters `a` and `z`, and it sends the crossing `g i` to `j g i` and the
generator `e i` to `-e i`.

See more: standard textbooks
Convention: the first algebra has the relation `g - g⁻¹ = (j⁻¹ z) (e - 1)`, as the Dubrovnik form of Kauffman's polynomial, and the second one `g + g⁻¹ = z (1 + e)`. -/
noncomputable def toBirmanWenzl (a z : Rˣ) {j : Rˣ} (hj : j ^ 2 = -1) (n : ℕ) :
    BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n ≃ₐ[R]
      BMWAlgebraB R a z n :=
  .ofBijective
    (BWMAlgebra.lift (G := fun i => j • BMWAlgebraB.g a z i) (E := fun i => -BMWAlgebraB.e a z i)
      (relations_smul_g a z hj))
    (bijective_lift a z hj)

end Published2.BMW
