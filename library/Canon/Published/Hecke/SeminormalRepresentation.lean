import Canon.Hecke.Tower
import Canon.Lemmas.Links.Hecke.SeminormalRelations

/-!
# The seminormal representation of the Hecke algebra

Let `D` be a skew diagram, that is, a finite set of cells that is convex in the product order, and
let `q` be generic. The Hecke algebra of type `A` acts on the vector space with a basis indexed by
the standard tableaux of `D`. For a Young diagram this is the irreducible representation that belongs
to it.

## Main definition

* `Published.Hecke.seminormalRepresentation`: the seminormal representation.
-/

namespace Published.Hecke

open Published.Young

variable {K : Type*} [Field K]

/-- The *seminormal representation* of the Hecke algebra of type `A` on `m` strands that belongs to a
skew diagram `D` with `m` cells, at a generic parameter `q`. It acts on the vector space with a basis
`v_t` indexed by the standard tableaux `t` of `D`. If `d` is the content of the cell with the number
`i + 1` minus the content of the cell with the number `i`, then the `i`-th generator sends `v_t` to
`s q ^ d / [d]_q v_t + s [d + 1]_q / [d]_q v_t'`, where `t'` is obtained from `t` by exchanging the
numbers `i` and `i + 1`, and `v_t' = 0` if `t'` is not standard.

The quadratic relation of the Hecke algebra is `(T - s q) (T + s) = 0` for a unit `s`: the source has
`s = v⁻¹` and `q = v ^ 2`, where this is `T ^ 2 = (v - v⁻¹) T + 1`, and `s = 1` gives the algebra with
the relation `(T - q) (T + 1) = 0`. A skew diagram is a finite set of cells that contains all cells
between any two of its cells in the product order.

See more: crampe-d-andecy-fused-braids-centralisers p.30
See more: crampe-d-andecy-fused-braids-centralisers p.31
Convention: over any field, at a generic parameter, for the algebra with the relation `(T - s q) (T + s) = 0` and a unit `s`; for `s = v⁻¹` and `q = v ^ 2` these are the source's algebra and formula at the parameter `v`; the numbers of the cells and the generators are counted from 0. -/
noncomputable def seminormalRepresentation {a b q : K} {s : Kˣ} (hq : IsGeneric q)
    (ha : a = s * (q - 1)) (hb : b = s ^ 2 * q) (D : Finset (ℕ × ℕ))
    (hD : (D : Set (ℕ × ℕ)).OrdConnected) (m : ℕ) :
    HeckeAlgebraB K a b m →ₐ[K] Module.End K (StandardTableau D m →₀ K) :=
  HeckeAlgebraB.lift a b (fun i => (s : K) • seminormalOperator q i)
    (fun i => by
      rw [smul_mul_smul_comm, seminormalOperator_mul_self hq hD, ha, hb, smul_add, smul_smul,
        smul_smul, map_mul, ← Algebra.smul_def]
      ring_nf)
    (fun i j hij => by
      simp only [smul_mul_smul_comm]
      rw [seminormalOperator_braid hq hD hij])
    (fun i j hij => by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, seminormalOperator_comm hij])

end Published.Hecke
