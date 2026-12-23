/-
The subspace of the skein module of a lens space spanned by the low powers of the core.
-/
import Canon.Skein.LensSpace

/-!
# The subspace `V` of the skein module of a lens space

The Kauffman bracket skein module of the lens space `L(p, q)` is, after Frohman and Gelca, the
tensor product of the skein modules of two solid tori over the skein algebra of the torus.  The
skein module of a solid torus is the polynomial ring in the class `α` of its core, and Frohman
and Gelca call `V` the subspace of the tensor product spanned by the classes `1 ⊗ αᵏ` with
`0 ≤ k ≤ [p/2]`.  Their proof of the theorem of Hoste and Przytycki shows that `V` is the whole
skein module.

## Main definitions

* `Skein.LensSkein.coreSubspace R A a b p q`: the subspace `V`.
-/

namespace Skein

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The subspace `V` of the Kauffman bracket skein module of the lens space `L(p, q)`.  Here `p`
is a positive integer, and the lens space is glued from two solid tori by a matrix `(a p; b q)`
of determinant `-1`, so that `q` is prime to `p`.  Its skein module is the tensor product of the
skein modules of the two solid tori over the skein algebra of the torus, with
`x_{m,n} ⊗ 1 = 1 ⊗ x_{am+pn, bm+qn}`.  Let `α` be the class in a solid torus of a curve that
runs once around it, parallel to the core, and let `αᵏ` be its powers in the skein algebra of
the solid torus, the polynomial ring in `α`.  Then `V` is the span of the `[p/2] + 1` elements
`1 ⊗ 1, 1 ⊗ α, …, 1 ⊗ α^[p/2]`, where `[p/2]` is the greatest integer not exceeding `p/2`.

See more: frohman-gelca-torus p.9
Convention: `p` is a natural number and `[p/2]` is `p / 2`; any commutative ring `R` and unit `A` stand for `ℂ` and the non-zero number `t`, and the span is taken over `R`; the skein module is `Skein.LensSkein` and `1 ⊗ αᵏ` is `Skein.LensSkein.corePow`; the span is written for all `a`, `b`, `p`, `q`, but it is the `V` of the source only for `p > 0` and `a q - b p = -1`. -/
noncomputable def LensSkein.coreSubspace (a b : ℤ) (p : ℕ) (q : ℤ) :
    Submodule R (LensSkein R A a b p q) :=
  Submodule.span R (Set.range fun k : Fin (p / 2 + 1) => LensSkein.corePow R A a b p q k)

end Skein
