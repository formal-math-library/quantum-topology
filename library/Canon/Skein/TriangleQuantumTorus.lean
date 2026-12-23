/-
The quantum torus of the ideal triangle.
-/
import Canon.Skein.QuantumTorus

/-!
# The quantum torus of the ideal triangle

Costantino and Lê attach to the ideal triangle the algebra over a commutative ring `R` with a
unit `q` that is presented by three invertible generators `α`, `β`, `γ`, one for each corner arc
of the triangle, and the relations `q αβ = βα`, `q βγ = γβ`, `q γα = αγ`.  It is the quantum
torus of the skew-symmetric matrix with the entries `a 0 1 = a 1 2 = a 2 0 = -1`.

Here the algebra is given with its basis of monomials: it is the quantum torus of the lattice
`ℤ³` for the form `-(k₀ l₁ + k₁ l₂ + k₂ l₀)`, and `α`, `β`, `γ` are the monomials of the three
basis vectors.  That these three elements are invertible, satisfy the three relations and
present the algebra is proved in `Canon.Skein.TriangleQuantumTorus.Sanity`.

## Main definitions

* `Skein.triangleTorusForm`: the form `(k, l) ↦ -(k₀ l₁ + k₁ l₂ + k₂ l₀)` on `ℤ³`.
* `Skein.TriangleQuantumTorus R q`: the quantum torus of the ideal triangle.
* `Skein.TriangleQuantumTorus.gen q i`: its generators `α`, `β`, `γ`, for `i = 0, 1, 2`.
-/

namespace Skein

/-- The biadditive form on `ℤ³` whose quantum torus is that of the ideal triangle:
`triangleTorusForm k l = -(k 0 * l 1 + k 1 * l 2 + k 2 * l 0)`.  Each coordinate is paired with
the next one in the cyclic order `0, 1, 2`, with the sign `-`. -/
def triangleTorusForm : (Fin 3 → ℤ) →+ (Fin 3 → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun k => AddMonoidHom.mk' (fun l => -(k 0 * l 1 + k 1 * l 2 + k 2 * l 0))
    (fun l m => by simp only [Pi.add_apply]; ring))
    (fun k l => AddMonoidHom.ext fun m => by
      simp only [Pi.add_apply, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      ring)

/-- The **quantum torus of the ideal triangle** over a commutative ring `R` with a unit `q`: the
`R`-algebra with invertible generators `α`, `β`, `γ`, attached to the three corner arcs of the
triangle, and the cyclic relations `q αβ = βα`, `q βγ = γβ`, `q γα = αγ`.

It is given as the quantum torus of `ℤ³` for the form `Skein.triangleTorusForm`: the algebra
with a basis of monomials `e k`, `k ∈ ℤ³`, and the product
`e k * e l = q ^ (-(k₀ l₁ + k₁ l₂ + k₂ l₀)) • e (k + l)`.  The generators are the monomials of
the three basis vectors, `Skein.TriangleQuantumTorus.gen q i`.  It is the quantum torus of the
skew-symmetric matrix `(a i j)` with `a 0 1 = a 1 2 = a 2 0 = -1`, in the sense that
`x i * x j = q ^ a i j • (x j * x i)` for its generators.

See more: costantino-le-stated-skein p.61
See more: costantino-le-stated-skein p.60
See more: costantino-le-stated-skein p.8
Convention: the algebra is given by its monomial basis `e k`, `k ∈ ℤ³`, with `e k * e l = q ^ (-(k₀ l₁ + k₁ l₂ + k₂ l₀)) • e (k + l)`; `α`, `β`, `γ` are the monomials of the three basis vectors, so `αβ = q⁻¹ • e (1, 1, 0)` and `βα = e (1, 1, 0)`, and cyclically; they present the algebra. -/
def TriangleQuantumTorus (R : Type*) [CommRing R] (q : Rˣ) : Type _ :=
  QuantumTorus R q triangleTorusForm
deriving Ring, Algebra R

/-- The generators of the quantum torus of the ideal triangle: `gen q 0`, `gen q 1`, `gen q 2`
are the elements `α`, `β`, `γ`, the monomials of the three basis vectors of `ℤ³`. -/
noncomputable def TriangleQuantumTorus.gen {R : Type*} [CommRing R] (q : Rˣ) (i : Fin 3) :
    TriangleQuantumTorus R q :=
  QuantumTorus.e q triangleTorusForm (Pi.single i 1)

end Skein
