/-
The spin representation in dimension three on the quaternions, and the quadratic map of
Seiberg-Witten theory.
-/
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Complex.Basic

/-!
# Spinors in dimension three as quaternions

The spin representation of the Clifford algebra of Euclidean three-space is a complex plane with a
Hermitian metric on which vectors act by skew-Hermitian maps `c(v)` with `c(v)² = -|v|²`.  Here
it is realised on the quaternions `ℍ[ℝ]`: a vector acts by left multiplication with the
corresponding imaginary quaternion, and the complex scalars act by right multiplication with the
numbers `x - y • n`, for a fixed unit vector `n`, read as an imaginary quaternion.  The unit
vector is a parameter because, on a three-manifold with a frame, the complex structure of the
spinor bundle of a nowhere vanishing vector field is the one of its direction at each point.

## Main definitions

* `SeibergWitten.clifford v ψ`: Clifford multiplication `c(v) ψ`.
* `SeibergWitten.spinorSMul n z ψ`: the product of the complex number `z` and the spinor `ψ`.
* `SeibergWitten.spinorInner n ψ φ`: the Hermitian scalar product of spinors.
* `SeibergWitten.quadratic n ψ`: the quadratic map `q(ψ)`, an imaginary valued linear form on
  vectors.
* `SeibergWitten.quadraticPolar n ψ φ`: its polarisation `q(ψ, φ)`.
-/

open Quaternion

noncomputable section

namespace SeibergWitten

/-- The imaginary quaternion `v 0 • i + v 1 • j + v 2 • k` with the coordinates of the vector
`v`. -/
def imQ (v : Fin 3 → ℝ) : ℍ[ℝ] := ⟨0, v 0, v 1, v 2⟩

/-- Clifford multiplication of the spin representation in dimension three, on the quaternions:
the vector `v` of Euclidean three-space, given by its coordinates in a positively oriented
orthonormal basis `e₁, e₂, e₃`, acts on the spinor `ψ`, a quaternion, by left multiplication with
the imaginary quaternion `v 0 • i + v 1 • j + v 2 • k`.  Hence `c(v) c(v) = -|v|²` and
`c(e₁) c(e₂) c(e₃) = i j k = -1`.  It commutes with the complex scalars of
`SeibergWitten.spinorSMul`, and in a suitable unitary basis the matrices of
`c(e₁), c(e₂), c(e₃)` are `-i σ₁, -i σ₂, -i σ₃` for the Pauli matrices.

See more: bohn-intro-sw-3-manifolds p.13
Convention: spinors are quaternions in place of pairs of complex numbers, and `c(v)` is left multiplication by the imaginary quaternion of `v`; as in the source `e₁ e₂ e₃` acts as `-1`, and in the unitary basis `1, j` for the complex structure of `e₃` the matrices of the `c(e_k)` are the `-i σ_k`. -/
def clifford (v : Fin 3 → ℝ) (ψ : ℍ[ℝ]) : ℍ[ℝ] := imQ v * ψ

/-- The complex structure of the space of spinors attached to the unit vector `n`: the complex
number `z = x + y i` times the spinor `ψ` is the quaternion `ψ * (x - y • n)`, with `n` read as an
imaginary quaternion.  So multiplication by `i` is right multiplication by `-n`; it commutes with
Clifford multiplication.  For this structure the quaternions are the sum of the complex line
spanned by `1`, on which Clifford multiplication by `n` is `-i`, and of the plane of imaginary
quaternions orthogonal to `n`, on which it is `i` and `i` turns a vector `w` into the vector
product `n × w`. -/
def spinorSMul (n : Fin 3 → ℝ) (z : ℂ) (ψ : ℍ[ℝ]) : ℍ[ℝ] :=
  ψ * ((z.re : ℍ[ℝ]) - z.im • imQ n)

/-- The Hermitian scalar product of two spinors, for the complex structure attached to the unit
vector `n`: its real part is the Euclidean scalar product `Re (ψ * star φ)` of the quaternions
`ψ` and `φ`, and its imaginary part is the Euclidean scalar product of `ψ` and `i φ`.  It is
complex linear in `ψ` and conjugate linear in `φ`, and `⟨ψ, ψ⟩` is the square of the norm of the
quaternion `ψ`.

See more: bohn-intro-sw-3-manifolds p.13
Convention: spinors are quaternions, and `x + y i` multiplies a spinor on the right by `x - y n`, with `n` a unit vector read as an imaginary quaternion; the product is complex linear in the first entry as in the source, with the Euclidean product as real part; the formula is kept for every `n`. -/
def spinorInner (n : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) : ℂ :=
  ⟨(ψ * star φ).re, (ψ * star (spinorSMul n Complex.I φ)).re⟩

/-- The quadratic map of Seiberg-Witten theory in dimension three: for a spinor `ψ`, the linear
form `q(ψ)` on vectors with `q(ψ)(v) = -(1/2) ⟨c(v) ψ, ψ⟩`, where `c` is Clifford multiplication
and `⟨ , ⟩` the Hermitian scalar product for the unit vector `n`.  Its values are purely
imaginary, because `c(v)` is skew-Hermitian.

See more: bohn-intro-sw-3-manifolds p.13
Convention: the form `q(ψ)` is given as a complex valued function of the vector `v`, with purely imaginary values, rather than as an element of the imaginary dual space; spinors are quaternions with the complex structure of the unit vector `n`, and the formula is kept for every `n`. -/
def quadratic (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (v : Fin 3 → ℝ) : ℂ :=
  -(1 / 2) * spinorInner n (clifford v ψ) ψ

/-- The polarisation of the quadratic map: the real bilinear map `q(ψ, φ)` on spinors with values
in imaginary valued linear forms on vectors, `q(ψ, φ) = (1/4) (q(ψ + φ) - q(ψ - φ))`, so that
`q(ψ, ψ) = q(ψ)`.

See more: bohn-intro-sw-3-manifolds p.13
Convention: as for the quadratic map, a complex valued function of the vector `v`, for spinors realised as quaternions with the complex structure of the vector `n`. -/
def quadraticPolar (n : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) (v : Fin 3 → ℝ) : ℂ :=
  (1 / 4) * (quadratic n (ψ + φ) v - quadratic n (ψ - φ) v)

end SeibergWitten
