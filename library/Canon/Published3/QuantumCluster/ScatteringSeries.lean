import Canon.Cluster.Scattering.Wall
import Canon.Published3.QuantumCluster.FormalSeries
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The scattering series of a compatible pair

Consistent scattering diagrams correspond to the elements of a pronilpotent group, and the functions
of their walls are read off from an element by ordered factorisations.  For the quantum scattering
diagram of a compatible pair `(B, Λ)` the group consists of the formal series with constant term `1`
in the monomials of exponent `B n`, which quasi-commute by the form `Λ`.  This file defines the
factorisations, and the series of the diagram whose incoming walls carry the quantum dilogarithms
of the variables.

## Main definitions

* `Published3.QuantumCluster.IsFactorizationAt x g a b c`: the ordered factorisation of `g` at `x`.
* `Published3.QuantumCluster.incomingLog`: the logarithm of the functions of the incoming walls.
* `Published3.QuantumCluster.IsScatteringSeries E`: the series of the quantum scattering diagram.
-/

namespace Published3.QuantumCluster

open Matrix

/-- The series `a`, `b`, `c` form the **ordered factorisation** of the series `g` at the point `x`,
which is given by its values on the exponents, an additive function: `g = a * b * c`, all three have
the constant coefficient `1`, and an exponent `n ≠ 0` occurs in `a` only if `x n < 0`, in `b` only
if `x n = 0` and in `c` only if `x n > 0`.

See more: ghkk-canonical-bases-cluster p.26
Convention: the factors stand in the order negative, zero, positive; those of the opposite order are the factorisation at `-x`. -/
structure IsFactorizationAt {R : Type*} [CommRing R] {σ : Type*} {q : Rˣ}
    {ω : (σ →₀ ℕ) →+ (σ →₀ ℕ) →+ ℤ} (x : (σ →₀ ℕ) →+ ℝ)
    (g a b c : QuantumPowerSeries R q ω) : Prop where
  /-- The series is the product of the three factors. -/
  eq_mul : g = a * b * c
  /-- The factors have constant coefficient `1`. -/
  coeff_zero : a.coeff 0 = 1 ∧ b.coeff 0 = 1 ∧ c.coeff 0 = 1
  /-- The first factor has terms in negative degrees. -/
  neg : ∀ n ≠ 0, a.coeff n ≠ 0 → x n < 0
  /-- The second factor has terms in degrees on the hyperplane. -/
  zero : ∀ n ≠ 0, b.coeff n ≠ 0 → x n = 0
  /-- The third factor has terms in positive degrees. -/
  pos : ∀ n ≠ 0, c.coeff n ≠ 0 → 0 < x n

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- The form `(a, b) ↦ Λ(B a, B b)` by which the monomials of exponents `B a` and `B b`
quasi-commute, for an exchange matrix `B` and a compatibility matrix `Λ`. -/
noncomputable def pairForm (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ) :
    (ex →₀ ℕ) →+ (ex →₀ ℕ) →+ ℤ :=
  have h (a b : ex →₀ ℕ) :
      Cluster.wallExponent B (a + b) = Cluster.wallExponent B a + Cluster.wallExponent B b := by
    simp only [Cluster.wallExponent, ← mulVec_add]
    congr 1
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
      (fun b => Cluster.wallExponent B a ⬝ᵥ Λ *ᵥ Cluster.wallExponent B b)
      fun b c => by rw [h, mulVec_add, dotProduct_add])
    fun a b => by
      ext c
      simp [h, add_dotProduct]

variable {k : Type*} [Field k] {v : kˣ} {B : Matrix ι ex ℤ} {Λ : Matrix ι ι ℤ}

/-- The **logarithm of the functions of the incoming walls** of the quantum scattering diagram of
the compatible pair `(B, Λ)`: the series `∑ j, log Ψ_q(X j)` over the exchangeable indices, where
`X j` is the monomial of exponent `B (e j)`, `q = v ^ d j` for the diagonal entry `d j` of `Λ * B`,
and `Ψ_q` is the quantum dilogarithm, with
`log Ψ_q(X) = ∑ m ≥ 1, (-1) ^ (m + 1) / (m * (q ^ m - q ^ (-m))) * X ^ m`.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.7
See more: ghkk-canonical-bases-cluster p.28
Convention: the first source has the logarithm of one `Ψ_q(X)`; here those of all incoming walls are added, each with its own `q = v ^ d j`, for a field of characteristic `0` in which `v` is not a root of unity (elsewhere a quotient by `0` is `0`). -/
noncomputable def incomingLog (v : kˣ) (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ) :
    QuantumPowerSeries k v (pairForm B Λ) :=
  letI := Classical.decEq ι
  fun n => ∑ j : ex, if n = Finsupp.single j (n j) ∧ n j ≠ 0 then
    (-1) ^ (n j + 1) /
      (n j * ((v : k) ^ ((Λ * B) j j * n j) - (v : k) ^ (-((Λ * B) j j * n j)))) else 0

/-- The logarithm `∑ j ≥ 1, (-1) ^ (j + 1) / j * (g - 1) ^ j` of a series `g` with constant
coefficient `1`; in degree `n` the terms with `j` greater than the sum of the coordinates of `n`
vanish. -/
noncomputable def seriesLog {σ : Type*} {ω : (σ →₀ ℕ) →+ (σ →₀ ℕ) →+ ℤ}
    (g : QuantumPowerSeries k v ω) : QuantumPowerSeries k v ω :=
  fun n => ∑ j ∈ Finset.Icc 1 n.degree, (-1) ^ (j + 1) / (j : k) * ((g - 1) ^ j).coeff n

/-- The series `E` is the **scattering series** of the compatible pair `(B, Λ)`: the path-ordered
product, along the paths from the negative to the positive chamber, of the consistent quantum
scattering diagram whose incoming walls are the hyperplanes `e j ^⊥` with the quantum dilogarithms
`Ψ_q(X j)`, `q = v ^ d j`.  By the correspondence of Kontsevich and Soibelman between consistent
diagrams and elements of a pronilpotent group this means that `E` has the constant coefficient `1`
and, for every vector `n ≠ 0`, the following holds for the ordered factorisation of `E` at the point
`p*(n)`, whose value on `m` is `Λ(B n, B m)`: on the multiples of `n` the logarithm of the middle
factor has the coefficients of `incomingLog`.  These vanish unless `n` is a multiple of some `e j`,
where they are those of `log Ψ_q(X j)`.  The group acts on the quantum torus by `x ↦ E * x * E⁻¹`.

See more: Davison, Mandel, Strong positivity for quantum theta bases of quantum cluster algebras (2021), Section 2
See more: ghkk-canonical-bases-cluster p.28
See more: ghkk-canonical-bases-cluster p.27
Convention: the second source has the Poisson torus, with wall functions `1 + z ^ (v j)`; here it is carried over to the quantum torus, with quantum dilogarithms, as in the first.  `E` belongs to the paths from the negative to the positive chamber, the element of the second source to the opposite ones. -/
def IsScatteringSeries (E : QuantumPowerSeries k v (pairForm B Λ)) : Prop :=
  E.coeff 0 = 1 ∧ ∀ n ≠ 0, ∃ a b c,
    IsFactorizationAt ((Int.castAddHom ℝ).comp (pairForm B Λ n)) E a b c ∧
      ∀ m : ℕ, (seriesLog b).coeff (m • n) = (incomingLog v B Λ).coeff (m • n)

end Published3.QuantumCluster
