/-
The completed quantum torus of two punctured discs, its quantum dilogarithms and the conjugation by
the Cartan factor of the R-matrix.
-/
import Canon.QuantumGroup.BorelDouble
import Canon.QuantumGroup.ClusterRealisation.HalfTwist
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.HahnSeries.Multiplication

/-!
# Quantum dilogarithms and the R-matrix in the completion of `D_n ⊗ D_n`

The source places the R-matrix in a certain extension of the tensor square `D_n ⊗ D_n`, which it
leaves unspecified.  Here that is the ring of Laurent series in the total degree of exponents with
coefficients in `D_n ⊗ D_n`.  The quantum dilogarithm of an element of positive degree is an
element of it, and conjugation by the Cartan factor of the R-matrix is a monomial change of
variables of `D_n ⊗ D_n`.

## Main definitions

* `QuantumGroup.ClusterRealisation.toCompletion`: `D_n ⊗ D_n` in this extension.
* `QuantumGroup.ClusterRealisation.dilogSeries`: the quantum dilogarithm `Ψ^q`.
* `QuantumGroup.ClusterRealisation.adCartan`: conjugation by the Cartan factor.
* `QuantumGroup.ClusterRealisation.flip`, `flipCompletion`: the flip `P` of the tensor factors.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster Skein HahnSeries

variable {n : ℕ}

/-- The form of a disjoint union at exponents given factor by factor. -/
theorem form_doubleMatrix (a b c d : DiscVertex n → ℤ) :
    quiverForm (doubleMatrix n) (Sum.elim a b) (Sum.elim c d) =
      quiverForm (discMatrix n) a c + quiverForm (discMatrix n) b d := by
  simp [quiverForm_apply, doubleMatrix]

/-- Exponents of the first tensor factor as exponents of the two. -/
def firstExponent (n : ℕ) : (DiscVertex n → ℤ) →+ (DiscVertex n ⊕ DiscVertex n → ℤ) where
  toFun a := Sum.elim a 0
  map_zero' := by ext (i | i) <;> rfl
  map_add' a b := by ext (i | i) <;> simp

/-- Exponents of the second tensor factor as exponents of the two. -/
def secondExponent (n : ℕ) : (DiscVertex n → ℤ) →+ (DiscVertex n ⊕ DiscVertex n → ℤ) where
  toFun a := Sum.elim 0 a
  map_zero' := by ext (i | i) <;> rfl
  map_add' a b := by ext (i | i) <;> simp

/-- The exchange of the two tensor factors on exponents. -/
def swapExponent (n : ℕ) :
    (DiscVertex n ⊕ DiscVertex n → ℤ) →+ (DiscVertex n ⊕ DiscVertex n → ℤ) where
  toFun a := a ∘ Sum.swap
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The total degree of an exponent. -/
def totalDegree (n : ℕ) : (DiscVertex n ⊕ DiscVertex n → ℤ) →+ ℤ where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

variable {k : Type*} [Field k] (v : kˣ)

/-- The algebra map `x ↦ x ⊗ 1` into `D_n ⊗ D_n`. -/
noncomputable def firstFactor : DiscTorus k v n →ₐ[k] DoubleTorus k v n :=
  QuantumTorus.map (firstExponent n) fun a b => by
    show quiverForm (doubleMatrix n) (Sum.elim a 0) (Sum.elim b 0) = _
    rw [form_doubleMatrix]
    simp

/-- The algebra map `x ↦ 1 ⊗ x` into `D_n ⊗ D_n`. -/
noncomputable def secondFactor : DiscTorus k v n →ₐ[k] DoubleTorus k v n :=
  QuantumTorus.map (secondExponent n) fun a b => by
    show quiverForm (doubleMatrix n) (Sum.elim 0 a) (Sum.elim 0 b) = _
    rw [form_doubleMatrix]
    simp

/-- The flip `P (x ⊗ y) = y ⊗ x` of the tensor factors of `D_n ⊗ D_n`.

See more: schrader-shapiro-cluster-realization-u p.21 -/
noncomputable def flip : DoubleTorus k v n →ₐ[k] DoubleTorus k v n :=
  QuantumTorus.map (swapExponent n) fun a b => by
    have e : ∀ c : DiscVertex n ⊕ DiscVertex n → ℤ,
        c = Sum.elim (c ∘ Sum.inl) (c ∘ Sum.inr) := fun c => (Sum.elim_comp_inl_inr c).symm
    show quiverForm (doubleMatrix n) (a ∘ Sum.swap) (b ∘ Sum.swap) = _
    rw [e (a ∘ Sum.swap), e (b ∘ Sum.swap), form_doubleMatrix]
    conv_rhs => rw [e a, e b, form_doubleMatrix]
    rw [add_comm]
    rfl

/-- An extension of the tensor square `D_n ⊗ D_n` for the quasi R-matrix, the Cartan factor of the
R-matrix being used only through its conjugation `adCartan`: the ring of all
Laurent series in the total degree with coefficients in `D_n ⊗ D_n`, that is, families of
coefficients indexed by the integers that vanish below some bound.

See more: schrader-shapiro-cluster-realization-u p.21
Convention: the source leaves this extension open ("a certain extension" of the tensor square); chosen: all Laurent series in one degree variable with coefficients in `D_n ⊗ D_n`, not only those with homogeneous coefficients, so larger than a graded completion, which it contains. -/
abbrev Completion (k : Type*) [Field k] (v : kˣ) (n : ℕ) : Type _ :=
  HahnSeries ℤ (DoubleTorus k v n)

/-- The map from `D_n ⊗ D_n` to its extension by series in the total degree: the monomial of exponent
`a` is the series whose only coefficient is this monomial, in the degree `∑ i, a i`.

See more: schrader-shapiro-cluster-realization-u p.21
Convention: the extension of the tensor square that the source leaves unspecified is that by series in the total degree of exponents, in which all arguments of its dilogarithms have positive degree. -/
noncomputable def toCompletion : DoubleTorus k v n →ₐ[k] Completion k v n :=
  QuantumTorus.lift (fun a => single (totalDegree n a) (QuantumTorus.e v _ a))
    (fun a b => by
      rw [single_mul_single, QuantumTorus.e_mul_e, map_add]
      ext d
      by_cases h : d = totalDegree n a + totalDegree n b <;> simp [h])
    (by rw [map_zero, QuantumTorus.e_zero]; rfl)

/-- The flip `P` on the completion of `D_n ⊗ D_n`, coefficient by coefficient; it keeps degrees.

See more: schrader-shapiro-cluster-realization-u p.21
Convention: the source's P, chosen to act on the extension by series in total degree coefficient by coefficient, since exchanging the factors keeps the degree; it agrees with P on D_n ⊗ D_n and is a ring automorphism. -/
noncomputable def flipCompletion (x : Completion k v n) : Completion k v n :=
  x.map (flip v)

/-- The coefficient `c_j` of `x ^ j` in `Ψ^q(x) = 1 / ((1 + q x) (1 + q³ x) ⋯)`:
`(-q) ^ j / ((1 - q²) (1 - q⁴) ⋯ (1 - q^(2 j)))`. -/
def dilogCoeff {k : Type*} [Field k] (q : k) (j : ℕ) : k :=
  (-q) ^ j / ∏ l ∈ Finset.range j, (1 - q ^ (2 * (l + 1)))

/-- The quantum dilogarithm `Ψ^q(u) = 1 / ((1 + q u) (1 + q³ u) ⋯)` of an element `u` of positive
degree of the completion, as the series `∑_j c_j u ^ j` with
`c_j = (-q) ^ j / ((1 - q²) ⋯ (1 - q^(2 j)))`: in degree `d` the finitely many terms with `j ≤ d`.

See more: schrader-shapiro-cluster-realization-u p.5
Convention: the infinite product is read as Euler's power series; its domain is `q` not a root of unity and `u` with coefficients in degrees `≥ 1` only, where terms with `j > d` vanish in degree `d`; outside it the same finite sums are taken by default, with `x / 0 = 0`, and nothing is asserted of them. -/
noncomputable def dilogSeries (q : kˣ) (u : Completion k v n) : Completion k v n :=
  HahnSeries.ofSuppBddBelow
    (fun d : ℤ => if 0 ≤ d then
        ∑ j ∈ Finset.range (d.toNat + 1), dilogCoeff (q : k) j • (u ^ j).coeff d
      else 0)
    ⟨0, fun _ hd => le_of_not_gt fun hlt => hd (if_neg (not_le.2 hlt))⟩

/-- The positive roots `α_i + ⋯ + α_j`, `i ≤ j`, of `A_n`, in the normal ordering
`(1,1), (1,2), …, (1,n), (2,2), …, (n,n)`. -/
def normalOrdering (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).filter (i ≤ ·)).map (Prod.mk i)

/-- The inverse of the Cartan matrix of type `A_n`, over the rational numbers. -/
noncomputable def inverseCartan (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  ((CartanMatrix.A n).map (Int.cast : ℤ → ℚ))⁻¹

/-- The exponent of `Ad_𝒦` of the monomial of exponent `(a, b)`: if
`K i X^a = q^(h i) X^a K i` and `K' j X^b = q^(h' j) X^b K' j`, it is
`(a + ∑_{i j} c i j h' j κ i, b + ∑_{i j} c i j h i κ' j)` for the exponents `κ`, `κ'` of the
images of `K`, `K'`.  The inner sums are integers. -/
noncomputable def cartanShift (x : DiscVertex n ⊕ DiscVertex n → ℤ) :
    DiscVertex n ⊕ DiscVertex n → ℤ :=
  Sum.elim
    (x ∘ Sum.inl + ∑ i, ⌊∑ j, inverseCartan n i j *
      (quiverForm (discMatrix n) (exponentK' j) (x ∘ Sum.inr) : ℚ)⌋ • exponentK i)
    (x ∘ Sum.inr + ∑ j, ⌊∑ i, inverseCartan n i j *
      (quiverForm (discMatrix n) (exponentK i) (x ∘ Sum.inl) : ℚ)⌋ • exponentK' j)

/-- Conjugation by the Cartan factor `𝒦 = q ^ (∑ c i j H i ⊗ H' j)` of the R-matrix on
`D_n ⊗ D_n`, where `(c i j)` is the inverse Cartan matrix and the images of `K i`, `K' i` are
`q ^ H i`, `q ^ H' i`: Weyl ordered monomials go to Weyl ordered monomials, `X^a ⊗ 1` to
`X^a ⊗ ∏ K' j ^ (∑_i c i j h i)` for `K i X^a = q^(h i) X^a K i`, and in the same way on the right.

See more: schrader-shapiro-cluster-realization-u p.21
See more: schrader-shapiro-cluster-realization-u p.23
Convention: the exponent is `∑ c i j H i ⊗ H' j`; p.21 introduces `H'` for it; a reading with `H j` would not match: only `H'` gives p.23's formulas for this automorphism and agrees with the coproduct of p.9; the sums `∑ c i j h' j`, `∑ c i j h i` are integers at every exponent, so nothing is rounded. -/
noncomputable def adCartan : DoubleTorus k v n →ₗ[k] DoubleTorus k v n :=
  (QuantumTorus.basis v (quiverForm (doubleMatrix n))).constr k fun x =>
    QuantumTorus.e v _ (cartanShift x)

end QuantumGroup.ClusterRealisation
