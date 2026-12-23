/-
Lusztig's bilinear form on the free algebra `'f` of a Cartan datum.
-/
import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Canon.QuantumGroup.CartanDatum
import Canon.QuantumGroup.BarField

/-!
# The free algebra `'f`, its skew derivations and Lusztig's form

For a Cartan datum `C` on `I`, Lusztig's algebra `'f` is the free associative algebra over
`ℚ(q) = RatFunc ℚ` on generators `θ_i`, `i : I`; here it is `FreeAlgebra (RatFunc ℚ) I`, with
`θ_i = FreeAlgebra.ι (RatFunc ℚ) i` and `q = RatFunc.X`.  The parameter `q` is Lusztig's `v⁻¹`.

## Main definitions

* `QuantumGroup.LusztigFree.twist C i`: the algebra endomorphism `θ_j ↦ q^(-i·j) θ_j`.
* `QuantumGroup.LusztigFree.der C i`: Lusztig's skew derivation `_i r` (Kashiwara's `e_i'`).
* `QuantumGroup.LusztigFree.derRight C i`: Lusztig's skew derivation `r_i`.
* `QuantumGroup.LusztigFree.form C`: Lusztig's bilinear form on `'f`.
* `QuantumGroup.LusztigFree.bar`: the bar involution of `'f`.
* `QuantumGroup.LusztigFree.weight w`: the weight in `ℕ[I]` of a word.
-/

namespace QuantumGroup

namespace LusztigFree

variable {I : Type*} (C : CartanDatum I)

/-- The monomial `θ_{i₁} θ_{i₂} ⋯ θ_{iₙ}` of the free algebra attached to a word
`[i₁, i₂, …, iₙ]`. -/
noncomputable def word (w : List I) : FreeAlgebra (RatFunc ℚ) I :=
  (w.map (FreeAlgebra.ι (RatFunc ℚ))).prod

/-- The weight `|w| = i₁ + i₂ + ⋯ + iₙ ∈ ℕ[I]` of a word `[i₁, i₂, …, iₙ]`, where `ℕ[I]` is the
type `I →₀ ℕ` of finitely supported functions. -/
noncomputable def weight (w : List I) : I →₀ ℕ :=
  (w.map fun i => Finsupp.single i 1).sum

/-- The algebra endomorphism `τ_i` of the free algebra with `τ_i θ_j = q^(-i·j) θ_j`; it
multiplies a monomial of weight `ν` by `q^(-i·ν)`. -/
noncomputable def twist (i : I) :
    FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I :=
  FreeAlgebra.lift (RatFunc ℚ) fun j =>
    ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • FreeAlgebra.ι (RatFunc ℚ) j

open Classical in
/-- The values of the skew derivation `_i r` on monomials: `_i r (1) = 0` and
`_i r (θ_j x) = δ_ij x + q^(-i·j) θ_j _i r (x)`. -/
noncomputable def derWord (i : I) : List I → FreeAlgebra (RatFunc ℚ) I
  | [] => 0
  | j :: w => (if j = i then word w else 0) +
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (FreeAlgebra.ι (RatFunc ℚ) j * derWord i w)

/-- Lusztig's linear map `_i r` on the free algebra `'f`: the `ℚ(q)`-linear map with
`_i r (1) = 0`, `_i r (θ_j) = δ_ij` and `_i r (x y) = _i r (x) y + q^(-i·|x|) x _i r (y)` for `x`
homogeneous of weight `|x|`.  It is given on monomials by
`_i r (θ_j x) = δ_ij x + q^(-i·j) θ_j _i r (x)`, which is Kashiwara's rule for `e_i'`.

See more: standard textbooks
Convention: `q` is Lusztig's `v⁻¹`, so Lusztig's twist `v^(i·|x|)` reads `q^(-i·|x|)`. -/
noncomputable def der (i : I) :
    FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I :=
  (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr (RatFunc ℚ)
    fun w => derWord C i (FreeMonoid.toList w)

open Classical in
/-- The values of the skew derivation `r_i` on monomials: `r_i (1) = 0` and
`r_i (θ_j x) = δ_ij τ_i (x) + θ_j r_i (x)`. -/
noncomputable def derRightWord (i : I) : List I → FreeAlgebra (RatFunc ℚ) I
  | [] => 0
  | j :: w => (if j = i then twist C i (word w) else 0) +
      FreeAlgebra.ι (RatFunc ℚ) j * derRightWord i w

/-- Lusztig's linear map `r_i` on the free algebra `'f`: the `ℚ(q)`-linear map with
`r_i (1) = 0`, `r_i (θ_j) = δ_ij` and `r_i (x y) = q^(-i·|y|) r_i (x) y + x r_i (y)` for `y`
homogeneous of weight `|y|`.

See more: standard textbooks
Convention: `q` is Lusztig's `v⁻¹`, so Lusztig's twist `v^(i·|y|)` reads `q^(-i·|y|)`. -/
noncomputable def derRight (i : I) :
    FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I :=
  (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr (RatFunc ℚ)
    fun w => derRightWord C i (FreeMonoid.toList w)

/-- The functional `y ↦ (θ_{i₁} ⋯ θ_{iₙ}, y)` attached to a word: the constant term of `y` for
the empty word, and `(θ_i x, y) = (1 - q_i²)⁻¹ (x, _i r (y))` with `q_i = q^(d i)`. -/
noncomputable def formWord : List I → (FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ)
  | [] => (FreeAlgebra.algebraMapInv : FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap
  | i :: w => (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ • (formWord w).comp (der C i)

/-- Lusztig's bilinear form on the free algebra `'f`, with values in `ℚ(q)`: the bilinear form
with `(1, 1) = 1`, `(θ_i, θ_j) = δ_ij (1 - q_i²)⁻¹` where `q_i = q^(d i) = q^(i·i/2)`,
`(x, y y') = (r x, y ⊗ y')` and `(x x', y) = (x ⊗ x', r y)`.  It is given on monomials by
`(1, y) = ` the constant term of `y` and `(θ_i x, y) = (1 - q_i²)⁻¹ (x, _i r (y))`.

See more: khovanov-lauda-i p.37
Convention: `q` is Lusztig's `v⁻¹`, so `(θ_i, θ_i) = (1 - q_i²)⁻¹` is Lusztig's `(1 - v_i⁻²)⁻¹`; the form is defined by its recursion on monomials, `(1, y) = ` the constant term of `y` and `(θ_i x, y) = (θ_i, θ_i) (x, _i r (y))` (Lusztig 1.2.13), an equivalent form of the four laws. -/
noncomputable def form :
    FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ :=
  (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr (RatFunc ℚ)
    fun w => formWord C (FreeMonoid.toList w)

/-- The bar involution of the free algebra `'f`: the ring endomorphism that fixes every
generator `θ_i` and acts on the scalars `ℚ(q)` by `q ↦ q⁻¹`.  It applies the bar involution of
`ℚ(q)` to the coefficients of an element in the basis of monomials.

See more: khovanov-lauda-i p.37 -/
noncomputable def bar : FreeAlgebra (RatFunc ℚ) I →+* FreeAlgebra (RatFunc ℚ) I :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm.toRingEquiv.toRingHom).comp
    ((MonoidAlgebra.mapRingHom (FreeMonoid I) ratFuncBar).comp
      FreeAlgebra.equivMonoidAlgebraFreeMonoid.toRingEquiv.toRingHom)

end LusztigFree

end QuantumGroup
