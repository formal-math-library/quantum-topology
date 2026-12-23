import Canon.RingTheory.WittVector.Big.StructurePolynomial
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.Valuation.Integers

noncomputable section
universe v
open CategoryTheory MvPolynomial
variable {σ : Type*}

open scoped Classical in
/-- The polynomial over `A` whose coefficients are preimages under `A → K` of those of `P` (`0`
for `0`); when `A → K` is injective and `P` has coefficients in `A`, its image in `K` is `P`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, formula (17.1.12).
Catalogue: ht-con-addition-and-multiplication-polynomials-for-witt-vectors. -/
def MvPolynomial.preimageCoeffs (A : Type*) {K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    (P : MvPolynomial σ K) : MvPolynomial σ A :=
  .ofCoeff <| .mapRange (fun c ↦ if c = 0 then 0 else Function.invFun (algebraMap A K) c)
    (if_pos rfl) <| AddMonoidAlgebra.coeff P

/-- The Witt addition polynomials `L_n(X; Y)` over `ℤ`, `w_n(L) = w_n(X) + w_n(Y)`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, formula (17.1.12).
Catalogue: ht-con-addition-and-multiplication-polynomials-for-witt-vectors. -/
def BigWittVector.wittAdd (n : ℕ+) : MvPolynomial (Fin 2 × ℕ+) ℤ :=
  (bigWittStructureRat (X 0 + X 1) n).preimageCoeffs ℤ

/-- The Witt multiplication polynomials `Π_n(X; Y)` over `ℤ`: `w_n(Π) = w_n(X) w_n(Y)`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, formula (17.1.12).
Catalogue: ht-con-addition-and-multiplication-polynomials-for-witt-vectors. -/
def BigWittVector.wittMul (n : ℕ+) : MvPolynomial (Fin 2 × ℕ+) ℤ :=
  (bigWittStructureRat (X 0 * X 1) n).preimageCoeffs ℤ

/-- The Witt negation polynomials `ι_n(X)` over `ℤ`: `w_n(ι) = −w_n(X)`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, formula (17.1.12).
Catalogue: ht-con-addition-and-multiplication-polynomials-for-witt-vectors. -/
def BigWittVector.wittNeg (n : ℕ+) : MvPolynomial (Fin 1 × ℕ+) ℤ :=
  (bigWittStructureRat (-X 0) n).preimageCoeffs ℤ

/-- The big Witt vectors `W(A)`: sequences `(a_1, a_2, …)` in a commutative ring `A`, with sum
and product given by `L_n` and `Π_n`, zero `(0, 0, …)` and unit `(1, 0, 0, …)`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, Construction (17.1.13).
Catalogue: ht-con-ring-of-big-witt-vectors. -/
structure BigWittVector (A : Type*) where
  /-- The `n`-th coordinate `a_n`. -/
  coeff : ℕ+ → A

namespace BigWittVector
variable {A : Type*} [CommRing A]

/-- `0 = (0, 0, …)`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, Construction (17.1.13).
Catalogue: ht-con-ring-of-big-witt-vectors. -/
instance : Zero (BigWittVector A) := ⟨⟨0⟩⟩

/-- `1 = (1, 0, 0, …)`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, Construction (17.1.13).
Catalogue: ht-con-ring-of-big-witt-vectors. -/
instance : One (BigWittVector A) := ⟨⟨fun n ↦ if n = 1 then 1 else 0⟩⟩

/-- `a + b = (L_1(a; b), L_2(a; b), …)`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, Construction (17.1.13).
Catalogue: ht-con-ring-of-big-witt-vectors. -/
instance : Add (BigWittVector A) :=
  ⟨fun x y ↦ ⟨fun n ↦ aeval (Function.uncurry ![x.coeff, y.coeff]) (wittAdd n)⟩⟩

/-- `a · b = (Π_1(a; b), Π_2(a; b), …)`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, Construction (17.1.13).
Catalogue: ht-con-ring-of-big-witt-vectors. -/
instance : Mul (BigWittVector A) :=
  ⟨fun x y ↦ ⟨fun n ↦ aeval (Function.uncurry ![x.coeff, y.coeff]) (wittMul n)⟩⟩

/-- `−a = (ι_1(a), ι_2(a), …)`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, Construction (17.1.13).
Catalogue: ht-con-ring-of-big-witt-vectors. -/
instance : Neg (BigWittVector A) := ⟨fun x ↦ ⟨fun n ↦ aeval (fun i ↦ x.coeff i.2) (wittNeg n)⟩⟩

/-- The quotient homomorphism `ι(X) : W(X; Y) → W_{p∞}(X, Y)` over `ℤ`: component `i` (Mathlib's
index for `p^i` on `W_{p∞} = WittVector.wittAdd p`) is `ι_{p^i}(X) = X_{p^i}`.
See more: Hazewinkel, Formal Groups and Applications, (27.7.4).
Catalogue: ht-con-the-formal-group-law-w-p-x-y-and-the-maps-x-e-p-x. -/
def pTypicalQuotient (p i : ℕ) : MvPolynomial ℕ+ ℤ := X (p ^ i).toPNat'

end BigWittVector

/-- The inverse of the ghost map over `ℚ`: the vector `φ` of polynomials with `w_n(φ) = g_n` for
all `n`, by `φ_n = n⁻¹ (g_n − ∑_{d ∣ n, d < n} d φ_d^{n/d})`.
See more: Hazewinkel, Formal Groups and Applications, (27.7.4).
Catalogue: ht-con-the-formal-group-law-w-p-x-y-and-the-maps-x-e-p-x. -/
def bigWittGhostInv (g : ℕ+ → MvPolynomial σ ℚ) (n : ℕ+) : MvPolynomial σ ℚ :=
  C (((n : ℕ) : ℚ)⁻¹) * (g n - ∑ d ∈ (n : ℕ).properDivisors.attach,
      have : (((d : ℕ).toPNat' : ℕ+) : ℕ) < n := by
        rw [PNat.toPNat'_coe (Nat.pos_of_mem_properDivisors d.2)]
        exact (Nat.mem_properDivisors.1 d.2).2
      C ((d : ℕ) : ℚ) * bigWittGhostInv g (d : ℕ).toPNat' ^ ((n : ℕ) / d))
termination_by (n : ℕ)
decreasing_by all_goals exact this

/-- The homomorphism `e_p(X) : W_{p∞} → W` (`p` prime; variable `X_i` for `X_{p^i}`) over
`ℤ_(p) = (Rat.padicValuation p).integer ⊆ ℚ`: the preimages of the rational polynomials with ghost
components `w_{p^i}(X)` at `n = p^i` and `0` at other `n` (`p`-typification); right exactly when
these are `p`-integral.
See more: Hazewinkel, Formal Groups and Applications, (27.7.4).
Catalogue: ht-con-the-formal-group-law-w-p-x-y-and-the-maps-x-e-p-x. -/
def BigWittVector.pTypicalSection (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    MvPolynomial ℕ (Rat.padicValuation p).integer :=
  (bigWittGhostInv (fun n ↦
    if (n : ℕ) = p ^ Nat.log p n then wittPolynomial p ℚ (Nat.log p n) else 0) n).preimageCoeffs _

/-- Vectors `(b_1, b_2, …)` in an `R`-algebra `B` with the addition
`x + y = (S_1(x; y), S_2(x; y), …)` given by polynomials `S_n` over `R`, and zero `(0, 0, …)`.
See more: Hazewinkel, Formal Groups and Applications, (25.1.10).
Catalogue: ht-def-witt-vector-functor-attached-to-a-formal-group-law. -/
structure GenWittVector {R : Type*} [CommRing R] (S : ℕ+ → MvPolynomial (Fin 2 × ℕ+) R)
    (B : Type*) where
  /-- The `n`-th coordinate `b_n`. -/
  coeff : ℕ+ → B

namespace GenWittVector
variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
  {S : ℕ+ → MvPolynomial (Fin 2 × ℕ+) R}

/-- `0 = (0, 0, …)`.
See more: Hazewinkel, Formal Groups and Applications, (25.1.10).
Catalogue: ht-def-witt-vector-functor-attached-to-a-formal-group-law. -/
instance : Zero (GenWittVector S B) := ⟨⟨0⟩⟩

/-- `x + y = (S_1(x; y), S_2(x; y), …)`.
See more: Hazewinkel, Formal Groups and Applications, (25.1.10).
Catalogue: ht-def-witt-vector-functor-attached-to-a-formal-group-law. -/
instance : Add (GenWittVector S B) :=
  ⟨fun x y ↦ ⟨fun n ↦ aeval (Function.uncurry ![x.coeff, y.coeff]) (S n)⟩⟩

/-- The functor `B ↦ B^{ℕ+}` on commutative `R`-algebras, an `R`-algebra map `φ` acting
coordinatewise, `(b_n) ↦ (φ(b_n))`; reducible, so that its values carry the `S` addition and zero.
See more: Hazewinkel, Formal Groups and Applications, (25.1.10).
Catalogue: ht-def-witt-vector-functor-attached-to-a-formal-group-law. -/
@[reducible] def functor (S : ℕ+ → MvPolynomial (Fin 2 × ℕ+) R) : CommAlgCat.{v} R ⥤ Type v where
  obj B := GenWittVector S B
  map φ := TypeCat.ofHom fun x ↦ ⟨fun n ↦ φ.hom (x.coeff n)⟩

end GenWittVector

namespace PowerSeries
variable {K : Type*} [CommRing K]

/-- The group `W_F(A)`, for a commutative ring `A` with an algebra map to `K`, of a
one-dimensional formal group law `F` with logarithm `f`: `A^{ℕ+}` with the addition `L^F_n`
(`f.unscaledWittAdd`).
See more: Hazewinkel, Formal Groups and Applications, §15.3, unnumbered (after (15.3.5)).
Catalogue: ht-con-generalized-witt-vectors-associated-to-a-formal-group-law. -/
abbrev GeneralizedWittVector (A : Type*) [CommRing A] [Algebra A K] (f : PowerSeries K) :=
  GenWittVector (fun n ↦ (f.unscaledWittAdd n).preimageCoeffs A) A

variable [Algebra ℚ K] {A₀ A : Type*} [CommRing A₀] [CommRing A] [Algebra A₀ K]

/-- The infinite-dimensional formal group law `𝒲_F` of `F` over `A`: the polynomials `Σ_F^n`
over `A`, pushed forward along `φ : A₀ → A` from a lift of `F` over `A₀ ⊆ K` with logarithm `f`.
See more: Hazewinkel, Formal Groups and Applications, Addendum (25.1.13).
Catalogue: ht-def-infinite-dimensional-formal-group-law-attached-to-a-formal-g. -/
def wittFormalGroup (φ : A₀ →+* A) (f : PowerSeries K) (n : ℕ+) : MvPolynomial (Fin 2 × ℕ+) A :=
  MvPolynomial.map φ ((f.wittAdd n).preimageCoeffs A₀)

/-- The Witt vector functor `W_F : Alg_A → Ab`, `B ↦ B^{ℕ+}` with addition `Σ_F` (reducible: the
values carry the `Σ_F` addition and zero).
See more: Hazewinkel, Formal Groups and Applications, (25.1.10).
Catalogue: ht-def-witt-vector-functor-attached-to-a-formal-group-law. -/
abbrev wittVectorFunctor (φ : A₀ →+* A) (f : PowerSeries K) : CommAlgCat.{v} A ⥤ Type v :=
  GenWittVector.functor (f.wittFormalGroup φ)

/-- The Artin–Hasse exponential `E_F(x, t) = f⁻¹(∑_{i ≥ 1} (1/i) w_i^F(x) t^i)` of `F` with
logarithm `f` over `K[x_1, x_2, …]`, `f⁻¹` being Mathlib's compositional inverse
`substInvOfIsUnit` (`coeff 1 f` a unit); `w_i^F` is the §25.1 polynomial, `(1/i) w_i^F` is
`f.unscaledWittPolynomial i`.
See more: Hazewinkel, Formal Groups and Applications, §15.3, (15.3.6).
Catalogue: ht-def-artin-hasse-exponential-2. -/
def artinHasseExp (f : PowerSeries K) (hf : IsUnit (coeff 1 f)) :
    PowerSeries (MvPolynomial ℕ+ K) :=
  subst (mk fun n ↦ if h : 0 < n then f.unscaledWittPolynomial ⟨n, h⟩ else 0)
    ((f.map MvPolynomial.C).substInvOfIsUnit
      (by rw [coeff_map]; exact hf.map (MvPolynomial.C (σ := ℕ+))))

end PowerSeries
