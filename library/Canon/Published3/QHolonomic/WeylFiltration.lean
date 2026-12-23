import Canon.QHolonomic.Holonomic
import Canon.Lemmas.QHolonomic.Relations
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The filtration of the `q`-Weyl algebra by total degree

In the `q`-Weyl algebra `A_r` the generators `Q i` commute with each other, and so do the `E i`.
Every element is a combination of monomials, in which the powers of the `Q i` stand to the left
of the powers of the `E i`. The elements of total degree at most `m` form a submodule `F_m`, and
the dimensions of the images of the `F_m` in the quotient `A_r / I_f` by the recursion ideal of a
discrete function `f` measure how far `f` is determined by its recursion relations.

## Main definitions

* `Published3.QWeyl.monomial q a b`: the monomial `Q ^ a * E ^ b` with exponent vectors `a`, `b`.
* `Published3.QWeyl.term q p b`: the operator `p(Q) * E ^ b` with a polynomial coefficient `p`.
* `Published3.QWeyl.mulOperator q M`: the action of the polynomials in the `Q i` on the discrete
  functions with values in `M`.
* `Published3.QWeyl.filtration q ι`: the sequence of the submodules `F_m`.
* `Published3.QWeyl.hilbertFunction q f`: the dimensions of the images of the `F_m` in `A_r / I_f`.
-/

noncomputable section

namespace Published3.QWeyl

open QHolonomic QHolonomic.QWeylAlgebra
open scoped Function

section Monomial

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- Powers of commuting elements commute. -/
theorem pairwise_commute_pow {A : Type*} [Monoid A] {x : ι → A} (hx : ∀ i j, Commute (x i) (x j))
    (a : ι → ℕ) : ((Finset.univ : Finset ι) : Set ι).Pairwise (Commute on fun i => x i ^ a i) :=
  fun i _ j _ _ => (hx i j).pow_pow (a i) (a j)

/-- The product `Q ^ a = ∏ i, Q i ^ a i` in the `q`-Weyl algebra; its factors commute. -/
def powQ (q : R) (a : ι → ℕ) : QHolonomic.QWeylAlgebra R q ι :=
  Finset.univ.noncommProd (fun i => Q q i ^ a i) (pairwise_commute_pow Q_mul_Q a)

/-- The product `E ^ b = ∏ i, E i ^ b i` in the `q`-Weyl algebra; its factors commute. -/
def powE (q : R) (b : ι → ℕ) : QHolonomic.QWeylAlgebra R q ι :=
  Finset.univ.noncommProd (fun i => E q i ^ b i) (pairwise_commute_pow E_mul_E b)

/-- The monomial `Q ^ a * E ^ b` of the `q`-Weyl algebra with exponent vectors `a` and `b`: the
product of the powers `Q i ^ a i`, followed by the product of the powers `E i ^ b i`.

See more: gll-colored-homflypt-function p.26 -/
def monomial (q : R) (a b : ι → ℕ) : QHolonomic.QWeylAlgebra R q ι :=
  powQ q a * powE q b

/-- The element `p(Q) * E ^ b` of the `q`-Weyl algebra, for a polynomial `p` in the variables
`Q i` and an exponent vector `b`: the sum of the `c • (Q ^ a * E ^ b)` over the terms `c Q ^ a`
of `p`.

See more: garoufalidis-le-q-holonomic p.17 -/
def term (q : R) (p : MvPolynomial ι R) (b : ι → ℕ) : QHolonomic.QWeylAlgebra R q ι :=
  ∑ a ∈ p.support, p.coeff a • monomial q a b

end Monomial

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The action of the polynomials in the `Q i` on the discrete functions `f : (ι → ℕ) → M` with
values in an `R`-module `M`, as an algebra map into the `R`-linear endomorphisms. Since `Q i`
multiplies `f n` by `q ^ n i`, the polynomial `p` multiplies `f n` by the value of `p` at the
point with the coordinates `q ^ n i`.

See more: garoufalidis-le-q-holonomic p.17
See more: garoufalidis-le-q-holonomic p.6 -/
def mulOperator (q : R) (M : Type*) [AddCommMonoid M] [Module R M] :
    MvPolynomial ι R →ₐ[R] Module.End R ((ι → ℕ) → M) where
  toFun p :=
    { toFun := fun f n => MvPolynomial.eval (fun i => q ^ n i) p • f n
      map_add' := fun f g => funext fun n => smul_add _ _ _
      map_smul' := fun c f => funext fun n => smul_comm _ _ _ }
  map_one' := by ext; simp
  map_mul' p p' := by ext; simp [mul_smul]
  map_zero' := by ext; simp
  map_add' p p' := by ext; simp [add_smul]
  commutes' c := by ext; simp

/-- The filtration of the `q`-Weyl algebra by total degree: the increasing sequence of the
`R`-submodules `F_m`, `m : ℕ`, where `F_m` is spanned by the products of at most `m` of the
generators `Q i`, `E i`. It is also spanned by the monomials `Q ^ a * E ^ b` with
`∑ i, a i + ∑ i, b i` at most `m`.

See more: garoufalidis-le-q-holonomic p.7
See more: gll-colored-homflypt-function p.26 -/
def filtration (q : R) (ι : Type*) : ℕ →o Submodule R (QHolonomic.QWeylAlgebra R q ι) where
  toFun := degreeLE q ι
  monotone' _ _ h := Submodule.span_mono fun _ ⟨l, hl, hx⟩ => ⟨l, hl.trans h, hx⟩

/-- The **Hilbert function** of the module `A_r / I_f` that a discrete function `f` of finitely many
variables over a domain `R` generates, with `I_f` its recursion ideal: the dimension of
`F_m / (F_m ∩ I_f)` as a function of `m`. It is the rank over `R`, which is the dimension over the
fraction field of `R`, of the image in `A_r / I_f` of the submodule `F_m` of the operators of total
degree at most `m`. Its degree of growth is the homological dimension of the module, and the
function `f` of `r` variables is `q`-holonomic when this is at most `r`.

See more: garoufalidis-le-q-holonomic p.7 -/
def hilbertFunction [IsDomain R] [Finite ι] [DecidableEq ι] {M : Type*} [AddCommMonoid M]
    [Module R M] (q : R) (f : (ι → ℕ) → M) (m : ℕ) : ℕ :=
  Module.finrank R ↥((filtration q ι m).map ((recursionIdeal q f).restrictScalars R).mkQ)

end Published3.QWeyl

end
