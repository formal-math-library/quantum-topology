/-
The monomials of the quantum group that are dual to the topological basis of the core subalgebra.
-/
import Canon.QuantumGroup.UhCore
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The two bases of the core subalgebra that present the clasp element

Let `C` be a Cartan datum of finite type, `U_h` the `h`-adic quantum group at `v = e^{h/2}` and
`U_√h` its extension to power series in `√h`.  The core subalgebra `X_h` of `U_√h` has the
topological basis `c'(n) = h^{‖n‖/2} e_h(n)` of scaled monomials along a longest reduced word.  It
has a second topological basis `c''(n)`, for which the clasp element is `∑ c'(n) ⊗ c''(n)`; the
clasp form, which is the quantum Killing form, makes the two bases dual to each other.  The members
of the second basis are multiples of the monomials `e''_h(n) = F^(n₃) K_(n₃) H̆^(n₂) E^(n₁)`, in
which the Cartan elements `H̆_i` of the fundamental weights stand in the place of those of the
simple roots.

## Main definitions

* `Published3.DrinfeldJimbo.fundamentalH k C t i`: the Cartan element `H̆_i` of the `i`-th
  fundamental weight.
* `Published3.DrinfeldJimbo.dualPBWElement k C t w n`: the monomial `e''_h(n)`.
* `Published3.DrinfeldJimbo.claspUnit k C w n`: the power series `u_h(n)`.
* `Published3.DrinfeldJimbo.claspDual k C w n`: the element `c''(n) = u_h(n) h^{‖n‖/2} e''_h(n)`.
-/

noncomputable section

namespace Published3.DrinfeldJimbo

open PowerSeries QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I)

section Cartan

variable (t : k⟦X⟧)

/-- The Cartan element `H̆_i` of the `i`-th fundamental weight `ϖ_i` in the quantized enveloping
algebra `U_h(𝔤)`: with `ϖ_i = ∑ j, (a⁻¹)_ji • α_j` for the Cartan matrix `a`, it is the combination
`∑ j, (a⁻¹)_ji • H_(α_j)` of the Cartan elements `H_(α_j) = d_j • H_j` of the simple roots.  It
satisfies `H̆_i E_j - E_j H̆_i = (ϖ_i, α_j) E_j`, which is `d_i E_i` for `j = i` and `0` for
`j ≠ i`.

See more: habiro-le-unified-simple-lie p.43
See more: habiro-le-unified-simple-lie p.37
Convention: `C` is meant to be of finite type, where the Cartan matrix is invertible; for a singular matrix `a⁻¹` is `0`, and so is the value; the algebra is taken at `q = e^{t h}`, with `t = 1/2` in the source. -/
def fundamentalH (i : I) : UhB k C t :=
  ∑ j, (PowerSeries.C (algebraMap ℚ k ((C.cartan.map (Int.cast : ℤ → ℚ))⁻¹ j i)) : k⟦X⟧) •
    UhB.simpleRootH k C t j

/-- The powers of the Cartan elements of the fundamental weights commute with each other. -/
theorem pairwise_commute_fundamentalH_pow (p : I → ℕ) :
    ((Finset.univ : Finset I) : Set I).Pairwise
      (Function.onFun Commute fun i => fundamentalH k C t i ^ p i) :=
  fun _ _ _ _ _ => Commute.pow_pow (Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _
    fun _ _ => ((UhB.simpleRootH_commute k C t _ _).smul_left _).smul_right _) _ _

/-- The monomial `e''_h(n) = F^(n₃) K_(n₃) H̆^(n₂) E^(n₁)` of the quantized enveloping algebra along
a word `w`, for `n = (n₁, n₂, n₃)` with `n₁`, `n₃` families of natural numbers indexed by the
positions of `w` and `n₂` a family of exponents indexed by the simple roots.  The factors are those
of the monomial `e_h(n) = F^(n₁) K_(n₁) H^(n₂) E^(n₃)`, with `n₁` and `n₃` exchanged and with the
Cartan elements `H̆_i` of the fundamental weights in the place of those of the simple roots:
`F^(n₃) K_(n₃)` is `e_h(n₃, 0, 0)`, the factor `H̆^(n₂)` is `∏ i, H̆_i ^ n₂ i`, and `E^(n₁)` is
`e_h(0, 0, n₁)`.

See more: habiro-le-unified-simple-lie p.47
Convention: the source has a longest reduced word and `t = 1/2`. -/
def dualPBWElement (w : List I) (n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ)) :
    UhB k C t :=
  UhB.pbwElement k C t w (n.2.2, 0, 0) *
    Finset.univ.noncommProd (fun i => fundamentalH k C t i ^ n.2.1 i)
      (pairwise_commute_fundamentalH_pow k C t n.2.1) *
    UhB.pbwElement k C t w (0, 0, n.1)

end Cartan

/-- The power series `u''_h(m) = ∏_r v_r ^ (-m_r²) (q_r; q_r)_(m_r) / h ^ m_r` in `√h = X`, for a
family `m` of natural numbers indexed by the positions of a word `w`.  Here `v_r = v ^ d_i` and
`q_r = v_r ^ 2` for the letter `i` of `w` at `r`, with `v = e^{h/2}`; each of the factors
`1 - q_r ^ (j + 1)` of `(q_r; q_r)_(m_r)` is divided by `h = X ^ 2`. -/
def claspUnit.root (w : List I) (m : Fin w.length → ℕ) : k⟦X⟧ :=
  ∏ r, (((UhB.q k (UhSqrt.parameter k) ^ C.d (w.get r)) ^ (-((m r : ℤ) ^ 2)) : k⟦X⟧ˣ) : k⟦X⟧) *
    ∏ j ∈ Finset.range (m r), PowerSeries.mk fun p => coeff (p + 2)
      (1 - (((UhB.q k (UhSqrt.parameter k) ^ C.d (w.get r)) ^ (2 * (j + 1)) : k⟦X⟧ˣ) : k⟦X⟧))

/-- The power series `u_h(n) = q ^ (-(ρ, γ)) u''_h(n₁) u'_h(n₂) u''_h(n₃)` in `√h = X`, for
`n = (n₁, n₂, n₃)` as for the monomials `e_h(n)` along a word `w`.  It is invertible, and
`u_h(n) h^{‖n‖}` is the coefficient of `e_h(n) ⊗ e''_h(n)` in the clasp element.  Here

* `γ = ∑ r, n₃ r • γ_r` is the degree of `E^(n₃)`, for the roots `γ_r` of the word, and `q = v ^ 2`
  with `v = e^{h/2}`; for `γ = ∑ i, γ i • α_i` the number `(ρ, γ)` is `∑ i, γ i * d i`;
* `u''_h(m) = ∏_r v_r ^ (-m_r²) (q_r; q_r)_(m_r) / h ^ m_r`, with `v_r = v ^ d_i` and
  `q_r = v_r ^ 2` for the letter `i` of `w` at `r`;
* `u'_h(n₂) = ∏ i, (-1) ^ n₂ i / ((n₂ i)! d_i ^ n₂ i)`.

See more: habiro-le-unified-simple-lie p.47
Convention: the variable `X` is `√h`; the source has a longest reduced word. -/
def claspUnit (w : List I) (n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ)) : k⟦X⟧ :=
  ((UhB.q k (UhSqrt.parameter k) ^
      (-2 * ∑ i, (∑ r, n.2.2 r • C.wordRoot w r) i * C.d i) : k⟦X⟧ˣ) : k⟦X⟧) *
    claspUnit.root k C w n.1 *
    PowerSeries.C (algebraMap ℚ k
      (∏ i, (-1) ^ n.2.1 i / ((n.2.1 i).factorial * (C.d i : ℚ) ^ n.2.1 i))) *
    claspUnit.root k C w n.2.2

/-- The element `c''(n) = u_h(n) h^{‖n‖/2} e''_h(n)` of the quantum group `U_√h`, for
`n = (n₁, n₂, n₃)` as for the monomials `e_h(n)` along a word `w`, where `‖n‖` is the sum of all the
entries of `n`.  For a longest reduced word these elements are a topological basis of the core
subalgebra `X_h`.  With the basis `c'(n) = h^{‖n‖/2} e_h(n)` of `X_h` they present the clasp
element, `c = ∑ c'(n) ⊗ c''(n)`, so that the clasp form `L` has the values
`L(c''(n), c'(m)) = δ_(n,m)`.

See more: habiro-le-unified-simple-lie p.50
Convention: the variable `X` is `√h`; the source has a longest reduced word. -/
def claspDual (w : List I) (n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ)) :
    UhSqrt k C :=
  (claspUnit k C w n * X ^ (∑ r, n.1 r + (n.2.1.sum fun _ m => m) + ∑ r, n.2.2 r) : k⟦X⟧) •
    dualPBWElement k C (UhSqrt.parameter k) w n

end Published3.DrinfeldJimbo

end
