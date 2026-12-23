/-
The braid elements and the product formula for the R-matrix of weight-graded divided-power data in
an algebra.
-/
import Canon.QuantumGroup.QNumber
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Braid elements and the product formula for the R-matrix of weight-graded data

A finite-dimensional module `V` of type 1 over a quantized enveloping algebra, at generic `q` or at
a root of unity, gives the following data in the algebra `A = End V`: the divided powers
`e i n`, `f i n` of the raising and lowering generators, and the projections `P μ` onto the weight
spaces, `μ : I → ℤ` being a weight written through its values `μ i = ⟨μ, α_i^∨⟩`.  This file
builds, from such data in arbitrary algebras over a commutative ring `k` and without any division,

* `QuantumGroup.braidElt`: Lusztig's braid element (the quantum Weyl group element) of one index;
* `QuantumGroup.braidConj`: conjugation by the braid elements along a word, which produces the
  divided powers of the root vectors;
* `QuantumGroup.rMatrixFormula`: the product formula for the universal R-matrix, an element of
  `A ⊗[k] B`.

All sums are `finsum`s: they are finite for the data of a finite-dimensional module, where only
finitely many weights occur and the divided powers `e i n`, `f i n` vanish for large `n`.
-/

open TensorProduct

namespace QuantumGroup

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable {I : Type*}

/-- One term of Lusztig's braid element: `(-1)^b v^(b - a c) • E^(a) F^(b) E^(c) P (b - a - c)`,
where `e a`, `f b` stand for the divided powers `E^(a)`, `F^(b)` and `P n` for the projection onto
the vectors of weight `n`. -/
def braidTerm (v : kˣ) (e f : ℕ → A) (P : ℤ → A) (a b c : ℕ) : A :=
  ((-1) ^ b * ((v ^ ((b : ℤ) - a * c) : kˣ) : k)) • (e a * f b * e c * P ((b : ℤ) - a - c))

/-- Lusztig's braid element for one index.  Here `e a` and `f b` stand for the divided powers
`E^(a)`, `F^(b)`, the element `P n` for the projection onto the vectors `z` with `K z = v ^ n • z`
of weight `n`, and the value is `∑ (-1)^b v^(b - a c) E^(a) F^(b) E^(c) P (b - a - c)` over all
natural numbers `a`, `b`, `c`: a vector of weight `n` is sent to
`∑_{b - a - c = n} (-1)^b v^(b - a c) E^(a) F^(b) E^(c) z`, of weight `-n`.  This is the
operator `T''_{i,1}` of Lusztig.  With the roles of `e` and `f` exchanged, `v` inverted and the
weights negated the same formula gives the inverse element, `braidElt v⁻¹ f e fun n => P (-n)`. -/
noncomputable def braidElt (v : kˣ) (e f : ℕ → A) (P : ℤ → A) : A :=
  ∑ᶠ x : ℕ × ℕ × ℕ, braidTerm v e f P x.1 x.2.1 x.2.2

/-- The sum of the weight projections `P μ` over the weights `μ` with `μ i = n`: the projection
onto the vectors whose weight has `i`-th coordinate `n`. -/
noncomputable def coordProj (P : (I → ℤ) → A) (i : I) (n : ℤ) : A :=
  ∑ᶠ μ ∈ {μ : I → ℤ | μ i = n}, P μ

/-- Conjugation by the braid elements along a word: for the word `i₁ i₂ ⋯ i_m` the value at `x` is
`T_{i₁} T_{i₂} ⋯ T_{i_m} x T_{i_m}⁻¹ ⋯ T_{i₂}⁻¹ T_{i₁}⁻¹`, where `T_i` is the braid element
`braidElt` of the index `i` for the data `v i`, `e i`, `f i` and the projections `coordProj P i`,
and `T_i⁻¹` is written by the same formula for the exchanged data.  Applied to the divided power
`e j t` this gives the divided power of a root vector. -/
noncomputable def braidConj (v : I → kˣ) (e f : I → ℕ → A) (P : (I → ℤ) → A) (w : List I)
    (x : A) : A :=
  w.foldr (fun i y => braidElt (v i) (e i) (f i) (coordProj P i) * y *
    braidElt (v i)⁻¹ (f i) (e i) fun n => coordProj P i (-n)) x

/-- The product formula for the universal R-matrix, in general data: for two families of
weight-graded divided-power data, in algebras `A` and `B`, and a word `w = i₁ ⋯ i_N`, the element
`(∑_{λ, μ} χ λ μ • P λ ⊗ P' μ) * ∏_{r = 1}^{N} ∑_t c_t(v_r) • E_r^(t) ⊗ F_r^(t)` of `A ⊗[k] B`,
with `v_r = v i_r`, `c_t(v) = v^(t(t+1)/2) (1 - v⁻²)^t [t]_v!`, and the root vectors
`E_r^(t) = T_{i₁} ⋯ T_{i_(r-1)} (e i_r t)` in `A`, `F_r^(t) = T_{i₁} ⋯ T_{i_(r-1)} (f' i_r t)` in
`B` (conjugation by braid elements, `braidConj`).  The sums over `t` start at `t = 0`, the factors
are multiplied in the order of the word, and the diagonal factor stands on the left.

Fed with the values `χ λ μ = q^(λ, μ)` of the diagonal factor, the parameters `v i = q^(d_i)`, the
divided powers and the weight projections of two modules of a quantum group, and a reduced word
of the longest element of the Weyl group, this is the universal R-matrix of the coproduct
`Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`, acting on the two modules: see
`QuantumGroup.braiding`; for the restricted quantum group the same formula is written out in
`QuantumGroup.RestrictedUq.rMatrixAlong`.  A sum with infinitely many non-zero terms is `0`; this
does not happen for the data of modules of finite dimension. -/
noncomputable def rMatrixFormula (χ : (I → ℤ) → (I → ℤ) → k) (v : I → kˣ) (e f : I → ℕ → A)
    (P : (I → ℤ) → A) (e' f' : I → ℕ → B) (P' : (I → ℤ) → B) (w : List I) : A ⊗[k] B :=
  (∑ᶠ x : (I → ℤ) × (I → ℤ), χ x.1 x.2 • (P x.1 ⊗ₜ[k] P' x.2)) *
    (List.ofFn fun r : Fin w.length =>
      ∑ᶠ t : ℕ, (((v (w.get r) ^ (t * (t + 1) / 2) : kˣ) : k) *
          (1 - ((v (w.get r) ^ (-2 : ℤ) : kˣ) : k)) ^ t * qFactorial (v (w.get r)) t) •
        (braidConj v e f P (w.take r) (e (w.get r) t) ⊗ₜ[k]
          braidConj v e' f' P' (w.take r) (f' (w.get r) t))).prod

end QuantumGroup
