import Canon.RepresentationTheory.Modular.MomentGraph.BottSamelson
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Quotient.Defs

noncomputable section

open LaurentPolynomial

open scoped Polynomial

namespace Polynomial

variable (K : Type*) [Field K]

/-- The grading of `K[t]` with `t` in degree `2`: the degree-`n` part is spanned by the monomials
`t^k` with `2k = n` (`K t^{n/2}` for `n ≥ 0` even, `0` otherwise).
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, Definition 4.4, p. 15.
Catalogue: rt-def-lefschetz-condition-center-l. -/
def evenGrading (n : ℤ) : AddSubgroup K[X] where
  carrier := {p | ∀ k : ℕ, p.coeff k ≠ 0 → 2 * (k : ℤ) = n}
  zero_mem' k h := absurd (coeff_zero k) h
  add_mem' {p q} hp hq k h := by
    rw [coeff_add] at h
    by_cases hpk : p.coeff k = 0
    · exact hq k (by simpa [hpk] using h)
    · exact hp k hpk
  neg_mem' {p} hp k h := hp k (by simpa using h)

/-- The grading of the free module `K[t]^r = ⊕_i K[t]{−d_i}` whose `i`-th generator has degree
`d i`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.2, unnumbered, p. 17.
Catalogue: rt-def-lefschetz-condition-center-l. -/
def freeGrading {r : ℕ} (d : Fin r → ℤ) (n : ℤ) : AddSubgroup (Fin r → K[X]) :=
  AddSubgroup.pi Set.univ fun i => evenGrading K (n - d i)

/-- A map `f : A → B` as in Fiebig §4.1: an injective `K[t]`-linear map of degree zero between
graded free `K[t]`-modules of finite rank that is an isomorphism over `K[t, t⁻¹]`, i.e. whose
cokernel is a torsion module, `t^N coker f = 0`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, Definition 4.4, p. 15.
Catalogue: rt-def-lefschetz-condition-center-l. -/
structure GradedFreeEmbedding {A B : Type*} [AddCommGroup A] [Module K[X] A] [AddCommGroup B]
    [Module K[X] B] (𝓐 : ℤ → AddSubgroup A) (𝓑 : ℤ → AddSubgroup B) extends A →ₗ[K[X]] B where
  /-- `A` is graded free of finite rank. -/
  free_source : ∃ r : ℕ, Nonempty (GradedBasis (Fin r) (evenGrading K) 𝓐)
  /-- `B` is graded free of finite rank. -/
  free_target : ∃ r : ℕ, Nonempty (GradedBasis (Fin r) (evenGrading K) 𝓑)
  /-- `f` has degree zero. -/
  map_mem : ∀ (n : ℤ) (a : A), a ∈ 𝓐 n → toLinearMap a ∈ 𝓑 n
  /-- `f` is injective. -/
  injective : Function.Injective toLinearMap
  /-- The cokernel is killed by a power of `t`. -/
  torsion : ∃ N : ℕ, ∀ b : B, (X ^ N : K[X]) • b ∈ LinearMap.range toLinearMap

namespace GradedFreeEmbedding

variable {K} {A B : Type*} [AddCommGroup A] [Module K[X] A] [AddCommGroup B] [Module K[X] B]
  {𝓐 : ℤ → AddSubgroup A} {𝓑 : ℤ → AddSubgroup B} (f : GradedFreeEmbedding K 𝓐 𝓑)

/-- The degree-`n` part `(coker f)_n` of the cokernel: the image of `B_n` in `B / f(A)`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, Definition 4.4, p. 15.
Catalogue: rt-def-lefschetz-condition-center-l. -/
def cokernelPiece (n : ℤ) : AddSubgroup (B ⧸ LinearMap.range f.toLinearMap) :=
  (𝓑 n).map (LinearMap.range f.toLinearMap).mkQ.toAddMonoidHom

/-- The Lefschetz condition with center `l`: for each `n ≥ 1` multiplication by `t^n` is a
bijection `(coker f)_{l−1−n} → (coker f)_{l−1+n}`; equivalently `coker f` is a sum of
`K[t]/⟨t^a⟩{−l+a}` (see the module doc for the shift of Definition 4.4's indices).
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, Definition 4.4, p. 15.
Catalogue: rt-def-lefschetz-condition-center-l. -/
def LefschetzCondition (l : ℤ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ c ∈ f.cokernelPiece (l - 1 - n), (X ^ n : K[X]) • c = 0 → c = 0) ∧
    ∀ c ∈ f.cokernelPiece (l - 1 + n), ∃ c₀ ∈ f.cokernelPiece (l - 1 - n), (X ^ n : K[X]) • c₀ = c

/-- `D = ((a_1, b_1), …, (a_r, b_r))` is the Lefschetz datum of `f`: `a_i > 0` and
`coker f ≅ ⊕_i K[t]/⟨t^{a_i}⟩{b_i}`, i.e. `coker f` is the internal direct sum of cyclic
submodules `K[t] c_i` with `c_i` homogeneous of degree `−b_i` and annihilator `⟨t^{a_i}⟩`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, Definition 5.1, p. 16.
Catalogue: rt-def-lefschetz-datum-map-f-b. -/
def IsLefschetzDatum (D : Multiset (ℕ × ℤ)) : Prop :=
  ∃ (r : ℕ) (a : Fin r → ℕ) (b : Fin r → ℤ) (c : Fin r → B ⧸ LinearMap.range f.toLinearMap),
    D = Finset.univ.val.map (fun i => (a i, b i)) ∧
    (∀ i, 0 < a i ∧ c i ∈ f.cokernelPiece (-b i) ∧ ∀ p : K[X], p • c i = 0 ↔ X ^ a i ∣ p) ∧
    DirectSum.IsInternal fun i => Submodule.span K[X] {c i}

end GradedFreeEmbedding

/-- Membership in the degree-`n` part of `K[t]` (`t` in degree `2`).
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, Definition 4.4, p. 15.
Catalogue: rt-def-lefschetz-condition-center-l. -/
@[simp] lemma mem_evenGrading {K : Type*} [Field K] {n : ℤ} {p : K[X]} :
    p ∈ evenGrading K n ↔ ∀ k : ℕ, p.coeff k ≠ 0 → 2 * (k : ℤ) = n := Iff.rfl

end Polynomial

/-- The sum of the exponents `d_p = Σ_n n c_n = (d/dv p)(1)` of `p = Σ_n c_n v^n ∈ ℤ[v, v⁻¹]`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered, p. 18.
Catalogue: rt-def-number-d. -/
def LaurentPolynomial.exponentSum (p : ℤ[T;T⁻¹]) : ℤ :=
  p.coeff.sum fun n c => n * c

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `r(s) = max_x r_x`, `r_x = a_x(1)`: the largest value at `v = 1` of a coefficient `a_x` of
the Bott–Samelson element `H(s) = Σ_x a_x H_x` (maximum over all `x ∈ W`).
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered, p. 18.
Catalogue: rt-def-number-r. -/
def bottSamelsonMaxRank (s : List B) : ℤ :=
  ⨆ x : W, eval₂ (RingHom.id ℤ) 1 (cs.bottSamelsonCoeff s x)

/-- `d(s) = max_x d_x`, `d_x = (d/dv a_x)(1)` the sum of the exponents of `a_x`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered, p. 18.
Catalogue: rt-def-number-d. -/
def bottSamelsonMaxExponentSum (s : List B) : ℤ :=
  ⨆ x : W, (cs.bottSamelsonCoeff s x).exponentSum

/-- `U(s) = r! (r! (r − 1)! N^{l + 2d})^r` for `s = (s_1, …, s_l)`, `r = r(s)`, `d = d(s)`, and
`N` a natural number which in the source is attached to the graph of `s`; here it is simply
taken as an argument.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered, p. 18.
Catalogue: rt-def-number-u. -/
def characteristicBound (N : ℕ) (s : List B) : ℕ :=
  let r := (cs.bottSamelsonMaxRank s).toNat
  let d := (cs.bottSamelsonMaxExponentSum s).toNat
  r.factorial * (r.factorial * (r - 1).factorial * N ^ (s.length + 2 * d)) ^ r

/-- `U(w) = min_s U(s)` over the reduced expressions `s` of `w`, with `N(s)` given by `N`; at
`w = ŵ_0` it is Fiebig's bound `U(ŵ_0) = min_s r!(r!(r−1)! N^{l(ŵ_0)+2d})^r`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered, p. 18.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §1.3, unnumbered (displayed formula), p. 2.
Catalogue: rt-def-number-u-2. -/
def reducedCharacteristicBound (N : List B → ℕ) (w : W) : ℕ :=
  sInf {U | ∃ s, cs.IsReduced s ∧ cs.wordProd s = w ∧ U = cs.characteristicBound (N s) s}

end CoxeterSystem
