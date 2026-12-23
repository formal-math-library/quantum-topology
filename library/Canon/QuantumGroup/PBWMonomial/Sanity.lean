/-
Tests for the PBW monomials of the quantum group over the field of complex rational functions.
-/
import Canon.QuantumGroup.PBWMonomial
import Canon.QuantumGroup.PBW.Sanity
import Canon.Hadic.Basic.Sanity
import Canon.QuantumGroup.UhCartan.Sanity
import Canon.Lemmas.QuantumGroup.HadicPBW.LongestWord
import Canon.Lemmas.QuantumGroup.UhSl2Rep

/-!
# The PBW monomials `F^(n)`, `E^(n)`: tests

## `QuantumGroup.Uq.pbwMonomials`

Throughout `v` is the quantum parameter, a unit of `ℂ(v)`, and `U` is the quantum group of a
Cartan datum `C` over `ℂ(v)` at `v`, with torus part indexed by the root lattice.

* The pair is made of the two monomials in divided powers of `U` (`pbwMonomials_eq`), the
  values at the generators of `U` of the products `pbwDividedF`, `pbwDividedE`
  (`pbwMonomials_eq_pbwDivided`); for the empty word, and for every word with all exponents `0`,
  it is `(1, 1)` (`pbwMonomials_nil`, `pbwMonomials_zero`).
* Values: for a one-letter word the divided powers `(F_i^(n), E_i^(n))` of the generators
  (`pbwMonomials_singleton`); for a word `i, j` with `a i j = -1` and for the word `i, i` the
  products of two divided powers, the factor of the first position on the right
  (`pbwMonomials_pair_fst`, `pbwMonomials_pair_snd`, `pbwMonomials_self`); in type `B₂` each
  root vector with the parameter of its own letter (`pbwMonomials_typeB2_fst`,
  `pbwMonomials_typeB2_snd`); with one non-zero exponent, the divided power of a
  root vector (`pbwMonomials_single`); with exponents at most `1`, the product of the chosen root
  vectors in the order opposite to the positions (`pbwMonomials_of_le_one`).
* The divided powers: `(∏ r, [n_r]!) E^(n)` and `(∏ r, [n_r]!) F^(n)` are the products of the
  powers of the root vectors in the order opposite to the positions, and the factorials do not
  vanish (`prod_qFactorial_smul_pbwMonomials`).
* Degrees: `E^(n)` has degree `∑ n_r γ_r` and `F^(n)` degree `-∑ n_r γ_r`
  (`pbwMonomials_mem_gradedPart`).
* The statement of the source: for a reduced word of the longest element, in finite type, the
  `E^(n)` are a basis of `U⁺` and the `F^(n)` a basis of `U⁻`
  (`pbwMonomials_linearIndependent_span`).

## `QuantumGroup.UhB.pbwMonomials`

Throughout `τ = 1/2` is the parameter of the `h`-adic algebra `U_h = UhB ℂ C τ` over `ℂ⟦h⟧`,
whose quantum parameter is `v = e^{h/2}` (`uh_q_eq`).

* The pair is made of the two monomials in divided powers of `U_h` (`uh_pbwMonomials_eq`), the
  values at the generators of `U_h` of the same products `pbwDividedF`, `pbwDividedE` as in `U`
  (`uh_pbwMonomials_eq_pbwDivided`); for the empty word, and for every word with all exponents
  `0`, it is `(1, 1)` (`uh_pbwMonomials_nil`, `uh_pbwMonomials_zero`).
* Values: `uh_pbwMonomials_singleton`, `uh_pbwMonomials_pair_fst`, `uh_pbwMonomials_pair_snd`,
  `uh_pbwMonomials_self`, `uh_pbwMonomials_typeB2_fst`, `uh_pbwMonomials_typeB2_snd`,
  `uh_pbwMonomials_single`, `uh_pbwMonomials_of_le_one`, as for `U`.
* The divided powers: the quantum factorials are units of `ℂ⟦h⟧`, and `(∏ r, [n_r]!) E^(n)`,
  `(∏ r, [n_r]!) F^(n)` are the products of the powers of the root vectors
  (`uh_prod_qFactorial_smul_pbwMonomials`).
* Weights: `[H_i, E^(n)] = ⟨α_i^∨, ∑ n_r γ_r⟩ E^(n)` and the same for `F^(n)` with the opposite
  sign (`uh_pbwMonomials_weight`).
* The statement of the source: for a reduced word of the longest element the elements
  `F^(m) K_m H^k E^(n)` are a topological basis of `U_h`
  (`uh_isTopologicalBasis_pbwMonomials`), so that different exponents give different monomials
  `E^(n)` (`uh_pbwMonomials_injective`).
-/

namespace QuantumGroup

namespace PBWMonomialSanity

open Finsupp CartanDatum

/-- The quantum parameter `v`, as a unit of the field `ℂ(v)` of rational functions. -/
noncomputable abbrev v : (RatFunc ℂ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The parameter `v` is not a root of unity. -/
theorem v_pow_ne_one (n : ℕ) (hn : n ≠ 0) : v ^ n ≠ 1 := by
  intro h
  have h1 := congrArg Units.val h
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h1
  have h2 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ n) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 := by
    rw [map_pow, RatFunc.algebraMap_X, h1, map_one]
  have h3 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℂ h2)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h3
  exact hn h3

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

/-- **The link with the monomials of `U_q(𝔤)`.**  The two components are the monomials `F^(n)`
and `E^(n)` in divided powers of the quantum group over `ℂ(v)` at the parameter `v`. -/
theorem pbwMonomials_eq (w : List I) (n : Fin w.length → ℕ) :
    Uq.pbwMonomials C w n =
      (Uq.negDividedMonomial (RatFunc ℂ) v C w n, Uq.posDividedMonomial (RatFunc ℂ) v C w n) :=
  rfl

/-- The two components are the values of the products `pbwDividedF` and `pbwDividedE` of
divided powers of root vectors at the generators `E_j`, `F_j`, `K_j = K_(α_j)` and
`K_j⁻¹ = K_(-α_j)` of `U` and the parameter `v`; the monomials of the `h`-adic algebra are the
values of the same products. -/
theorem pbwMonomials_eq_pbwDivided (w : List I) (n : Fin w.length → ℕ) :
    Uq.pbwMonomials C w n =
      (pbwDividedF v C (Uq.E (RatFunc ℂ) v (RootDatum.rootLattice C))
          (Uq.F (RatFunc ℂ) v (RootDatum.rootLattice C))
          (fun i => Uq.K (RatFunc ℂ) v (RootDatum.rootLattice C) (single i 1))
          (fun i => Uq.K (RatFunc ℂ) v (RootDatum.rootLattice C) (single i (-1))) w n,
        pbwDividedE v C (Uq.E (RatFunc ℂ) v (RootDatum.rootLattice C))
          (Uq.F (RatFunc ℂ) v (RootDatum.rootLattice C))
          (fun i => Uq.K (RatFunc ℂ) v (RootDatum.rootLattice C) (single i 1))
          (fun i => Uq.K (RatFunc ℂ) v (RootDatum.rootLattice C) (single i (-1))) w n) :=
  rfl

/-- For the empty word both monomials are `1`. -/
theorem pbwMonomials_nil (n : Fin 0 → ℕ) : Uq.pbwMonomials C [] n = (1, 1) :=
  Prod.ext (PBWSanity.uq_monomials_nil (RatFunc ℂ) v C n).2.2.2
    (PBWSanity.uq_monomials_nil (RatFunc ℂ) v C n).2.2.1

/-- With all exponents `0` both monomials are `1`, for every word. -/
theorem pbwMonomials_zero (w : List I) : Uq.pbwMonomials C w (fun _ => 0) = (1, 1) :=
  Prod.ext (PBWSanity.uq_monomials_zero (RatFunc ℂ) v C w).2.2.2
    (PBWSanity.uq_monomials_zero (RatFunc ℂ) v C w).2.2.1

/-- For a one-letter word the monomials are the divided powers `F_i^(n)` and `E_i^(n)` of the
generators, at `v_i = v ^ d i`. -/
theorem pbwMonomials_singleton (i : I) (n : Fin 1 → ℕ) :
    Uq.pbwMonomials C [i] n =
      (dividedPowerB (v ^ C.d i) (Uq.F (RatFunc ℂ) v (RootDatum.rootLattice C) i) (n 0),
        dividedPowerB (v ^ C.d i) (Uq.E (RatFunc ℂ) v (RootDatum.rootLattice C) i) (n 0)) :=
  Prod.ext (PBWSanity.uq_negDividedMonomial_singleton (RatFunc ℂ) v C i n)
    (PBWSanity.uq_posDividedMonomial_singleton (RatFunc ℂ) v C i n)

/-- For a two-letter word `i, j` with `a i j = -1` the monomial `F^(n)` is the divided power of
`F_j F_i - v_i F_i F_j` at `v_j` times the divided power of `F_i` at `v_i`: the factor of the
second position stands on the left, and each root vector has the parameter of its own letter. -/
theorem pbwMonomials_pair_fst {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1) (n : Fin 2 → ℕ) :
    (Uq.pbwMonomials C [i, j] n).1 =
      dividedPowerB (v ^ C.d j)
          (Uq.F (RatFunc ℂ) v (RootDatum.rootLattice C) j *
              Uq.F (RatFunc ℂ) v (RootDatum.rootLattice C) i -
            ((v ^ C.d i : (RatFunc ℂ)ˣ) : RatFunc ℂ) •
              (Uq.F (RatFunc ℂ) v (RootDatum.rootLattice C) i *
                Uq.F (RatFunc ℂ) v (RootDatum.rootLattice C) j)) (n 1) *
        dividedPowerB (v ^ C.d i) (Uq.F (RatFunc ℂ) v (RootDatum.rootLattice C) i) (n 0) :=
  PBWSanity.uq_negDividedMonomial_pair (RatFunc ℂ) v C hij h n

/-- For a two-letter word `i, j` with `a i j = -1` the monomial `E^(n)` is the divided power of
`E_i E_j - v_i⁻¹ E_j E_i` at `v_j` times the divided power of `E_i` at `v_i`: the factor of the
second position stands on the left, and each root vector has the parameter of its own letter. -/
theorem pbwMonomials_pair_snd {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1) (n : Fin 2 → ℕ) :
    (Uq.pbwMonomials C [i, j] n).2 =
      dividedPowerB (v ^ C.d j)
          (Uq.E (RatFunc ℂ) v (RootDatum.rootLattice C) i *
              Uq.E (RatFunc ℂ) v (RootDatum.rootLattice C) j -
            (((v ^ C.d i)⁻¹ : (RatFunc ℂ)ˣ) : RatFunc ℂ) •
              (Uq.E (RatFunc ℂ) v (RootDatum.rootLattice C) j *
                Uq.E (RatFunc ℂ) v (RootDatum.rootLattice C) i)) (n 1) *
        dividedPowerB (v ^ C.d i) (Uq.E (RatFunc ℂ) v (RootDatum.rootLattice C) i) (n 0) :=
  PBWSanity.uq_posDividedMonomial_pair (RatFunc ℂ) v C hij h n

/-- For the word `i, i`, which is not reduced, the monomial `F^(n)` is the divided power of
`-K_i⁻¹ E_i` times the divided power of `F_i`, and `E^(n)` is the divided power of `-F_i K_i`
times the divided power of `E_i`: the exponent of the first position belongs to the generator,
on the right. -/
theorem pbwMonomials_self (i : I) (n : Fin 2 → ℕ) :
    Uq.pbwMonomials C [i, i] n =
      (dividedPowerB (v ^ C.d i)
          (-(Uq.K (RatFunc ℂ) v (RootDatum.rootLattice C) (single i (-1)) *
            Uq.E (RatFunc ℂ) v (RootDatum.rootLattice C) i)) (n 1) *
          dividedPowerB (v ^ C.d i) (Uq.F (RatFunc ℂ) v (RootDatum.rootLattice C) i) (n 0),
        dividedPowerB (v ^ C.d i)
          (-(Uq.F (RatFunc ℂ) v (RootDatum.rootLattice C) i *
            Uq.K (RatFunc ℂ) v (RootDatum.rootLattice C) (single i 1))) (n 1) *
          dividedPowerB (v ^ C.d i) (Uq.E (RatFunc ℂ) v (RootDatum.rootLattice C) i) (n 0)) :=
  Prod.ext (PBWSanity.uq_negDividedMonomial_self (RatFunc ℂ) v C i n)
    (PBWSanity.uq_posDividedMonomial_self (RatFunc ℂ) v C i n)

/-- In type `B₂` with the word `1, 0` (the long simple root, then the short one) the monomial
`F^(n)` is the divided power at `v` of `F_0 F_1 - v² F_1 F_0` times the divided power at `v²` of
`F_1`: the quantum factorial of a root is taken at `v_γ`. -/
theorem pbwMonomials_typeB2_fst (n : Fin 2 → ℕ) :
    (Uq.pbwMonomials typeB2 [1, 0] n).1 =
      dividedPowerB v
          (Uq.F (RatFunc ℂ) v (RootDatum.rootLattice typeB2) 0 *
              Uq.F (RatFunc ℂ) v (RootDatum.rootLattice typeB2) 1 -
            ((v ^ 2 : (RatFunc ℂ)ˣ) : RatFunc ℂ) •
              (Uq.F (RatFunc ℂ) v (RootDatum.rootLattice typeB2) 1 *
                Uq.F (RatFunc ℂ) v (RootDatum.rootLattice typeB2) 0)) (n 1) *
        dividedPowerB (v ^ 2) (Uq.F (RatFunc ℂ) v (RootDatum.rootLattice typeB2) 1) (n 0) :=
  PBWSanity.uq_negDividedMonomial_typeB2 (RatFunc ℂ) v n

/-- In type `B₂` with the word `1, 0` the monomial `E^(n)` is the divided power at `v` of
`E_1 E_0 - v⁻² E_0 E_1` times the divided power at `v²` of `E_1`: the quantum factorial of a
root is taken at `v_γ`. -/
theorem pbwMonomials_typeB2_snd (n : Fin 2 → ℕ) :
    (Uq.pbwMonomials typeB2 [1, 0] n).2 =
      dividedPowerB v
          (Uq.E (RatFunc ℂ) v (RootDatum.rootLattice typeB2) 1 *
              Uq.E (RatFunc ℂ) v (RootDatum.rootLattice typeB2) 0 -
            (((v ^ 2)⁻¹ : (RatFunc ℂ)ˣ) : RatFunc ℂ) •
              (Uq.E (RatFunc ℂ) v (RootDatum.rootLattice typeB2) 0 *
                Uq.E (RatFunc ℂ) v (RootDatum.rootLattice typeB2) 1)) (n 1) *
        dividedPowerB (v ^ 2) (Uq.E (RatFunc ℂ) v (RootDatum.rootLattice typeB2) 1) (n 0) :=
  PBWSanity.uq_posDividedMonomial_typeB2 (RatFunc ℂ) v n

/-- With a single non-zero exponent `n`, at position `r` of any word, the monomials are the
`n`-th divided powers of the root vectors `F_(γ_r)` and `E_(γ_r)` of that position, taken at
`v ^ d i` for the letter `i` of the word at that position. -/
theorem pbwMonomials_single (w : List I) (r : Fin w.length) (n : ℕ) :
    Uq.pbwMonomials C w (Pi.single r n) =
      (dividedPowerB (v ^ C.d (w.get r)) (Uq.negRootVector (RatFunc ℂ) v C w r) n,
        dividedPowerB (v ^ C.d (w.get r)) (Uq.posRootVector (RatFunc ℂ) v C w r) n) :=
  Prod.ext (PBWSanity.uq_dividedMonomial_single (RatFunc ℂ) v C w r n).2
    (PBWSanity.uq_dividedMonomial_single (RatFunc ℂ) v C w r n).1

/-- With exponents at most `1` the monomials are the products of the chosen root vectors in the
order opposite to that of the positions, for every word. -/
theorem pbwMonomials_of_le_one (w : List I) (n : Fin w.length → ℕ) (hn : ∀ r, n r ≤ 1) :
    Uq.pbwMonomials C w n =
      ((List.ofFn fun r => Uq.negRootVector (RatFunc ℂ) v C w r ^ n r).reverse.prod,
        (List.ofFn fun r => Uq.posRootVector (RatFunc ℂ) v C w r ^ n r).reverse.prod) :=
  Prod.ext (PBWSanity.uq_negDividedMonomial_eq_negPBWMonomial (RatFunc ℂ) v C w n hn)
    (PBWSanity.uq_posDividedMonomial_of_le_one (RatFunc ℂ) v C w n hn)

/-- **The divided powers.**  For every word and all exponents the quantum factorials `[n_r]!`,
at `v ^ d` for the letter at position `r`, do not vanish, and `(∏ r, [n_r]!) F^(n)` and
`(∏ r, [n_r]!) E^(n)` are the products of the powers `F_(γ_r) ^ n_r` and `E_(γ_r) ^ n_r` of the
root vectors in the order opposite to that of the positions: no divided power takes a default
value. -/
theorem prod_qFactorial_smul_pbwMonomials (w : List I) (n : Fin w.length → ℕ) :
    (∏ r, qFactorial (v ^ C.d (w.get r)) (n r)) ≠ 0 ∧
      (∏ r, qFactorial (v ^ C.d (w.get r)) (n r)) • (Uq.pbwMonomials C w n).1 =
        (List.ofFn fun r => Uq.negRootVector (RatFunc ℂ) v C w r ^ n r).reverse.prod ∧
      (∏ r, qFactorial (v ^ C.d (w.get r)) (n r)) • (Uq.pbwMonomials C w n).2 =
        (List.ofFn fun r => Uq.posRootVector (RatFunc ℂ) v C w r ^ n r).reverse.prod :=
  ⟨Finset.prod_ne_zero_iff.mpr fun r _ =>
      KBinomial.qFactorial_ne_zero (Uq.pow_d_ne_one v_pow_ne_one (w.get r)) (n r),
    (PBWSanity.uq_prod_qFactorial_smul_dividedMonomial_of_not_root (RatFunc ℂ) v C
      v_pow_ne_one w n).2,
    (PBWSanity.uq_prod_qFactorial_smul_dividedMonomial_of_not_root (RatFunc ℂ) v C
      v_pow_ne_one w n).1⟩

/-- **Degrees.**  For every word the monomial `F^(n)` is homogeneous of degree
`-∑ r, n r • γ_r` and the monomial `E^(n)` of degree `∑ r, n r • γ_r`, where `γ_r` is the root
of the position `r`. -/
theorem pbwMonomials_mem_gradedPart (w : List I) (n : Fin w.length → ℕ) :
    (Uq.pbwMonomials C w n).1 ∈
        Uq.gradedPart (RatFunc ℂ) v (RootDatum.rootLattice C) (-∑ r, n r • C.wordRoot w r) ∧
      (Uq.pbwMonomials C w n).2 ∈
        Uq.gradedPart (RatFunc ℂ) v (RootDatum.rootLattice C) (∑ r, n r • C.wordRoot w r) :=
  ⟨(PBWSanity.uq_dividedMonomial_mem_gradedPart (RatFunc ℂ) v C w n).2,
    (PBWSanity.uq_dividedMonomial_mem_gradedPart (RatFunc ℂ) v C w n).1⟩

/-- **The PBW monomials of a longest word are bases of `U⁻` and `U⁺`.**  For a datum of finite
type and a reduced word `w` of the longest element of the Weyl group, the monomials `F^(n)`,
for `n` in `ℕ^t`, are linearly independent and span the negative part `U⁻` of `U`, and the
monomials `E^(n)` are linearly independent and span the positive part `U⁺`. -/
theorem pbwMonomials_linearIndependent_span [Fintype I] (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) :
    (LinearIndependent (RatFunc ℂ) (fun n => (Uq.pbwMonomials C w n).1) ∧
        Submodule.span (RatFunc ℂ) (Set.range fun n => (Uq.pbwMonomials C w n).1) =
          Subalgebra.toSubmodule (Uq.negPart (RatFunc ℂ) v (RootDatum.rootLattice C))) ∧
      LinearIndependent (RatFunc ℂ) (fun n => (Uq.pbwMonomials C w n).2) ∧
        Submodule.span (RatFunc ℂ) (Set.range fun n => (Uq.pbwMonomials C w n).2) =
          Subalgebra.toSubmodule (Uq.posPart (RatFunc ℂ) v (RootDatum.rootLattice C)) :=
  ⟨(PBWSanity.uq_dividedMonomial_linearIndependent_span (RatFunc ℂ) v C hC v_pow_ne_one hw).2,
    (PBWSanity.uq_dividedMonomial_linearIndependent_span (RatFunc ℂ) v C hC v_pow_ne_one hw).1⟩

/-! ### The monomials of the `h`-adic algebra -/

/-- The parameter `τ = 1/2` of the `h`-adic algebra `UhB ℂ C τ` of the source. -/
noncomputable abbrev τ : PowerSeries ℂ :=
  PowerSeries.C (1 / 2)

/-- The quantum parameter of the `h`-adic algebra at `τ = 1/2` is `v = e^{h/2}`: the
exponential series with `h/2` substituted, whose linear coefficient is `1/2`. -/
theorem uh_q_eq :
    ((UhB.q ℂ τ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
        (PowerSeries.exp ℂ).subst (PowerSeries.X * PowerSeries.C (1 / 2)) ∧
      PowerSeries.coeff 1 ((UhB.q ℂ τ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 / 2 := by
  refine ⟨rfl, ?_⟩
  have h := UhB.coeff_one_q_zpow (k := ℂ) τ 1
  rw [zpow_one, Int.cast_one, one_mul, PowerSeries.constantCoeff_C] at h
  exact h

/-- **The link with the monomials of `U_h(𝔤)`.**  The two components are the monomials `F^(n)`
and `E^(n)` in divided powers of the `h`-adic algebra at the parameter `τ = 1/2`. -/
theorem uh_pbwMonomials_eq (w : List I) (n : Fin w.length → ℕ) :
    UhB.pbwMonomials C w n =
      (UhB.negDividedMonomial ℂ C τ w n, UhB.posDividedMonomial ℂ C τ w n) :=
  rfl

/-- The two components are the values of the products `pbwDividedF` and `pbwDividedE` of
divided powers of root vectors, the same as for the algebra over `ℂ(v)`, at the generators
`E_j`, `F_j`, the exponentials `K_j` and their inverses, and the parameter `v = e^{h/2}` of the
`h`-adic algebra. -/
theorem uh_pbwMonomials_eq_pbwDivided (w : List I) (n : Fin w.length → ℕ) :
    UhB.pbwMonomials C w n =
      (pbwDividedF (UhB.q ℂ τ) C (UhB.E ℂ C τ) (UhB.F ℂ C τ)
          (fun i => (UhB.K ℂ C τ i : UhB ℂ C τ))
          (fun i => ((UhB.K ℂ C τ i)⁻¹ : (UhB ℂ C τ)ˣ)) w n,
        pbwDividedE (UhB.q ℂ τ) C (UhB.E ℂ C τ) (UhB.F ℂ C τ)
          (fun i => (UhB.K ℂ C τ i : UhB ℂ C τ))
          (fun i => ((UhB.K ℂ C τ i)⁻¹ : (UhB ℂ C τ)ˣ)) w n) :=
  rfl

/-- For the empty word both monomials of the `h`-adic algebra are `1`. -/
theorem uh_pbwMonomials_nil (n : Fin 0 → ℕ) : UhB.pbwMonomials C [] n = (1, 1) :=
  Prod.ext (PBWSanity.uh_dividedMonomials_nil ℂ C τ n).2
    (PBWSanity.uh_dividedMonomials_nil ℂ C τ n).1

/-- With all exponents `0` both monomials of the `h`-adic algebra are `1`, for every word. -/
theorem uh_pbwMonomials_zero (w : List I) : UhB.pbwMonomials C w (fun _ => 0) = (1, 1) :=
  Prod.ext (PBWSanity.uh_dividedMonomials_zero ℂ C τ w).2
    (PBWSanity.uh_dividedMonomials_zero ℂ C τ w).1

/-- For a one-letter word the monomials of the `h`-adic algebra are the divided powers
`F_i^(n)` and `E_i^(n)` of the generators, at `v_i = v ^ d i`. -/
theorem uh_pbwMonomials_singleton (i : I) (n : Fin 1 → ℕ) :
    UhB.pbwMonomials C [i] n =
      (dividedPowerB (UhB.q ℂ τ ^ C.d i) (UhB.F ℂ C τ i) (n 0),
        dividedPowerB (UhB.q ℂ τ ^ C.d i) (UhB.E ℂ C τ i) (n 0)) :=
  Prod.ext (PBWSanity.uh_negDividedMonomial_singleton ℂ C τ i n)
    (PBWSanity.uh_posDividedMonomial_singleton ℂ C τ i n)

/-- For a two-letter word `i, j` with `a i j = -1`, in the `h`-adic algebra, the monomial
`F^(n)` is the divided power of `F_j F_i - v_i F_i F_j` at `v_j` times the divided power of
`F_i` at `v_i`: the factor of the second position stands on the left. -/
theorem uh_pbwMonomials_pair_fst {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (n : Fin 2 → ℕ) :
    (UhB.pbwMonomials C [i, j] n).1 =
      dividedPowerB (UhB.q ℂ τ ^ C.d j)
          (UhB.F ℂ C τ j * UhB.F ℂ C τ i -
            ((UhB.q ℂ τ ^ C.d i : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) •
              (UhB.F ℂ C τ i * UhB.F ℂ C τ j)) (n 1) *
        dividedPowerB (UhB.q ℂ τ ^ C.d i) (UhB.F ℂ C τ i) (n 0) :=
  PBWSanity.uh_negDividedMonomial_pair ℂ C τ hij h n

/-- For a two-letter word `i, j` with `a i j = -1`, in the `h`-adic algebra, the monomial
`E^(n)` is the divided power of `E_i E_j - v_i⁻¹ E_j E_i` at `v_j` times the divided power of
`E_i` at `v_i`: the factor of the second position stands on the left. -/
theorem uh_pbwMonomials_pair_snd {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (n : Fin 2 → ℕ) :
    (UhB.pbwMonomials C [i, j] n).2 =
      dividedPowerB (UhB.q ℂ τ ^ C.d j)
          (UhB.E ℂ C τ i * UhB.E ℂ C τ j -
            (((UhB.q ℂ τ ^ C.d i)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) •
              (UhB.E ℂ C τ j * UhB.E ℂ C τ i)) (n 1) *
        dividedPowerB (UhB.q ℂ τ ^ C.d i) (UhB.E ℂ C τ i) (n 0) :=
  PBWSanity.uh_posDividedMonomial_pair ℂ C τ hij h n

/-- For the word `i, i`, which is not reduced, in the `h`-adic algebra, the monomial `F^(n)` is
the divided power of `-K_i⁻¹ E_i` times the divided power of `F_i`, and `E^(n)` is the divided
power of `-F_i K_i` times the divided power of `E_i`: the exponent of the first position
belongs to the generator, on the right. -/
theorem uh_pbwMonomials_self (i : I) (n : Fin 2 → ℕ) :
    UhB.pbwMonomials C [i, i] n =
      (dividedPowerB (UhB.q ℂ τ ^ C.d i)
          (-((((UhB.K ℂ C τ i)⁻¹ : (UhB ℂ C τ)ˣ) : UhB ℂ C τ) * UhB.E ℂ C τ i)) (n 1) *
          dividedPowerB (UhB.q ℂ τ ^ C.d i) (UhB.F ℂ C τ i) (n 0),
        dividedPowerB (UhB.q ℂ τ ^ C.d i)
          (-(UhB.F ℂ C τ i * (UhB.K ℂ C τ i : UhB ℂ C τ))) (n 1) *
          dividedPowerB (UhB.q ℂ τ ^ C.d i) (UhB.E ℂ C τ i) (n 0)) :=
  Prod.ext (PBWSanity.uh_negDividedMonomial_self ℂ C τ i n)
    (PBWSanity.uh_posDividedMonomial_self ℂ C τ i n)

/-- In type `B₂` with the word `1, 0` (the long simple root, then the short one), in the
`h`-adic algebra, the monomial `F^(n)` is the divided power at `v` of `F_0 F_1 - v² F_1 F_0`
times the divided power at `v²` of `F_1`: the quantum factorial of a root is taken at `v_γ`. -/
theorem uh_pbwMonomials_typeB2_fst (n : Fin 2 → ℕ) :
    (UhB.pbwMonomials typeB2 [1, 0] n).1 =
      dividedPowerB (UhB.q ℂ τ)
          (UhB.F ℂ typeB2 τ 0 * UhB.F ℂ typeB2 τ 1 -
            ((UhB.q ℂ τ ^ 2 : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) •
              (UhB.F ℂ typeB2 τ 1 * UhB.F ℂ typeB2 τ 0)) (n 1) *
        dividedPowerB (UhB.q ℂ τ ^ 2) (UhB.F ℂ typeB2 τ 1) (n 0) :=
  (PBWSanity.uh_dividedMonomial_typeB2 ℂ τ n).2

/-- In type `B₂` with the word `1, 0`, in the `h`-adic algebra, the monomial `E^(n)` is the
divided power at `v` of `E_1 E_0 - v⁻² E_0 E_1` times the divided power at `v²` of `E_1`. -/
theorem uh_pbwMonomials_typeB2_snd (n : Fin 2 → ℕ) :
    (UhB.pbwMonomials typeB2 [1, 0] n).2 =
      dividedPowerB (UhB.q ℂ τ)
          (UhB.E ℂ typeB2 τ 1 * UhB.E ℂ typeB2 τ 0 -
            (((UhB.q ℂ τ ^ 2)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) •
              (UhB.E ℂ typeB2 τ 0 * UhB.E ℂ typeB2 τ 1)) (n 1) *
        dividedPowerB (UhB.q ℂ τ ^ 2) (UhB.E ℂ typeB2 τ 1) (n 0) :=
  (PBWSanity.uh_dividedMonomial_typeB2 ℂ τ n).1

/-- With a single non-zero exponent `n`, at position `r` of any word, the monomials of the
`h`-adic algebra are the `n`-th divided powers of the root vectors `F_(γ_r)` and `E_(γ_r)` of
that position, taken at `v ^ d i` for the letter `i` of the word at that position. -/
theorem uh_pbwMonomials_single (w : List I) (r : Fin w.length) (n : ℕ) :
    UhB.pbwMonomials C w (Pi.single r n) =
      (dividedPowerB (UhB.q ℂ τ ^ C.d (w.get r)) (UhB.negRootVector ℂ C τ w r) n,
        dividedPowerB (UhB.q ℂ τ ^ C.d (w.get r)) (UhB.posRootVector ℂ C τ w r) n) :=
  Prod.ext (PBWSanity.uh_dividedMonomial_single ℂ C τ w r n).2
    (PBWSanity.uh_dividedMonomial_single ℂ C τ w r n).1

/-- With exponents at most `1` the monomials of the `h`-adic algebra are the products of the
chosen root vectors in the order opposite to that of the positions, for every word. -/
theorem uh_pbwMonomials_of_le_one (w : List I) (n : Fin w.length → ℕ) (hn : ∀ r, n r ≤ 1) :
    UhB.pbwMonomials C w n =
      ((List.ofFn fun r => UhB.negRootVector ℂ C τ w r ^ n r).reverse.prod,
        (List.ofFn fun r => UhB.posRootVector ℂ C τ w r ^ n r).reverse.prod) :=
  Prod.ext (PBWSanity.uh_dividedMonomial_of_le_one ℂ C τ w n hn).2
    (PBWSanity.uh_dividedMonomial_of_le_one ℂ C τ w n hn).1

/-- **The divided powers.**  In the `h`-adic algebra, for every word and all exponents, the
quantum factorials `[n_r]!`, at `v ^ d` for the letter at position `r`, are units of `ℂ⟦h⟧`,
and `(∏ r, [n_r]!) F^(n)` and `(∏ r, [n_r]!) E^(n)` are the products of the powers
`F_(γ_r) ^ n_r` and `E_(γ_r) ^ n_r` of the root vectors in the order opposite to that of the
positions: no divided power takes a default value. -/
theorem uh_prod_qFactorial_smul_pbwMonomials (w : List I) (n : Fin w.length → ℕ) :
    IsUnit (∏ r, qFactorial (UhB.q ℂ τ ^ C.d (w.get r)) (n r)) ∧
      (∏ r, qFactorial (UhB.q ℂ τ ^ C.d (w.get r)) (n r)) • (UhB.pbwMonomials C w n).1 =
        (List.ofFn fun r => UhB.negRootVector ℂ C τ w r ^ n r).reverse.prod ∧
      (∏ r, qFactorial (UhB.q ℂ τ ^ C.d (w.get r)) (n r)) • (UhB.pbwMonomials C w n).2 =
        (List.ofFn fun r => UhB.posRootVector ℂ C τ w r ^ n r).reverse.prod :=
  ⟨IsUnit.prod_iff.mpr fun _ _ => UhB.isUnit_qFactorial_q_pow ℂ τ _ _,
    (PBWSanity.uh_prod_qFactorial_smul_dividedMonomial ℂ C τ w n).2,
    (PBWSanity.uh_prod_qFactorial_smul_dividedMonomial ℂ C τ w n).1⟩

/-- **Weights.**  In the `h`-adic algebra, for every word `w`, exponents `n` and index `i`,
`H_i F^(n) - F^(n) H_i = ⟨α_i^∨, -∑ r, n_r γ_r⟩ F^(n)` and
`H_i E^(n) - E^(n) H_i = ⟨α_i^∨, ∑ r, n_r γ_r⟩ E^(n)`, where `γ_r` is the root of the position
`r` and `⟨α_i^∨, γ⟩ = ∑_j γ_j a i j`. -/
theorem uh_pbwMonomials_weight (w : List I) (n : Fin w.length → ℕ) (i : I) :
    UhB.H ℂ C τ i * (UhB.pbwMonomials C w n).1 - (UhB.pbwMonomials C w n).1 * UhB.H ℂ C τ i =
        ((-∑ r, n r • C.wordRoot w r).sum fun j m => m * C.cartan i j) •
          (UhB.pbwMonomials C w n).1 ∧
      UhB.H ℂ C τ i * (UhB.pbwMonomials C w n).2 - (UhB.pbwMonomials C w n).2 * UhB.H ℂ C τ i =
        ((∑ r, n r • C.wordRoot w r).sum fun j m => m * C.cartan i j) •
          (UhB.pbwMonomials C w n).2 :=
  ⟨(PBWSanity.uh_dividedMonomial_weight ℂ C τ w n i).2,
    (PBWSanity.uh_dividedMonomial_weight ℂ C τ w n i).1⟩

/-- **The PBW monomials of a longest word give a topological basis of `U_h`.**  For a reduced
word `w` of the longest element of the Weyl group, the elements `F^(m) K_m H^k E^(n)`, for `m`,
`n` in `ℕ^t` and `k` a family of exponents of the Cartan elements of the simple roots, where
`K_m = K_(∑ r, m_r γ_r)`, are a topological basis of the `h`-adic algebra over `ℂ⟦h⟧`. -/
theorem uh_isTopologicalBasis_pbwMonomials {w : List I} (hw : C.IsLongestWord w) :
    Hadic.IsTopologicalBasis ℂ
      (fun σ : (Fin w.length → ℕ) × (Fin w.length → ℕ) × (I →₀ ℕ) =>
        (UhB.pbwMonomials C w σ.1).1 *
          (UhB.rootK ℂ C τ (∑ r, σ.1 r • C.wordRoot w r) : UhB ℂ C τ) *
          UhB.cartanMonomial ℂ C τ σ.2.2 * (UhB.pbwMonomials C w σ.2.1).2) :=
  UhB.isTopologicalBasis_pbwFamily_of_isLongestWord ℂ C τ
    (by rw [PowerSeries.constantCoeff_C]; norm_num) hw

/-- For a reduced word of the longest element, different exponents give different monomials
`E^(n)` of the `h`-adic algebra: `E^(n)` is the member `F^(0) K_0 H^0 E^(n)` of the topological
basis. -/
theorem uh_pbwMonomials_injective {w : List I} (hw : C.IsLongestWord w) :
    Function.Injective fun n => (UhB.pbwMonomials C w n).2 := by
  have h := (uh_isTopologicalBasis_pbwMonomials C hw).injective
  have key : ∀ n : Fin w.length → ℕ,
      (UhB.pbwMonomials C w (0 : Fin w.length → ℕ)).1 *
          (UhB.rootK ℂ C τ (∑ r, (0 : Fin w.length → ℕ) r • C.wordRoot w r) : UhB ℂ C τ) *
          UhB.cartanMonomial ℂ C τ 0 * (UhB.pbwMonomials C w n).2 =
        (UhB.pbwMonomials C w n).2 := fun n => by
    have h0 : UhB.pbwMonomials C w (0 : Fin w.length → ℕ) = (1, 1) := uh_pbwMonomials_zero C w
    simp only [h0, Pi.zero_apply, zero_smul, Finset.sum_const_zero, UhCartanSanity.rootK_zero,
      Units.val_one, UhCartanSanity.cartanMonomial_zero, mul_one, one_mul]
  intro n n' hnn
  have h1 := @h (0, n, 0) (0, n', 0) (by
    simp only at hnn ⊢
    rw [key n, key n', hnn])
  exact (Prod.ext_iff.mp (Prod.ext_iff.mp h1).2).1

end PBWMonomialSanity

end QuantumGroup
