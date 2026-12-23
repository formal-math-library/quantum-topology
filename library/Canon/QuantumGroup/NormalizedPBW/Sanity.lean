/-
Tests for the normalized PBW monomials of the h-adic quantum group.
-/
import Canon.QuantumGroup.NormalizedPBW
import Canon.QuantumGroup.NormalizedPBW.SanityParts

/-!
# The normalized PBW monomials `E_n`, `F_n` of `U_h(𝔤)`: tests

The tests are stated for the pair `UhB.normalizedMonomials k C t w n = (E_n, F_n)`: `E_n` is its
first member and `F_n` its second.  Throughout `v = e^{t h}` is the parameter of `UhB k C t`,
`v_r = v ^ d i` for the letter `i` of a word `w` at position `r`, and `E_r`, `F_r` are the root
vectors of `w`.  The proofs are in `Canon.QuantumGroup.NormalizedPBW.SanityParts`, where the two
members are computed one at a time.

* The source's second forms: `E_n` is the product in decreasing order of the
  `(v_r - v_r⁻¹)^{n_r} E_r^{n_r}` and `F_n` that of the
  `(-1)^{n_r} v_r^{-n_r (n_r - 1)/2} F_r^(n_r)`
  (`normalizedPosMonomial_eq_prod`, `normalizedNegMonomial_eq_prod`).  At `n = 0` both are `1`
  (`normalizedPosMonomial_zero`, `normalizedNegMonomial_zero`).
* What the normalisation is for: `E_n` is divisible by `h ^ (∑ r, n r)`
  (`exists_normalizedPosMonomial_eq_smul`), the terms of the quasi-R-matrix are the `F_n ⊗̂ E_n`
  (`term_eq_tmul`) and the quasi-R-matrix is their sum (`hasSum_tmul_normalized`).
* Rank one: `E_n = (v - v⁻¹)^n E^n` and `F_n = (-1)^n v^{-n (n - 1)/2} F^(n)`
  (`normalizedPosMonomial_singleton`, `normalizedNegMonomial_singleton`), with the first values
  `E_1 = (v - v⁻¹) E`, `F_1 = -F`, `(v + v⁻¹) F_2 = v⁻¹ F²` (`normalizedPosMonomial_singleton_one`,
  `normalizedNegMonomial_singleton_one`, `normalizedNegMonomial_singleton_two`).
* Type `A₂`, the longest word `i, j, i`: both monomials in the generators
  (`normalizedPosMonomial_triple`, `normalizedNegMonomial_triple`), and their images in the
  vector representation of `U_h(𝔰𝔩₃)`, which tells the two orders of the factors apart
  (`map_normalizedPosMonomial_typeA2`, `map_normalizedNegMonomial_typeA2`).
* Degrees for the grading by the root lattice: `E_n` has degree `∑ r, n_r γ_r` and `F_n` the
  opposite degree (`H_mul_normalizedPosMonomial_sub`, `H_mul_normalizedNegMonomial_sub`).
* The source's own form: in finite type the braid automorphisms `T_i` of `U_h(𝔤)` exist and the
  monomials are formed with the root vectors `T_{w_0} ⋯ T_{w_{r-1}} (E_{w_r})`,
  `T_{w_0} ⋯ T_{w_{r-1}} (F_{w_r})` (`exists_isUhBraidFamily_normalized_eq_prod`).
* The normalisation matters: `E_n` and `F_n` are not the monomials `E^(n)`, `F^(n)` in the divided
  powers (`normalizedPosMonomial_ne_posDividedMonomial`,
  `normalizedNegMonomial_ne_negDividedMonomial`).
-/

namespace QuantumGroup

namespace UhB

namespace NormalizedPBWSanity

open PowerSeries Kronecker

section General

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- **The source's second form of `E_n`.**  The monomial `E_n` is the product, in decreasing
order of the position `r`, of the elements `(v_r - v_r⁻¹)^{n_r} E_r^{n_r}`. -/
theorem normalizedPosMonomial_eq_prod (w : List I) (n : Fin w.length → ℕ) :
    (normalizedMonomials k C t w n).1 =
      (List.ofFn fun r : Fin w.length =>
        ((((q k t ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
            (((q k t ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n r) •
          posRootVector k C t w r ^ n r).reverse.prod :=
  NormalizedPBWParts.normalizedPosMonomial_eq_prod k C t w n

/-- **The source's second form of `F_n`.**  The monomial `F_n` is the product, in decreasing
order of the position `r`, of the elements `(-1)^{n_r} v_r^{-n_r (n_r - 1)/2} F_r^(n_r)`. -/
theorem normalizedNegMonomial_eq_prod (w : List I) (n : Fin w.length → ℕ) :
    (normalizedMonomials k C t w n).2 =
      (List.ofFn fun r : Fin w.length =>
        ((-1) ^ n r * (((q k t ^ C.d (w.get r)) ^ (-((n r).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
          dividedPowerB (q k t ^ C.d (w.get r)) (negRootVector k C t w r) (n r)).reverse.prod :=
  NormalizedPBWParts.normalizedNegMonomial_eq_prod k C t w n

/-- The monomials of the family `0` are `1`. -/
theorem normalizedPosMonomial_zero (w : List I) : (normalizedMonomials k C t w 0).1 = 1 :=
  NormalizedPBWParts.normalizedPosMonomial_zero k C t w

/-- The monomials of the family `0` are `1`. -/
theorem normalizedNegMonomial_zero (w : List I) : (normalizedMonomials k C t w 0).2 = 1 :=
  NormalizedPBWParts.normalizedNegMonomial_zero k C t w

/-- **The purpose of the normalisation of `E_n`.**  The monomial `E_n` is divisible by
`h ^ (∑ r, n r)`: each factor `v_r - v_r⁻¹` is a multiple of `h`. -/
theorem exists_normalizedPosMonomial_eq_smul (w : List I) (n : Fin w.length → ℕ) :
    ∃ y : UhB k C t, (normalizedMonomials k C t w n).1 = (X ^ (∑ r, n r) : k⟦X⟧) • y :=
  NormalizedPBWParts.exists_normalizedPosMonomial_eq_smul k C t w n

/-- **The quasi-R-matrix in the normalized monomials.**  The term of index `n` of the
quasi-R-matrix of `U_h(𝔤)` along `w` is `F_n ⊗̂ E_n`. -/
theorem term_eq_tmul (w : List I) (n : Fin w.length → ℕ) :
    quasiRMatrixOp.term k C t w n =
      Hadic.tmul k (normalizedMonomials k C t w n).2 (normalizedMonomials k C t w n).1 :=
  NormalizedPBWParts.term_eq_tmul k C t w n

/-- **The quasi-R-matrix is the sum of the `F_n ⊗̂ E_n`.**  Along every word the quasi-R-matrix
`Θ` of `U_h(𝔤)` is the sum, in the `h`-adic topology, of the elements `F_n ⊗̂ E_n` over all
families `n`: the normalisations of `E_n` and `F_n` are the coefficients of `Θ`. -/
theorem hasSum_tmul_normalized (w : List I) :
    Hadic.HasSum k
      (fun n : Fin w.length → ℕ =>
        Hadic.tmul k (normalizedMonomials k C t w n).2 (normalizedMonomials k C t w n).1)
      (quasiRMatrixOp k C t w) :=
  NormalizedPBWParts.hasSum_tmul_normalized k C t w

end General

section OneLetter

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- **Rank one.**  Along a one-letter word, the longest word of `𝔰𝔩₂`, the monomial `E_n` is
`(v_i - v_i⁻¹)^n E_i^n`. -/
theorem normalizedPosMonomial_singleton (i : I) (n : Fin 1 → ℕ) :
    (normalizedMonomials k C t [i] n).1 =
      ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 0) •
        E k C t i ^ n 0 :=
  NormalizedPBWParts.normalizedPosMonomial_singleton k C t i n

/-- **Rank one.**  Along a one-letter word the monomial `F_n` is
`(-1)^n v_i^{-n (n - 1)/2} F_i^(n)`. -/
theorem normalizedNegMonomial_singleton (i : I) (n : Fin 1 → ℕ) :
    (normalizedMonomials k C t [i] n).2 =
      ((-1) ^ n 0 * (((q k t ^ C.d i) ^ (-((n 0).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
        dividedPowerB (q k t ^ C.d i) (F k C t i) (n 0) :=
  NormalizedPBWParts.normalizedNegMonomial_singleton k C t i n

/-- The first values in rank one: `E_1 = (v_i - v_i⁻¹) E_i`. -/
theorem normalizedPosMonomial_singleton_one (i : I) :
    (normalizedMonomials k C t [i] ![1]).1 =
      (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • E k C t i :=
  NormalizedPBWParts.normalizedPosMonomial_singleton_one k C t i

/-- The first values in rank one: `F_1 = -F_i`. -/
theorem normalizedNegMonomial_singleton_one (i : I) :
    (normalizedMonomials k C t [i] ![1]).2 = -F k C t i :=
  NormalizedPBWParts.normalizedNegMonomial_singleton_one k C t i

/-- The first values in rank one: `F_2 = v_i⁻¹ F_i^(2)`, that is
`(v_i + v_i⁻¹) F_2 = v_i⁻¹ F_i²`. -/
theorem normalizedNegMonomial_singleton_two (i : I) :
    ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) + (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧))) •
        (normalizedMonomials k C t [i] ![2]).2 =
      (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) • F k C t i ^ 2 :=
  NormalizedPBWParts.normalizedNegMonomial_singleton_two k C t i

end OneLetter

section Triple

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- **Type `A₂`.**  For `a_ij = a_ji = -1` and the word `i, j, i`, the longest reduced word of
`𝔰𝔩₃`, with the roots `α_i`, `α_i + α_j`, `α_j` and the root vectors `E_i`,
`E_i E_j - v_i⁻¹ E_j E_i`, `E_j`, the monomial `E_n` is
`(u_i^{n_2} E_j^{n_2}) (u_j^{n_1} (E_i E_j - v_i⁻¹ E_j E_i)^{n_1}) (u_i^{n_0} E_i^{n_0})`, where
`u_l = v_l - v_l⁻¹`. -/
theorem normalizedPosMonomial_triple {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) (n : Fin 3 → ℕ) :
    (normalizedMonomials k C t [i, j, i] n).1 =
      ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 2 •
          E k C t j ^ n 2) *
        (((((q k t ^ C.d j : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d j)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 1 •
            (E k C t i * E k C t j -
              (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) • (E k C t j * E k C t i)) ^ n 1) *
          ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 0 •
            E k C t i ^ n 0)) :=
  NormalizedPBWParts.normalizedPosMonomial_triple k C t hij h h' n

/-- **Type `A₂`.**  For `a_ij = a_ji = -1` and the word `i, j, i`, with the root vectors `F_i`,
`F_j F_i - v_i F_i F_j`, `F_j`, the monomial `F_n` is the product of the three elements
`(-1)^m v_l^{-m (m - 1)/2} F^(m)` for `F = F_j`, `F = F_j F_i - v_i F_i F_j`, `F = F_i` and
`m = n_2`, `n_1`, `n_0`, in this order. -/
theorem normalizedNegMonomial_triple {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) (n : Fin 3 → ℕ) :
    (normalizedMonomials k C t [i, j, i] n).2 =
      (((-1) ^ n 2 * (((q k t ^ C.d i) ^ (-((n 2).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
          dividedPowerB (q k t ^ C.d i) (F k C t j) (n 2)) *
        ((((-1) ^ n 1 * (((q k t ^ C.d j) ^ (-((n 1).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
            dividedPowerB (q k t ^ C.d j)
              (F k C t j * F k C t i -
                ((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) • (F k C t i * F k C t j)) (n 1)) *
          (((-1) ^ n 0 * (((q k t ^ C.d i) ^ (-((n 0).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
            dividedPowerB (q k t ^ C.d i) (F k C t i) (n 0))) :=
  NormalizedPBWParts.normalizedNegMonomial_triple k C t hij h h' n

end Triple

section VectorRep

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : k⟦X⟧)

/-- **The order of the factors of `E_n`.**  In the vector representation of `U_h(𝔰𝔩₃)` the
monomial `E_n` of the longest word `0, 1, 0` at `n = (1, 0, 1)`, the product
`(v - v⁻¹)² E_1 E_0` in decreasing order of the positions, acts by `0`, as `e_12 e_01 = 0`; the
product `E_0 E_1` in the other order acts by `e_02`.  At `n = (0, 1, 0)` it acts by
`(v - v⁻¹) e_02`. -/
theorem map_normalizedPosMonomial_typeA2
    (ρ : UhB k (CartanDatum.typeA 2) t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧)
    (hE0 : ρ (E k (CartanDatum.typeA 2) t 0) = Matrix.single 0 1 1)
    (hE1 : ρ (E k (CartanDatum.typeA 2) t 1) = Matrix.single 1 2 1) :
    ρ ((normalizedMonomials k (CartanDatum.typeA 2) t [0, 1, 0] ![1, 0, 1]).1) = 0 ∧
      ρ ((normalizedMonomials k (CartanDatum.typeA 2) t [0, 1, 0] ![0, 1, 0]).1) =
        (((q k t : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          (Matrix.single 0 2 1 : Matrix (Fin 3) (Fin 3) k⟦X⟧) :=
  NormalizedPBWParts.map_normalizedPosMonomial_typeA2 k t ρ hE0 hE1

/-- **The order of the factors of `F_n`.**  In the vector representation of `U_h(𝔰𝔩₃)` the
monomial `F_n` of the longest word `0, 1, 0` at `n = (1, 0, 1)`, the product `F_1 F_0` in
decreasing order of the positions, acts by `e_21 e_10 = e_20`; the product `F_0 F_1` in the
other order acts by `0`.  At `n = (0, 1, 0)` it acts by `-e_20`. -/
theorem map_normalizedNegMonomial_typeA2
    (ρ : UhB k (CartanDatum.typeA 2) t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧)
    (hF0 : ρ (F k (CartanDatum.typeA 2) t 0) = Matrix.single 1 0 1)
    (hF1 : ρ (F k (CartanDatum.typeA 2) t 1) = Matrix.single 2 1 1) :
    ρ ((normalizedMonomials k (CartanDatum.typeA 2) t [0, 1, 0] ![1, 0, 1]).2) =
        Matrix.single 2 0 1 ∧
      ρ ((normalizedMonomials k (CartanDatum.typeA 2) t [0, 1, 0] ![0, 1, 0]).2) =
        -Matrix.single 2 0 1 :=
  NormalizedPBWParts.map_normalizedNegMonomial_typeA2 k t ρ hF0 hF1

end VectorRep

section Weight

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- **The degree of `E_n`.**  For the grading of `U_h(𝔤)` by the root lattice, the monomial `E_n`
has the degree `∑ r, n_r γ_r`, where `γ_r` is the root of `w` at position `r`: for every `i`,
`H_i E_n - E_n H_i = ⟨α_i^∨, ∑ r, n_r γ_r⟩ E_n`, with `⟨α_i^∨, γ⟩ = ∑_j γ_j a_ij`. -/
theorem H_mul_normalizedPosMonomial_sub (w : List I) (n : Fin w.length → ℕ) (i : I) :
    H k C t i * (normalizedMonomials k C t w n).1 - (normalizedMonomials k C t w n).1 * H k C t i =
      ((∑ r, n r • C.wordRoot w r).sum fun j m => m * C.cartan i j) •
        (normalizedMonomials k C t w n).1 :=
  NormalizedPBWParts.H_mul_normalizedPosMonomial_sub k C t w n i

/-- **The degree of `F_n`.**  The monomial `F_n` has the degree `-∑ r, n_r γ_r`: for every `i`,
`H_i F_n - F_n H_i = -⟨α_i^∨, ∑ r, n_r γ_r⟩ F_n`. -/
theorem H_mul_normalizedNegMonomial_sub (w : List I) (n : Fin w.length → ℕ) (i : I) :
    H k C t i * (normalizedMonomials k C t w n).2 - (normalizedMonomials k C t w n).2 * H k C t i =
      ((-∑ r, n r • C.wordRoot w r).sum fun j m => m * C.cartan i j) •
        (normalizedMonomials k C t w n).2 :=
  NormalizedPBWParts.H_mul_normalizedNegMonomial_sub k C t w n i

end Weight

section Source

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- **The source's own form.**  Over a field of characteristic zero, for a Cartan datum of
finite type and a parameter `t` with nonzero constant coefficient, as `t = 1/2`, there are
automorphisms `T_i` of the algebra `U_h(𝔤)` with Lusztig's values on the generators, and for
every word `w` the monomials are formed with the root vectors
`T_{w_0} ⋯ T_{w_{r-1}} (E_{w_r})`, `T_{w_0} ⋯ T_{w_{r-1}} (F_{w_r})` of the source: `E_n` is the
product in decreasing order of `r` of the
`(v_r - v_r⁻¹)^{n_r} (T_{w_0} ⋯ T_{w_{r-1}} (E_{w_r}))^{n_r}` and `F_n` that of the
`(-1)^{n_r} v_r^{-n_r (n_r - 1)/2} (T_{w_0} ⋯ T_{w_{r-1}} (F_{w_r}))^(n_r)`. -/
theorem exists_isUhBraidFamily_normalized_eq_prod (hC : C.IsFiniteType)
    (ht : constantCoeff t ≠ 0) :
    ∃ T : I → UhB k C t ≃ₐ[k⟦X⟧] UhB k C t,
      RootVectorSanity.IsUhBraidFamily k C t
          (fun i => (T i : UhB k C t →ₐ[k⟦X⟧] UhB k C t)) ∧
        ∀ (w : List I) (n : Fin w.length → ℕ),
          (normalizedMonomials k C t w n).1 =
              (List.ofFn fun r : Fin w.length =>
                ((((q k t ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
                    (((q k t ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n r) •
                  (w.take r).foldr (fun i x => T i x) (E k C t (w.get r)) ^ n r).reverse.prod ∧
            (normalizedMonomials k C t w n).2 =
              (List.ofFn fun r : Fin w.length =>
                ((-1) ^ n r *
                    (((q k t ^ C.d (w.get r)) ^ (-((n r).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
                  dividedPowerB (q k t ^ C.d (w.get r))
                    ((w.take r).foldr (fun i x => T i x) (F k C t (w.get r)))
                    (n r)).reverse.prod :=
  NormalizedPBWParts.exists_isUhBraidFamily_normalized_eq_prod k C t hC ht

end Source

section NonExamples


/-- **The normalisation of `E_n` matters.**  In rank one over `ℚ`, for every parameter, the
monomial `E_n` at `n = 1`, which is `(v - v⁻¹) E`, is not the monomial `E^(n) = E` in the divided
powers: in the vector representation `E` acts by a matrix with an entry `1`, and
`v - v⁻¹` is a multiple of `h`. -/
theorem normalizedPosMonomial_ne_posDividedMonomial (C : CartanDatum Unit) (t : ℚ⟦X⟧) :
    (normalizedMonomials ℚ C t [()] ![1]).1 ≠ posDividedMonomial ℚ C t [()] ![1] :=
  NormalizedPBWParts.normalizedPosMonomial_ne_posDividedMonomial C t

/-- **The normalisation of `F_n` matters.**  In rank one over `ℚ` the monomial `F_n` at `n = 1`,
which is `-F`, is not the monomial `F^(n) = F` in the divided powers. -/
theorem normalizedNegMonomial_ne_negDividedMonomial (C : CartanDatum Unit) (t : ℚ⟦X⟧) :
    (normalizedMonomials ℚ C t [()] ![1]).2 ≠ negDividedMonomial ℚ C t [()] ![1] :=
  NormalizedPBWParts.normalizedNegMonomial_ne_negDividedMonomial C t

end NonExamples

end NormalizedPBWSanity

end UhB

end QuantumGroup
