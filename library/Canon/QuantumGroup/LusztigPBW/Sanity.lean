/-
Tests for Lusztig's operators `T'_{i,-1}`, the root vectors of a word and the PBW monomials
of `f`.
-/
import Canon.QuantumGroup.LusztigPBW
import Canon.QuantumGroup.RootVector
import Canon.QuantumGroup.RootVector.Sanity
import Canon.QuantumGroup.PBW
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.RootVectorSample
import Canon.Lemmas.QuantumGroup.SerrePresentation
import Canon.Lemmas.QuantumGroup.LusztigSerre
import Canon.Lemmas.QuantumGroup.WeightGrading
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.LusztigRootVector
import Canon.QuantumGroup.LusztigIntegralForm.Sanity
import Canon.QuantumGroup.LusztigCanonicalBasis
import Canon.Lemmas.QuantumGroup.LusztigPBW.Orthogonal
import Canon.Lemmas.QuantumGroup.LusztigPBW.Integral
import Canon.Lemmas.QuantumGroup.LusztigPBW.BraidSubstInv
import Canon.Lemmas.QuantumGroup.LusztigPBW.BraidInverse
import Canon.Lemmas.QuantumGroup.LaurentExpansion
import Canon.Lemmas.QuantumGroup.PBW.DividedChevalley
import Canon.Lemmas.QuantumGroup.UhIntegral.DividedMonomial
import Canon.Lemmas.QuantumGroup.LusztigPBW.Opposition
import Canon.Lemmas.QuantumGroup.BraidSubstInvBraid
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.RootSystem.LongestWords
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Matrix.Mul

/-!
# Tests for the operators `T'_{i,-1}`, their root vectors and the PBW monomials of `f`

* values of `braidSubstInv` on the four kinds of symbols, written out for the Cartan integers
  `0`, `-1`, `-2` and `-3`;
* the recursion of the root vectors `rootVectorInv` along a word, and their first values;
* numerical values at sample rational matrices without relations, for the Cartan data of
  types `A₂`, `B₂`, `G₂`: these see every sign, power of `v`, order of factors and exponent;
* in the vector representation of `U_q(𝔰𝔩₃)` and in the four-dimensional representation of
  type `B₂`: the last root vector of a reduced word of the longest element is a generator, and
  `T'_{i,-1}` is inverse to the operator `T''_{i,1}` of `QuantumGroup.braidSubst`, on the `E_j`,
  the `F_j` and the `K_j`;
* the parameter: `v` is not a root of unity, so that no quantum factorial `[n]_(v_i)!` vanishes
  and the divided powers in the formulas are true quotients; cleared of its denominator, the
  value on `E_j` for `a i j = -2` has its three terms;
* the map `x ↦ x⁺` from `f` to the quantum group at `v = q⁻¹`: it sends the class of a
  noncommutative polynomial in the `θ_i` to its value at the `E_i`, it is the only algebra map
  with `θ_i ↦ E_i`, it is injective, and it sends `θ_i^(n)` to `E_i^(n)`; in finite type its
  image is the positive part, and every ordered product of divided powers of the root vectors
  of a reduced word is the image of exactly one element of `f`;
* PBW monomials of `f`: they are the classes of the polynomials whose value at the `E_i` is
  such a product; `1` is a PBW monomial of every word and the only one of the empty word; those
  of a one-letter word are the divided powers `θ_i^(n)`, taken at `q_i = q ^ d_i`: for the long
  root of type `B₂` they contain `θ² / (q² + q⁻²)` and not `θ² / (q + q⁻¹)`; in type `A₂` those
  of the word `(0, 1)` are the products `θ_0^(a) (θ_1 θ_0 - q θ_0 θ_1)^(b)`, in this order and
  not in the other;
* the reduced word `(0, 1, 0)` of the longest element in type `A₂`: its third root vector is
  the generator of index `1` (under the relations of `U`, and in `U_q(𝔰𝔩₃)`), its PBW monomials
  are the products `θ_0^(a) (θ_1 θ_0 - q θ_0 θ_1)^(b) θ_1^(c)`, and the non-zero ones of weight
  `α_0 + α_1` are `θ_0 θ_1` and `θ_1 θ_0 - q θ_0 θ_1`, so that `θ_1 θ_0` is not one of them;
* for the same word: `θ_1 θ_0 - q⁻¹ θ_0 θ_1`, with the inverse power of `q`, is not a PBW
  monomial, and neither is `0`; the third root vector is `E_1` in the vector representation of
  `U_q(𝔰𝔩₃)` as `θ_1` is a PBW monomial in `f`;
* the link with the operators `T_i = T''_{i,1}` for every word: the root vectors of
  `rootVectorInv` and the PBW monomials are the mirror images, under the anti-automorphism
  fixing the `E_j` and the `F_j` and inverting the `K_j`, of the root vectors `rootVectorE`
  and of the monomials `pbwDividedE`, which are multiplied in the reverse order;
* the PBW monomials of Habiro–Lê: their monomials `E^(n)` (`Uq.posDividedMonomial`) are the
  mirror images of the PBW monomials of `f`, for every word; in finite type and for a longest
  word the set `{E^(n)}` is the image of the PBW monomials under the anti-involution `*` of `f`
  followed by `θ_i ↦ E_i`, and each monomial `F^(m)` (`Uq.negDividedMonomial`) is, up to a sign
  and a power of `q`, the image of a PBW monomial under `*`, `θ_i ↦ E_i` and the Chevalley
  involution; for `𝔰𝔩₃` and the word `(0, 1, 0)` the sets of `f` and of Habiro–Lê differ;
* the two conventions give the same sets: for a longest word `w = (i_1, …, i_t)` in finite type,
  with opposition involution `σ`, the root vectors `T_(i_1) ⋯ T_(i_(r-1)) (E_(i_r))` of
  Garoufalidis–Lê and Habiro–Lê are the root vectors of `T'_{i,-1}` of the longest word
  `w' = (σ i_t, …, σ i_1)` at the opposite positions, and under `θ_i ↦ E_i`, with no mirror
  image, the PBW monomials of `w'` are exactly the monomials `E^(n)` of `w`, and those of `w`
  the monomials `E^(n)` of `w'`; for `𝔰𝔩₃` the words `(0, 1, 0)` and `(1, 0, 1)` correspond;
* the `h`-adic monomials of Habiro–Lê: under the change of the ground field `q⁻¹ ↦ e^{t h}` to
  `U_h(𝔤)` with fractions of `k⟦h⟧`, for a longest word in finite type, the set of the monomials
  `E^(n)` of `U_h(𝔤)` (`UhB.posDividedMonomial`) is the image of the PBW monomials under `*` and
  `θ_i ↦ E_i`, and each `F^(m)` (`UhB.negDividedMonomial`) is, up to a sign and a power of
  `e^{t h}`, the image of one under `*`, `θ_i ↦ E_i` and the Chevalley involution;
* the weight of the root vectors: in `U_q(𝔤)` the root vector at position `r` of any word is
  homogeneous of degree the root `s_{w_0} ⋯ s_{w_(r-1)} (α_{w_r})` of that position;
* in `U_q(𝔤)` of finite type, at `q` not a root of unity, the substitution `T'_{i,-1}` descends
  to an algebra automorphism: the inverse of the automorphism `T_i` with the values of
  `T''_{i,1}` on the generators, which is also its conjugate `σ T_i σ` by the anti-automorphism
  `σ` that fixes the `E_j`, the `F_j` and inverts the `K_μ`;
* the braid relation `T'_i T'_j T'_i = T'_j T'_i T'_j` in `U_q(𝔤)` for `a i j = a j i = -1` in
  rank two, and in `U_q(𝔰𝔩₃)`;
* the PBW theorem in finite type: the PBW monomials of a reduced word are pairwise orthogonal
  for Lusztig's form with square lengths in `1 + q ℤ[[q]]`, hence almost orthonormal and
  linearly independent, and those of a reduced word of the longest element are a basis of `f`;
* integrality in finite type: the PBW monomials of a reduced word lie in the integral form `A_f`,
  and those of a reduced word of the longest element are a basis of `A_f` over `ℤ[q, q⁻¹]`.
-/

namespace QuantumGroup

namespace LusztigPBWSanity

section symbols

variable {I : Type*} {k : Type*} [Field k] (v : kˣ) (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
  (C : CartanDatum I)

/-- `T'_{i,-1} (E_i) = -K_i⁻¹ F_i` on symbols. -/
theorem braidSubstInv_symbolE_self (i : I) :
    braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inl i)) =
      -(FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr i))) *
        FreeAlgebra.ι k (Sum.inr (Sum.inl i))) := by
  simp [braidSubstInv]

/-- `T'_{i,-1} (F_i) = -E_i K_i` on symbols. -/
theorem braidSubstInv_symbolF_self (i : I) :
    braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inl i))) =
      -(FreeAlgebra.ι k (Sum.inl i) * FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl i)))) := by
  simp [braidSubstInv]

/-- `T'_{i,-1} (K_j) = K_j K_i^(-a i j)` on symbols: a nonpositive Cartan integer gives a power
of the symbol of `K_i`, a positive one a power of the symbol of `K_i⁻¹`. -/
theorem braidSubstInv_symbolK (i j : I) :
    braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j)))) =
      FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))) *
        FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl i))) ^ (-C.cartan i j).toNat *
        FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr i))) ^ (C.cartan i j).toNat := by
  simp [braidSubstInv]

/-- `T'_{i,-1} (K_j⁻¹) = K_j⁻¹ K_i^(a i j)` on symbols. -/
theorem braidSubstInv_symbolKinv (i j : I) :
    braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j)))) =
      FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))) *
        FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr i))) ^ (-C.cartan i j).toNat *
        FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl i))) ^ (C.cartan i j).toNat := by
  simp [braidSubstInv]

/-- `T'_{i,-1} (K_i) = K_i K_i⁻²`, the symbol form of `K_i⁻¹`. -/
theorem braidSubstInv_symbolK_self (i : I) :
    braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl i)))) =
      FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl i))) *
        FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr i))) ^ 2 := by
  simp [braidSubstInv, C.cartan_diag]

/-- `T'_{i,-1} (K_j) = K_j K_i` when `a i j = -1`. -/
theorem braidSubstInv_symbolK_of_cartan_eq_neg_one {i j : I} (h : C.cartan i j = -1) :
    braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j)))) =
      FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))) *
        FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl i))) := by
  simp [braidSubstInv, h]

/-- `T'_{i,-1} (E_j) = E_j` when `a i j = 0`. -/
theorem braidSubstInv_symbolE_of_cartan_eq_zero {i j : I} (hij : j ≠ i) (h : C.cartan i j = 0) :
    braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inl j)) = FreeAlgebra.ι k (Sum.inl j) := by
  simp [braidSubstInv, dividedPowerB, hij, h, qFactorial]

/-- `T'_{i,-1} (F_j) = F_j` when `a i j = 0`. -/
theorem braidSubstInv_symbolF_of_cartan_eq_zero {i j : I} (hij : j ≠ i) (h : C.cartan i j = 0) :
    braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j))) =
      FreeAlgebra.ι k (Sum.inr (Sum.inl j)) := by
  simp [braidSubstInv, dividedPowerB, hij, h, qFactorial]

/-- `T'_{i,-1} (E_j) = E_j E_i - v_i⁻¹ E_i E_j` when `a i j = -1`. -/
theorem braidSubstInv_symbolE_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -1) :
    braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inl j)) =
      FreeAlgebra.ι k (Sum.inl j) * FreeAlgebra.ι k (Sum.inl i) -
        (((v ^ C.d i)⁻¹ : kˣ) : k) •
          (FreeAlgebra.ι k (Sum.inl i) * FreeAlgebra.ι k (Sum.inl j)) := by
  simp [braidSubstInv, dividedPowerB, hij, h, qFactorial, Finset.sum_range_succ, qInt,
    sub_eq_add_neg]

/-- `T'_{i,-1} (F_j) = F_i F_j - v_i F_j F_i` when `a i j = -1`. -/
theorem braidSubstInv_symbolF_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -1) :
    braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j))) =
      FreeAlgebra.ι k (Sum.inr (Sum.inl i)) * FreeAlgebra.ι k (Sum.inr (Sum.inl j)) -
        ((v ^ C.d i : kˣ) : k) •
          (FreeAlgebra.ι k (Sum.inr (Sum.inl j)) * FreeAlgebra.ι k (Sum.inr (Sum.inl i))) := by
  simp [braidSubstInv, dividedPowerB, hij, h, qFactorial, Finset.sum_range_succ, qInt,
    sub_eq_add_neg]

/-- `T'_{i,-1} (E_j) = E_j E_i^(2) - v_i⁻¹ E_i E_j E_i + v_i⁻² E_i^(2) E_j` when `a i j = -2`,
with the divided power `E_i^(2)` at `v_i = v ^ d i`. -/
theorem braidSubstInv_symbolE_of_cartan_eq_neg_two {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -2) :
    braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inl j)) =
      FreeAlgebra.ι k (Sum.inl j) * dividedPowerB (v ^ C.d i) (FreeAlgebra.ι k (Sum.inl i)) 2 -
        (((v ^ C.d i)⁻¹ : kˣ) : k) •
          (FreeAlgebra.ι k (Sum.inl i) * FreeAlgebra.ι k (Sum.inl j) *
            FreeAlgebra.ι k (Sum.inl i)) +
        (((v ^ C.d i)⁻¹ ^ 2 : kˣ) : k) •
          (dividedPowerB (v ^ C.d i) (FreeAlgebra.ι k (Sum.inl i)) 2 *
            FreeAlgebra.ι k (Sum.inl j)) := by
  have h2 : (-C.cartan i j).toNat = 2 := by rw [h]; rfl
  simp only [braidSubstInv, FreeAlgebra.lift_ι_apply, Sum.elim_inl, if_neg hij, h2]
  simp [Finset.sum_range_succ, sub_eq_add_neg]

/-- `T'_{i,-1} (F_j) = F_i^(2) F_j - v_i F_i F_j F_i + v_i² F_j F_i^(2)` when `a i j = -2`. -/
theorem braidSubstInv_symbolF_of_cartan_eq_neg_two {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -2) :
    braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j))) =
      dividedPowerB (v ^ C.d i) (FreeAlgebra.ι k (Sum.inr (Sum.inl i))) 2 *
          FreeAlgebra.ι k (Sum.inr (Sum.inl j)) -
        ((v ^ C.d i : kˣ) : k) •
          (FreeAlgebra.ι k (Sum.inr (Sum.inl i)) * FreeAlgebra.ι k (Sum.inr (Sum.inl j)) *
            FreeAlgebra.ι k (Sum.inr (Sum.inl i))) +
        (((v ^ C.d i) ^ 2 : kˣ) : k) •
          (FreeAlgebra.ι k (Sum.inr (Sum.inl j)) *
            dividedPowerB (v ^ C.d i) (FreeAlgebra.ι k (Sum.inr (Sum.inl i))) 2) := by
  have h2 : (-C.cartan i j).toNat = 2 := by rw [h]; rfl
  simp only [braidSubstInv, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, if_neg hij, h2]
  simp [Finset.sum_range_succ, sub_eq_add_neg]

/-- `T'_{i,-1} (E_j) = E_j E_i^(3) - v_i⁻¹ E_i E_j E_i^(2) + v_i⁻² E_i^(2) E_j E_i -
v_i⁻³ E_i^(3) E_j` when `a i j = -3`. -/
theorem braidSubstInv_symbolE_of_cartan_eq_neg_three {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -3) :
    braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inl j)) =
      FreeAlgebra.ι k (Sum.inl j) * dividedPowerB (v ^ C.d i) (FreeAlgebra.ι k (Sum.inl i)) 3 -
        (((v ^ C.d i)⁻¹ : kˣ) : k) •
          (FreeAlgebra.ι k (Sum.inl i) * FreeAlgebra.ι k (Sum.inl j) *
            dividedPowerB (v ^ C.d i) (FreeAlgebra.ι k (Sum.inl i)) 2) +
        (((v ^ C.d i)⁻¹ ^ 2 : kˣ) : k) •
          (dividedPowerB (v ^ C.d i) (FreeAlgebra.ι k (Sum.inl i)) 2 *
            FreeAlgebra.ι k (Sum.inl j) * FreeAlgebra.ι k (Sum.inl i)) -
        (((v ^ C.d i)⁻¹ ^ 3 : kˣ) : k) •
          (dividedPowerB (v ^ C.d i) (FreeAlgebra.ι k (Sum.inl i)) 3 *
            FreeAlgebra.ι k (Sum.inl j)) := by
  have h2 : (-C.cartan i j).toNat = 3 := by rw [h]; rfl
  have h3 : (-1 : k) ^ 3 = -1 := by norm_num
  simp only [braidSubstInv, FreeAlgebra.lift_ι_apply, Sum.elim_inl, if_neg hij, h2]
  simp [Finset.sum_range_succ, sub_eq_add_neg, h3]

/-- `T'_{i,-1} (F_j) = F_i^(3) F_j - v_i F_i^(2) F_j F_i + v_i² F_i F_j F_i^(2) -
v_i³ F_j F_i^(3)` when `a i j = -3`. -/
theorem braidSubstInv_symbolF_of_cartan_eq_neg_three {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -3) :
    braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j))) =
      dividedPowerB (v ^ C.d i) (FreeAlgebra.ι k (Sum.inr (Sum.inl i))) 3 *
          FreeAlgebra.ι k (Sum.inr (Sum.inl j)) -
        ((v ^ C.d i : kˣ) : k) •
          (dividedPowerB (v ^ C.d i) (FreeAlgebra.ι k (Sum.inr (Sum.inl i))) 2 *
            FreeAlgebra.ι k (Sum.inr (Sum.inl j)) * FreeAlgebra.ι k (Sum.inr (Sum.inl i))) +
        (((v ^ C.d i) ^ 2 : kˣ) : k) •
          (FreeAlgebra.ι k (Sum.inr (Sum.inl i)) * FreeAlgebra.ι k (Sum.inr (Sum.inl j)) *
            dividedPowerB (v ^ C.d i) (FreeAlgebra.ι k (Sum.inr (Sum.inl i))) 2) -
        (((v ^ C.d i) ^ 3 : kˣ) : k) •
          (FreeAlgebra.ι k (Sum.inr (Sum.inl j)) *
            dividedPowerB (v ^ C.d i) (FreeAlgebra.ι k (Sum.inr (Sum.inl i))) 3) := by
  have h2 : (-C.cartan i j).toNat = 3 := by rw [h]; rfl
  have h3 : (-1 : k) ^ 3 = -1 := by norm_num
  simp only [braidSubstInv, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, if_neg hij, h2]
  simp [Finset.sum_range_succ, sub_eq_add_neg, h3]

end symbols

section rootVectors

variable {I : Type*} {k : Type*} [Field k] {B : Type*} [Ring B] [Algebra k B]
  (v : kˣ) (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (C : CartanDatum I) (e f g ginv : I → B)

/-- At position `0` the root vector is the generator of the first letter. -/
theorem rootVectorInv_zero (i : I) (w : List I) :
    rootVectorInv v hv C e f g ginv (i :: w) ⟨0, Nat.succ_pos _⟩ = e i := by
  simp [rootVectorInv]

/-- Evaluating after a substitution `T'_{i,-1}` is evaluating at the substituted elements. -/
theorem lift_braidSubstInv (i : I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv))) (braidSubstInv k v hv C i x) =
      FreeAlgebra.lift k (Sum.elim
        (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inl j))))
        (Sum.elim
          (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
            (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j)))))
          (Sum.elim
            (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
              (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))))))
            (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
              (braidSubstInv k v hv C i
                (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))))))))) x := by
  rw [← AlgHom.comp_apply]
  congr 1
  apply FreeAlgebra.hom_ext
  funext s
  rcases s with j | j | j | j <;> simp

/-- The root vectors of the word `i :: w` at a position after the first letter are the root
vectors of `w` for the elements obtained from `e`, `f`, `g`, `ginv` by the substitution
`T'_{i,-1}`. -/
theorem rootVectorInv_cons (i : I) (w : List I) (r : ℕ) (hr : r < w.length) :
    rootVectorInv v hv C e f g ginv (i :: w) ⟨r + 1, Nat.succ_lt_succ hr⟩ =
      rootVectorInv v hv C
        (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inl j))))
        (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j)))))
        (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))))))
        (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))))))
        w ⟨r, hr⟩ := by
  simp only [rootVectorInv, List.take_succ_cons, List.foldr_cons, List.get_eq_getElem,
    List.getElem_cons_succ]
  exact lift_braidSubstInv v hv C e f g ginv i _

/-- For a word beginning with `i`, `j` with `a i j = -1` the second root vector is
`T'_{i,-1} (E_j) = E_j E_i - v_i⁻¹ E_i E_j`. -/
theorem rootVectorInv_one_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (w : List I) :
    rootVectorInv v hv C e f g ginv (i :: j :: w) ⟨1, by simp⟩ =
      e j * e i - (((v ^ C.d i)⁻¹ : kˣ) : k) • (e i * e j) := by
  simp [rootVectorInv, braidSubstInv, dividedPowerB, hij, h, qFactorial, Finset.sum_range_succ,
    qInt, sub_eq_add_neg]

/-- For a word beginning with `i`, `j` with `a i j = 0` the second root vector is `E_j`. -/
theorem rootVectorInv_one_of_cartan_eq_zero {i j : I} (hij : j ≠ i) (h : C.cartan i j = 0)
    (w : List I) :
    rootVectorInv v hv C e f g ginv (i :: j :: w) ⟨1, by simp⟩ = e j := by
  simp [rootVectorInv, braidSubstInv, dividedPowerB, hij, h, qFactorial]

end rootVectors

section numeric

open RootVectorSample

attribute [local simp] rootVectorInv braidSubstInv braidSubst dividedPowerB qFactorial qInt
  Finset.sum_range_succ Finset.prod_range_succ CartanDatum.typeA CartanDatum.ofSymm CartanMatrix.A
  CartanDatum.typeB2 CartanMatrix.B CartanDatum.typeG2 CartanMatrix.G₂ two matE matF matK matKinv
  pow_succ Matrix.smul_of Matrix.of_add_of

/-- The value of `T'_{0,-1} (E_0)` for the Cartan datum `B₂` at `v = 2`, at the sample
matrices. -/
theorem braidSubstInv_typeB2_0_E_0 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubstInv ℚ two two_pow_ne_one CartanDatum.typeB2 0 (FreeAlgebra.ι ℚ (Sum.inl 0))) =
        !![-1, -1; 0, -1] := by
  simp

/-- The value of `T'_{0,-1} (E_1)` for the Cartan datum `B₂` at `v = 2`, at the sample
matrices. -/
theorem braidSubstInv_typeB2_0_E_1 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubstInv ℚ two two_pow_ne_one CartanDatum.typeB2 0 (FreeAlgebra.ι ℚ (Sum.inl 1))) =
        !![-3 / 5, -1; 0, 3 / 5] := by
  simp
  norm_num

/-- The value of `T'_{0,-1} (F_0)` for the Cartan datum `B₂` at `v = 2`, at the sample
matrices. -/
theorem braidSubstInv_typeB2_0_F_0 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubstInv ℚ two two_pow_ne_one CartanDatum.typeB2 0
        (FreeAlgebra.ι ℚ (Sum.inr (Sum.inl 0)))) =
        !![-3, -1; -1, -1] := by
  simp
  norm_num

/-- The value of `T'_{0,-1} (F_1)` for the Cartan datum `B₂` at `v = 2`, at the sample
matrices. -/
theorem braidSubstInv_typeB2_0_F_1 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubstInv ℚ two two_pow_ne_one CartanDatum.typeB2 0
        (FreeAlgebra.ι ℚ (Sum.inr (Sum.inl 1)))) =
        !![-4, 4; -4, 4] := by
  simp
  norm_num

/-- The value of `T'_{0,-1} (K_1)` for the Cartan datum `B₂` at `v = 2`, at the sample
matrices. -/
theorem braidSubstInv_typeB2_0_K_1 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubstInv ℚ two two_pow_ne_one CartanDatum.typeB2 0
        (FreeAlgebra.ι ℚ (Sum.inr (Sum.inr (Sum.inl 1))))) =
        !![13, 3; 3, 1] := by
  simp
  norm_num

/-- The value of `T'_{0,-1} (K_1⁻¹)` for the Cartan datum `B₂` at `v = 2`, at the sample
matrices. -/
theorem braidSubstInv_typeB2_0_Kinv_1 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubstInv ℚ two two_pow_ne_one CartanDatum.typeB2 0
        (FreeAlgebra.ι ℚ (Sum.inr (Sum.inr (Sum.inr 1))))) =
        !![1, 1; 4, 3] := by
  simp
  norm_num

/-- The value of `T'_{1,-1} (E_0)` for the Cartan datum `B₂` at `v = 2`, at the sample
matrices. -/
theorem braidSubstInv_typeB2_1_E_0 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubstInv ℚ two two_pow_ne_one CartanDatum.typeB2 1 (FreeAlgebra.ι ℚ (Sum.inl 0))) =
        !![11 / 4, 3 / 4; 3 / 2, 1 / 4] := by
  simp
  norm_num

/-- The value of `T'_{1,-1} (F_0)` for the Cartan datum `B₂` at `v = 2`, at the sample
matrices. -/
theorem braidSubstInv_typeB2_1_F_0 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubstInv ℚ two two_pow_ne_one CartanDatum.typeB2 1
        (FreeAlgebra.ι ℚ (Sum.inr (Sum.inl 0)))) =
        !![2, -11; -1, -8] := by
  simp
  norm_num

/-- The value of `T'_{0,-1} (E_1)` for the Cartan datum `G₂` at `v = 2`, at the sample
matrices. -/
theorem braidSubstInv_typeG2_0_E_1 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubstInv ℚ two two_pow_ne_one CartanDatum.typeG2 0 (FreeAlgebra.ι ℚ (Sum.inl 1))) =
        !![-19 / 210, -1 / 2; -1 / 15, -37 / 210] := by
  simp
  norm_num

/-- The value of `T'_{0,-1} (F_1)` for the Cartan datum `G₂` at `v = 2`, at the sample
matrices. -/
theorem braidSubstInv_typeG2_0_F_1 :
    FreeAlgebra.lift ℚ (Sum.elim matE (Sum.elim matF (Sum.elim matK matKinv)))
      (braidSubstInv ℚ two two_pow_ne_one CartanDatum.typeG2 0
        (FreeAlgebra.ι ℚ (Sum.inr (Sum.inl 1)))) =
        !![-296 / 105, 76 / 21; -268 / 105, 352 / 105] := by
  simp
  norm_num

/-- The root vector at position `2` of the word `[0, 1, 0]` for the Cartan datum `A₂` at
`v = 2`, at the sample matrices. -/
theorem rootVectorInv_typeA2_010_2 :
    rootVectorInv two two_pow_ne_one (CartanDatum.typeA 2) matE matF matK matKinv
      [0, 1, 0] ⟨2, by decide⟩ =
      !![-3 / 4, -3; -1 / 2, -3 / 4] := by
  simp
  norm_num

/-- The root vector at position `2` of the word `[0, 1, 0]` for the Cartan datum `B₂` at
`v = 2`, at the sample matrices. -/
theorem rootVectorInv_typeB2_010_2 :
    rootVectorInv two two_pow_ne_one CartanDatum.typeB2 matE matF matK matKinv
      [0, 1, 0] ⟨2, by decide⟩ =
      !![9 / 20, 0; 0, -9 / 20] := by
  simp
  norm_num

/-- The root vector at position `2` of the word `[1, 0, 1]` for the Cartan datum `B₂` at
`v = 2`, at the sample matrices. -/
theorem rootVectorInv_typeB2_101_2 :
    rootVectorInv two two_pow_ne_one CartanDatum.typeB2 matE matF matK matKinv
      [1, 0, 1] ⟨2, by decide⟩ =
      !![195 / 32, -603 / 160; -511 / 40, -195 / 32] := by
  simp
  norm_num

/-- The root vector at position `1` of the word `[0, 1]` for the Cartan datum `G₂` at `v = 2`,
at the sample matrices. -/
theorem rootVectorInv_typeG2_01_1 :
    rootVectorInv two two_pow_ne_one CartanDatum.typeG2 matE matF matK matKinv
      [0, 1] ⟨1, by decide⟩ =
      !![-19 / 210, -1 / 2; -1 / 15, -37 / 210] := by
  simp
  norm_num

end numeric

section representations

open RootVectorSample

attribute [local simp] rootVectorInv braidSubstInv braidSubst dividedPowerB qFactorial qInt
  Finset.sum_range_succ Finset.prod_range_succ CartanDatum.typeA CartanDatum.ofSymm CartanMatrix.A
  CartanDatum.typeB2 CartanMatrix.B two vecE vecF vecK vecKinv spinE spinF spinK spinKinv
  pow_succ Matrix.smul_of Matrix.of_add_of

/-- In the vector representation of `U_q(𝔰𝔩₃)` at `q = 2`, the root vector of the word
`[0, 1, 0]` at position `1` is a multiple of the matrix unit that raises the third basis vector
to the first: the root vector of the root `α_0 + α_1`. -/
theorem rootVectorInv_vec_010_1 :
    rootVectorInv two two_pow_ne_one (CartanDatum.typeA 2) vecE vecF vecK vecKinv
      [0, 1, 0] ⟨1, by decide⟩ =
      !![0, 0, -1 / 2; 0, 0, 0; 0, 0, 0] := by
  simp
  norm_num
  ext i
  fin_cases i <;> rfl

/-- In the vector representation of `U_q(𝔰𝔩₃)` at `q = 2`, the root vector of the word
`[0, 1, 0]` at position `2`, whose root is the simple root `α_1`, is the generator `E_1`. -/
theorem rootVectorInv_vec_010_2 :
    rootVectorInv two two_pow_ne_one (CartanDatum.typeA 2) vecE vecF vecK vecKinv
      [0, 1, 0] ⟨2, by decide⟩ =
      vecE 1 := by
  simp
  ext i
  fin_cases i <;> rfl

/-- For the other reduced word `[1, 0, 1]` the root vector of `α_0 + α_1` is a different
multiple of the same matrix unit: root vectors depend on the reduced word. -/
theorem rootVectorInv_vec_101_1 :
    rootVectorInv two two_pow_ne_one (CartanDatum.typeA 2) vecE vecF vecK vecKinv
      [1, 0, 1] ⟨1, by decide⟩ =
      !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
  simp
  ext i
  fin_cases i <;> rfl

/-- In the four-dimensional representation of type `B₂` at `q = 2`, the last root vector of the
reduced word `[1, 0, 1, 0]` of the longest element, whose root is the simple root `α_0`, is the
generator `E_0`. -/
theorem rootVectorInv_spin_1010_3 :
    rootVectorInv two two_pow_ne_one CartanDatum.typeB2 spinE spinF spinK spinKinv
      [1, 0, 1, 0] ⟨3, by decide⟩ =
      spinE 0 := by
  simp
  norm_num
  ext i
  fin_cases i <;> rfl

/-- In the vector representation of `U_q(𝔰𝔩₃)` at `q = 2` the operator `T''_{i,1}` of
`braidSubst` undoes `T'_{i,-1}` on the `E_j`. -/
theorem braidSubst_braidSubstInv_vec_E (i j : Fin 2) :
    FreeAlgebra.lift ℚ (Sum.elim vecE (Sum.elim vecF (Sum.elim vecK vecKinv)))
      (braidSubst ℚ two (CartanDatum.typeA 2) i
        (braidSubstInv ℚ two two_pow_ne_one (CartanDatum.typeA 2) i
          (FreeAlgebra.ι ℚ (Sum.inl j)))) =
      vecE j := by
  fin_cases i <;> fin_cases j <;> simp <;> ext a <;> fin_cases a <;> rfl

/-- In the vector representation of `U_q(𝔰𝔩₃)` at `q = 2` the operator `T''_{i,1}` undoes
`T'_{i,-1}` on the `F_j`. -/
theorem braidSubst_braidSubstInv_vec_F (i j : Fin 2) :
    FreeAlgebra.lift ℚ (Sum.elim vecE (Sum.elim vecF (Sum.elim vecK vecKinv)))
      (braidSubst ℚ two (CartanDatum.typeA 2) i
        (braidSubstInv ℚ two two_pow_ne_one (CartanDatum.typeA 2) i
          (FreeAlgebra.ι ℚ (Sum.inr (Sum.inl j))))) =
      vecF j := by
  fin_cases i <;> fin_cases j <;> simp <;> ext a <;> fin_cases a <;> rfl

/-- In the vector representation of `U_q(𝔰𝔩₃)` at `q = 2` the operator `T''_{i,1}` undoes
`T'_{i,-1}` on the `K_j`. -/
theorem braidSubst_braidSubstInv_vec_K (i j : Fin 2) :
    FreeAlgebra.lift ℚ (Sum.elim vecE (Sum.elim vecF (Sum.elim vecK vecKinv)))
      (braidSubst ℚ two (CartanDatum.typeA 2) i
        (braidSubstInv ℚ two two_pow_ne_one (CartanDatum.typeA 2) i
          (FreeAlgebra.ι ℚ (Sum.inr (Sum.inr (Sum.inl j)))))) =
      vecK j := by
  fin_cases i <;> fin_cases j <;> simp

/-- In the vector representation of `U_q(𝔰𝔩₃)` at `q = 2` the operator `T'_{i,-1}` undoes
`T''_{i,1}` on the `E_j`: the two substitutions are inverse to each other in both orders. -/
theorem braidSubstInv_braidSubst_vec_E (i j : Fin 2) :
    FreeAlgebra.lift ℚ (Sum.elim vecE (Sum.elim vecF (Sum.elim vecK vecKinv)))
      (braidSubstInv ℚ two two_pow_ne_one (CartanDatum.typeA 2) i
        (braidSubst ℚ two (CartanDatum.typeA 2) i (FreeAlgebra.ι ℚ (Sum.inl j)))) =
      vecE j := by
  fin_cases i <;> fin_cases j <;> simp <;> ext a <;> fin_cases a <;> rfl

/-- In the four-dimensional representation of type `B₂` at `q = 2` the operator `T''_{i,1}`
undoes `T'_{i,-1}` on the `E_j`. -/
theorem braidSubst_braidSubstInv_spin_E (i j : Fin 2) :
    FreeAlgebra.lift ℚ (Sum.elim spinE (Sum.elim spinF (Sum.elim spinK spinKinv)))
      (braidSubst ℚ two CartanDatum.typeB2 i
        (braidSubstInv ℚ two two_pow_ne_one CartanDatum.typeB2 i (FreeAlgebra.ι ℚ (Sum.inl j)))) =
      spinE j := by
  fin_cases i <;> fin_cases j <;> simp <;> (try norm_num) <;> ext a <;> fin_cases a <;> rfl

/-- In the four-dimensional representation of type `B₂` at `q = 2` the operator `T''_{i,1}`
undoes `T'_{i,-1}` on the `F_j`; for `i = 0` and `j = 1` the Cartan integer is `-2`. -/
theorem braidSubst_braidSubstInv_spin_F (i j : Fin 2) :
    FreeAlgebra.lift ℚ (Sum.elim spinE (Sum.elim spinF (Sum.elim spinK spinKinv)))
      (braidSubst ℚ two CartanDatum.typeB2 i
        (braidSubstInv ℚ two two_pow_ne_one CartanDatum.typeB2 i
          (FreeAlgebra.ι ℚ (Sum.inr (Sum.inl j))))) =
      spinF j := by
  fin_cases i <;> fin_cases j <;> simp <;> (try norm_num) <;> ext a <;> fin_cases a <;> rfl

/-- In the four-dimensional representation of type `B₂` at `q = 2` the operator `T''_{i,1}`
undoes `T'_{i,-1}` on the `K_j`. -/
theorem braidSubst_braidSubstInv_spin_K (i j : Fin 2) :
    FreeAlgebra.lift ℚ (Sum.elim spinE (Sum.elim spinF (Sum.elim spinK spinKinv)))
      (braidSubst ℚ two CartanDatum.typeB2 i
        (braidSubstInv ℚ two two_pow_ne_one CartanDatum.typeB2 i
          (FreeAlgebra.ι ℚ (Sum.inr (Sum.inr (Sum.inl j)))))) =
      spinK j := by
  fin_cases i <;> fin_cases j <;> simp
  norm_num

/-- In the four-dimensional representation of type `B₂` at `q = 2` the operator `T'_{i,-1}`
undoes `T''_{i,1}` on the `E_j`: the two substitutions are inverse to each other in both
orders. -/
theorem braidSubstInv_braidSubst_spin_E (i j : Fin 2) :
    FreeAlgebra.lift ℚ (Sum.elim spinE (Sum.elim spinF (Sum.elim spinK spinKinv)))
      (braidSubstInv ℚ two two_pow_ne_one CartanDatum.typeB2 i
        (braidSubst ℚ two CartanDatum.typeB2 i (FreeAlgebra.ι ℚ (Sum.inl j)))) =
      spinE j := by
  fin_cases i <;> fin_cases j <;> simp <;> (try norm_num) <;> ext a <;> fin_cases a <;> rfl

/-- In the four-dimensional representation of type `B₂` at `q = 2` the operator `T'_{i,-1}`
undoes `T''_{i,1}` on the `F_j`. -/
theorem braidSubstInv_braidSubst_spin_F (i j : Fin 2) :
    FreeAlgebra.lift ℚ (Sum.elim spinE (Sum.elim spinF (Sum.elim spinK spinKinv)))
      (braidSubstInv ℚ two two_pow_ne_one CartanDatum.typeB2 i
        (braidSubst ℚ two CartanDatum.typeB2 i (FreeAlgebra.ι ℚ (Sum.inr (Sum.inl j))))) =
      spinF j := by
  fin_cases i <;> fin_cases j <;> simp <;> (try norm_num) <;> ext a <;> fin_cases a <;> rfl

end representations

section regime

variable {I : Type*} {k : Type*} [Field k] (v : kˣ) (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
  (C : CartanDatum I)

include hv

/-- The parameters `v_i = v ^ d i` of the operators are not roots of unity either. -/
theorem pow_d_pow_ne_one (i : I) (n : ℕ) (hn : n ≠ 0) : (v ^ C.d i) ^ n ≠ 1 := by
  rw [← pow_mul]
  exact hv _ (Nat.mul_ne_zero (C.d_pos i).ne' hn)

/-- At the parameters of `braidSubstInv` no quantum factorial `[n]_(v_i)!` vanishes. -/
theorem qFactorial_pow_d_ne_zero (i : I) (n : ℕ) : qFactorial (v ^ C.d i) n ≠ 0 :=
  KBinomial.qFactorial_ne_zero (pow_d_pow_ne_one v hv C i) n

/-- At the parameters of `braidSubstInv` the divided powers `x^(n)` of its formulas are true
quotients: `x^(n)` is the only `y` with `[n]_(v_i)! y = x ^ n`. -/
theorem eq_dividedPower_pow_d_iff {A : Type*} [Ring A] [Algebra k A] (i : I) (x y : A) (n : ℕ) :
    y = dividedPowerB (v ^ C.d i) x n ↔ qFactorial (v ^ C.d i) n • y = x ^ n := by
  constructor
  · rintro rfl
    exact qFactorial_smul_dividedPower _ _ (qFactorial_pow_d_ne_zero v hv C i n)
  · intro h
    rw [dividedPower_eq_inv_smul, ← h, smul_smul,
      inv_mul_cancel₀ (qFactorial_pow_d_ne_zero v hv C i n), one_smul]

/-- `T'_{i,-1} (E_j)` without denominators, when `a i j = -2`: multiplied by `[2]_(v_i)` it is
`E_j E_i² - v_i⁻¹ [2]_(v_i) E_i E_j E_i + v_i⁻² E_i² E_j`, with all three terms present. -/
theorem qInt_two_smul_braidSubstInv_symbolE_of_cartan_eq_neg_two {i j : I} (hij : j ≠ i)
    (h : C.cartan i j = -2) :
    (((v ^ C.d i : kˣ) : k) + ((v ^ C.d i)⁻¹ : kˣ)) •
        braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inl j)) =
      FreeAlgebra.ι k (Sum.inl j) * FreeAlgebra.ι k (Sum.inl i) ^ 2 -
        ((((v ^ C.d i : kˣ) : k) + ((v ^ C.d i)⁻¹ : kˣ)) * (((v ^ C.d i)⁻¹ : kˣ) : k)) •
          (FreeAlgebra.ι k (Sum.inl i) * FreeAlgebra.ι k (Sum.inl j) *
            FreeAlgebra.ι k (Sum.inl i)) +
        (((v ^ C.d i)⁻¹ ^ 2 : kˣ) : k) •
          (FreeAlgebra.ι k (Sum.inl i) ^ 2 * FreeAlgebra.ι k (Sum.inl j)) := by
  have h2 := (eq_dividedPower_pow_d_iff v hv C i (FreeAlgebra.ι k (Sum.inl i))
    (dividedPowerB (v ^ C.d i) (FreeAlgebra.ι k (Sum.inl i) :
      FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) 2) 2).mp rfl
  rw [qFactorial_two] at h2
  have h3 : (((v ^ C.d i : kˣ) : k) + ((v ^ C.d i)⁻¹ : kˣ)) •
      (dividedPowerB (v ^ C.d i) (FreeAlgebra.ι k (Sum.inl i)) 2 *
        (FreeAlgebra.ι k (Sum.inl j) : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I))) =
      FreeAlgebra.ι k (Sum.inl i) ^ 2 * FreeAlgebra.ι k (Sum.inl j) := by
    rw [← smul_mul_assoc, h2]
  have h4 : (((v ^ C.d i : kˣ) : k) + ((v ^ C.d i)⁻¹ : kˣ)) •
      ((FreeAlgebra.ι k (Sum.inl j) : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) *
        dividedPowerB (v ^ C.d i) (FreeAlgebra.ι k (Sum.inl i)) 2) =
      FreeAlgebra.ι k (Sum.inl j) * FreeAlgebra.ι k (Sum.inl i) ^ 2 := by
    rw [← mul_smul_comm, h2]
  rw [braidSubstInv_symbolE_of_cartan_eq_neg_two v hv C hij h, smul_add, smul_sub, smul_smul, h4,
    smul_comm, h3]

end regime

section pbw

variable {I : Type*} (C : CartanDatum I)

open LusztigAlgebraB

/-- A noncommutative polynomial in the `θ_i` is determined, as an element of `f`, by its value
at the `E_i` in the quantum group at `v = q⁻¹`: the kernel of `θ_i ↦ E_i` is generated by the
quantum Serre relations, which hold in `f`. -/
theorem mk_eq_of_lift_E_eq {a b : FreeAlgebra (RatFunc ℚ) I}
    (h : FreeAlgebra.lift (RatFunc ℚ)
        (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ (RootDatum.rootLattice C)) a =
      FreeAlgebra.lift (RatFunc ℚ)
        (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ (RootDatum.rootLattice C)) b) :
    mk C a = mk C b := by
  have h0 : FreeAlgebra.lift (RatFunc ℚ)
      (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ (RootDatum.rootLattice C))
      (a - b) = 0 := by
    rw [map_sub, h, sub_self]
  rw [Uq.lift_E_eq_zero_iff] at h0
  have hrel : ∀ ⦃x y : FreeAlgebra (RatFunc ℚ) I⦄,
      Uq.SerreRel (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ C x y →
        mk C x = mk C y := by
    rintro x y ⟨i, j, hij, rfl, rfl⟩
    rw [map_qSerre, map_zero, ← qSerre_theta C hij, inv_pow]
    simp only [qSerre, qBinomial_inv]
    rfl
  have h1 := congrArg (RingQuot.liftAlgHom (RatFunc ℚ) ⟨mk C, hrel⟩) h0
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, map_zero, map_sub, sub_eq_zero] at h1
  exact h1

/-- The map `x ↦ x⁺` sends the class of a noncommutative polynomial in the `θ_i` to the value
of the polynomial at the `E_i`, in the quantum group at `v = q⁻¹`. -/
theorem toUqPos_mk (a : FreeAlgebra (RatFunc ℚ) I) :
    toUqPos C (mk C a) =
      FreeAlgebra.lift (RatFunc ℚ)
        (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ (RootDatum.rootLattice C)) a :=
  rfl

/-- The map `x ↦ x⁺` sends `θ_i` to `E_i`. -/
theorem toUqPos_theta (i : I) :
    toUqPos C (theta C i) =
      Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ (RootDatum.rootLattice C) i := by
  rw [theta, toUqPos_mk, FreeAlgebra.lift_ι_apply]

/-- The map `x ↦ x⁺` is the only algebra map from `f` to the quantum group at `v = q⁻¹` that
sends every `θ_i` to `E_i`: nothing is chosen. -/
theorem eq_toUqPos_of_forall_theta
    (φ : LusztigAlgebraB C →ₐ[RatFunc ℚ]
      Uq (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ (RootDatum.rootLattice C))
    (h : ∀ i, φ (theta C i) =
      Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ (RootDatum.rootLattice C) i) :
    φ = toUqPos C := by
  have h1 : φ.comp (mk C) = (toUqPos C).comp (mk C) :=
    FreeAlgebra.hom_ext (funext fun i => (h i).trans (toUqPos_theta C i).symm)
  refine AlgHom.ext fun x => ?_
  obtain ⟨a, rfl⟩ := mk_surjective (C := C) x
  exact DFunLike.congr_fun h1 a

/-- The map `x ↦ x⁺` is injective, for every Cartan datum: the elements of the free algebra
that vanish at the `E_i` lie in the radical of Lusztig's form.  So an element of the quantum
group is the image of at most one element of `f`. -/
theorem toUqPos_injective : Function.Injective (toUqPos C) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := mk_surjective (C := C) x
  exact (mk_eq_zero_iff_lift_E_eq_zero C a).mpr hx

/-- The map `x ↦ x⁺` sends the divided power `θ_i^(n)`, taken at `q_i = q ^ d_i`, to the
divided power `E_i^(n)`, taken at `v_i = v ^ d_i` with `v = q⁻¹`: the quantum factorials at
`q_i` and at `q_i⁻¹` are equal. -/
theorem toUqPos_dividedPower_theta (i : I) (n : ℕ) :
    toUqPos C (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) n) =
      dividedPowerB ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ ^ C.d i)
        (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ (RootDatum.rootLattice C) i)
        n := by
  rw [map_dividedPower, toUqPos_theta, inv_pow, dividedPower_inv]

/-- Membership in `pbwMonomials` through representatives: an element of `f` is a PBW monomial
of `w` exactly when it is the class of a noncommutative polynomial in the `θ_i` whose value at
the `E_i`, in the quantum group at `v = q⁻¹`, is an ordered product of divided powers of the
root vectors of `w`. -/
theorem mem_pbwMonomials_iff_exists_mk (w : List I) (x : LusztigAlgebraB C) :
    x ∈ pbwMonomials C w ↔
      ∃ (a : FreeAlgebra (RatFunc ℚ) I) (c : Fin w.length → ℕ), x = mk C a ∧
        FreeAlgebra.lift (RatFunc ℚ)
            (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice C)) a =
          (List.ofFn fun r : Fin w.length =>
            dividedPowerB
              ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ ^ C.d (w.get r))
              (rootVectorInv (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
                inv_mk0_X_pow_ne_one C
                (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
                  (RootDatum.rootLattice C))
                (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
                  (RootDatum.rootLattice C))
                (fun i => Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
                  (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))
                (fun i => Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
                  (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) w r)
              (c r)).prod := by
  constructor
  · rintro ⟨c, h⟩
    obtain ⟨a, rfl⟩ := mk_surjective (C := C) x
    exact ⟨a, c, rfl, h⟩
  · rintro ⟨a, c, rfl, h⟩
    exact ⟨c, h⟩

/-- `1` is a PBW monomial of every word: all exponents are zero. -/
theorem one_mem_pbwMonomials (w : List I) : (1 : LusztigAlgebraB C) ∈ pbwMonomials C w := by
  refine ⟨fun _ => 0, ?_⟩
  simp [dividedPower_zero]

/-- The only PBW monomial of the empty word is `1`. -/
theorem pbwMonomials_nil : pbwMonomials C ([] : List I) = {1} := by
  ext x
  constructor
  · rintro ⟨c, h⟩
    refine toUqPos_injective C ?_
    rw [h, map_one]
    simp
  · rintro rfl
    exact one_mem_pbwMonomials C []

/-- The PBW monomials of a one-letter word are the divided powers `θ_i^(n)`. -/
theorem pbwMonomials_singleton (i : I) :
    pbwMonomials C [i] = Set.range fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) n := by
  ext x
  constructor
  · rintro ⟨c, h⟩
    refine ⟨c ⟨0, by simp⟩, toUqPos_injective C ?_⟩
    rw [toUqPos_dividedPower_theta, h]
    simp [rootVectorInv]
  · rintro ⟨n, rfl⟩
    refine ⟨fun _ => n, ?_⟩
    rw [toUqPos_dividedPower_theta]
    simp [rootVectorInv]

/-- A generator `θ_j` with `j ≠ i` is not a PBW monomial of the one-letter word `i`. -/
theorem theta_not_mem_pbwMonomials_singleton {i j : I} (h : j ≠ i) :
    theta C j ∉ pbwMonomials C [i] := by
  classical
  rw [pbwMonomials_singleton]
  rintro ⟨n, hn⟩
  have h1 := congrArg (der C j) hn
  simp [dividedPowerB, der_theta_pow_of_ne C (Ne.symm h), der_theta] at h1

/-- In type `B₂` the PBW monomials of the one-letter word of the long root, for which `d = 2`,
are its divided powers at `q²`: the element `θ₂² / (q² + q⁻²)` is one of them. -/
theorem typeB2_theta_long_sq_div_mem_pbwMonomials :
    ((RatFunc.X : RatFunc ℚ) ^ 2 + RatFunc.X⁻¹ ^ 2)⁻¹ • theta CartanDatum.typeB2 1 ^ 2 ∈
      pbwMonomials CartanDatum.typeB2 [1] := by
  rw [pbwMonomials_singleton, ← LusztigIntegralFormSanity.typeB2_dividedPower_two_long]
  exact ⟨2, rfl⟩

/-- In type `B₂` the element `θ₂² / (q + q⁻¹)`, the second divided power of the long root taken
at `q` instead of `q²`, is not a PBW monomial of the one-letter word of the long root: it does
not lie in `A_f`. -/
theorem typeB2_theta_long_sq_div_not_mem_pbwMonomials :
    ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹)⁻¹ • theta CartanDatum.typeB2 1 ^ 2 ∉
      pbwMonomials CartanDatum.typeB2 [1] := by
  rw [pbwMonomials_singleton]
  rintro ⟨n, hn⟩
  refine LusztigIntegralFormSanity.typeB2_theta_long_sq_div_not_mem ?_
  rw [← hn]
  exact LusztigIntegralFormSanity.dividedPower_theta_mem _ 1 n

end pbw

section typeA2

open LusztigAlgebraB

/-- The element `θ_1 θ_0 - q θ_0 θ_1` of `f` in type `A₂`: the root vector of `α_0 + α_1` for
the words beginning with `0, 1`. -/
noncomputable def rootVec : LusztigAlgebraB (CartanDatum.typeA 2) :=
  theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 -
    (RatFunc.X : RatFunc ℚ) • (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1)

/-- In type `A₂` the pairing of the two simple roots is `-1`. -/
theorem typeA_two_pairing (i j : Fin 2) (h : i ≠ j) : (CartanDatum.typeA 2).pairing i j = -1 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

/-- The quantum Serre relation of type `A₂` in `f`:
`θ_0² θ_1 - (q + q⁻¹) θ_0 θ_1 θ_0 + θ_1 θ_0² = 0`. -/
theorem typeA_two_serre :
    theta (CartanDatum.typeA 2) 0 ^ 2 * theta (CartanDatum.typeA 2) 1 -
      ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) •
        (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
          theta (CartanDatum.typeA 2) 0) +
      theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 ^ 2 = 0 := by
  have h := qSerre_theta (CartanDatum.typeA 2) (i := 0) (j := 1) (by decide)
  have hn : (CartanDatum.typeA 2).serreExp 0 1 = 2 := by decide
  have hd : (CartanDatum.typeA 2).d 0 = 1 := rfl
  rw [hn, hd, pow_one] at h
  have h2 : (2 : ℤ).sign = 1 := rfl
  rw [← h]
  simp [qSerre, Finset.sum_range_succ, qBinomial_one_right, qBinomial_self, qInt, h2,
    sub_eq_add_neg]
  rw [← neg_smul]
  congr 1
  ring

/-- The root vector `θ_1 θ_0 - q θ_0 θ_1` has weight `α_0 + α_1`. -/
theorem rootVec_mem_weightSpace :
    rootVec ∈ LusztigAlgebraB.weightSpace (CartanDatum.typeA 2)
      (Finsupp.single 0 1 + Finsupp.single 1 1) := by
  refine sub_mem ?_ (Submodule.smul_mem _ _ ?_)
  · rw [add_comm]
    exact mul_mem_weightSpace _ (theta_mem_weightSpace _ 1) (theta_mem_weightSpace _ 0)
  · exact mul_mem_weightSpace _ (theta_mem_weightSpace _ 0) (theta_mem_weightSpace _ 1)

/-- The root vector `q`-commutes with `θ_0`:
`θ_0 (θ_1 θ_0 - q θ_0 θ_1) = q (θ_1 θ_0 - q θ_0 θ_1) θ_0`. -/
theorem theta_mul_rootVec :
    theta (CartanDatum.typeA 2) 0 * rootVec =
      (RatFunc.X : RatFunc ℚ) • (rootVec * theta (CartanDatum.typeA 2) 0) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hc : theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 ^ 2 =
      ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) •
        (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
          theta (CartanDatum.typeA 2) 0) -
      theta (CartanDatum.typeA 2) 0 ^ 2 * theta (CartanDatum.typeA 2) 1 := by
    rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← typeA_two_serre]
    abel
  have e1 : theta (CartanDatum.typeA 2) 0 * rootVec =
      theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
          theta (CartanDatum.typeA 2) 0 -
        (RatFunc.X : RatFunc ℚ) •
          (theta (CartanDatum.typeA 2) 0 ^ 2 * theta (CartanDatum.typeA 2) 1) := by
    rw [rootVec, mul_sub, mul_smul_comm, ← mul_assoc, ← mul_assoc, ← pow_two]
  have e2 : rootVec * theta (CartanDatum.typeA 2) 0 =
      theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 ^ 2 -
        (RatFunc.X : RatFunc ℚ) •
          (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
            theta (CartanDatum.typeA 2) 0) := by
    rw [rootVec, sub_mul, smul_mul_assoc, mul_assoc, ← pow_two]
  have hx : (RatFunc.X : RatFunc ℚ) * (RatFunc.X + RatFunc.X⁻¹) = RatFunc.X * RatFunc.X + 1 := by
    rw [mul_add, mul_inv_cancel₀ hX]
  rw [e1, e2, hc, smul_sub, smul_sub, smul_smul, smul_smul, hx, add_smul, one_smul]
  abel

/-- `(θ_1 θ_0 - q θ_0 θ_1) θ_0` is not zero in `f`. -/
theorem rootVec_mul_theta_ne_zero : rootVec * theta (CartanDatum.typeA 2) 0 ≠ 0 := by
  classical
  intro h
  have h1 := congrArg (der (CartanDatum.typeA 2) 1) h
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  simp only [rootVec, sub_mul, smul_mul_assoc, mul_assoc, map_sub, map_smul, der_theta_mul,
    der_theta, if_true, h01, if_false, mul_zero, smul_zero, add_zero, zero_add, map_zero,
    typeA_two_pairing 1 0 (by decide), neg_neg, zpow_one, smul_smul] at h1
  have h2 : ((1 : RatFunc ℚ) - RatFunc.X * RatFunc.X) •
      (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 0) = 0 := by
    rw [sub_smul, one_smul]
    exact h1
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact ratFunc_X_pow_ne_one (n := 2) two_ne_zero
      (by rw [pow_two]; exact (sub_eq_zero.mp h3).symm)
  · exact theta_pow_ne_zero (CartanDatum.typeA 2) 0 2 (by rw [pow_two]; exact h3)

/-- The product of a list of two elements given by a function on `Fin n` with `n = 2`. -/
theorem prod_ofFn_two {M : Type*} [Monoid M] {n : ℕ} (hn : n = 2) (F : Fin n → M) :
    (List.ofFn F).prod = F ⟨0, by omega⟩ * F ⟨1, by omega⟩ := by
  subst hn
  simp [List.ofFn_succ]

/-- The PBW monomials of the word `(0, 1)` in type `A₂` are the products
`θ_0^(a) (θ_1 θ_0 - q θ_0 θ_1)^(b)`. -/
theorem mem_pbwMonomials_zero_one (x : LusztigAlgebraB (CartanDatum.typeA 2)) :
    x ∈ pbwMonomials (CartanDatum.typeA 2) [0, 1] ↔
      ∃ a b : ℕ, x =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (theta (CartanDatum.typeA 2) 0) a *
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) rootVec b := by
  have hd : ∀ i, (CartanDatum.typeA 2).d i = 1 := fun _ => rfl
  have hc : (CartanDatum.typeA 2).cartan 0 1 = -1 := by decide
  have key : ∀ m n : ℕ,
      dividedPowerB ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ ^
            (CartanDatum.typeA 2).d 0)
          (rootVectorInv (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
            LusztigAlgebraB.inv_mk0_X_pow_ne_one (CartanDatum.typeA 2)
            (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2)))
            (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2)))
            (fun i => Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2))
              ((RootDatum.rootLattice (CartanDatum.typeA 2)).root i))
            (fun i => Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2))
              (-(RootDatum.rootLattice (CartanDatum.typeA 2)).root i)) [0, 1] ⟨0, by decide⟩) m *
        dividedPowerB ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ ^
            (CartanDatum.typeA 2).d 1)
          (rootVectorInv (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
            LusztigAlgebraB.inv_mk0_X_pow_ne_one (CartanDatum.typeA 2)
            (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2)))
            (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2)))
            (fun i => Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2))
              ((RootDatum.rootLattice (CartanDatum.typeA 2)).root i))
            (fun i => Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2))
              (-(RootDatum.rootLattice (CartanDatum.typeA 2)).root i)) [0, 1] ⟨1, by decide⟩) n =
      FreeAlgebra.lift (RatFunc ℚ)
        (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice (CartanDatum.typeA 2)))
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
            (FreeAlgebra.ι (RatFunc ℚ) 0) m *
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
            (FreeAlgebra.ι (RatFunc ℚ) 1 * FreeAlgebra.ι (RatFunc ℚ) 0 -
              (RatFunc.X : RatFunc ℚ) • (FreeAlgebra.ι (RatFunc ℚ) 0 * FreeAlgebra.ι (RatFunc ℚ) 1))
            n) := by
    intro m n
    rw [rootVectorInv_zero, rootVectorInv_one_of_cartan_eq_neg_one _ _ _ _ _ _ _ (by decide) hc,
      hd, hd, pow_one, map_mul, map_dividedPower, map_dividedPower, map_sub, map_smul, map_mul,
      map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    simp
  have mkval : ∀ m n : ℕ, mk (CartanDatum.typeA 2)
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
            (FreeAlgebra.ι (RatFunc ℚ) 0) m *
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
            (FreeAlgebra.ι (RatFunc ℚ) 1 * FreeAlgebra.ι (RatFunc ℚ) 0 -
              (RatFunc.X : RatFunc ℚ) • (FreeAlgebra.ι (RatFunc ℚ) 0 * FreeAlgebra.ι (RatFunc ℚ) 1))
            n) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (theta (CartanDatum.typeA 2) 0) m *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) rootVec n := by
    intro m n
    rw [map_mul, map_dividedPower, map_dividedPower, dividedPower_inv, dividedPower_inv, map_sub,
      map_smul, map_mul, map_mul]
    rfl
  rw [mem_pbwMonomials_iff_exists_mk]
  constructor
  · rintro ⟨a, c, rfl, h⟩
    rw [prod_ofFn_two (n := ([0, 1] : List (Fin 2)).length) rfl] at h
    refine ⟨c ⟨0, by decide⟩, c ⟨1, by decide⟩, ?_⟩
    rw [← mkval]
    exact mk_eq_of_lift_E_eq _ (h.trans (key _ _))
  · rintro ⟨m, n, rfl⟩
    refine ⟨_, fun r => if (r : ℕ) = 0 then m else n, (mkval m n).symm, ?_⟩
    rw [prod_ofFn_two (n := ([0, 1] : List (Fin 2)).length) rfl]
    exact (key m n).symm

/-- Powers multiply weights: `x ∈ f_ν` gives `xⁿ ∈ f_(n ν)`. -/
theorem pow_mem_weightSpace {I : Type*} (C : CartanDatum I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) (n : ℕ) :
    x ^ n ∈ LusztigAlgebraB.weightSpace C (n • ν) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul]
    exact one_mem_weightSpace C
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact mul_mem_weightSpace C ih hx

/-- The PBW monomial `θ_0^(a) (θ_1 θ_0 - q θ_0 θ_1)^(b)` has weight `(a + b) α_0 + b α_1`. -/
theorem pbw_zero_one_mem_weightSpace (a b : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (theta (CartanDatum.typeA 2) 0) a *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) rootVec b ∈
      LusztigAlgebraB.weightSpace (CartanDatum.typeA 2)
        (a • Finsupp.single 0 1 + b • (Finsupp.single 0 1 + Finsupp.single 1 1)) :=
  mul_mem_weightSpace _
    (Submodule.smul_mem _ _ (pow_mem_weightSpace _ (theta_mem_weightSpace _ 0) a))
    (Submodule.smul_mem _ _ (pow_mem_weightSpace _ rootVec_mem_weightSpace b))

/-- `θ_0` is a PBW monomial of the word `(0, 1)` in type `A₂`. -/
theorem theta_zero_mem_pbwMonomials :
    theta (CartanDatum.typeA 2) 0 ∈ pbwMonomials (CartanDatum.typeA 2) [0, 1] :=
  (mem_pbwMonomials_zero_one _).mpr
    ⟨1, 0, by rw [dividedPower_one, dividedPower_zero, mul_one]⟩

/-- The root vector `θ_1 θ_0 - q θ_0 θ_1` is a PBW monomial of the word `(0, 1)` in type `A₂`. -/
theorem rootVec_mem_pbwMonomials : rootVec ∈ pbwMonomials (CartanDatum.typeA 2) [0, 1] :=
  (mem_pbwMonomials_zero_one _).mpr
    ⟨0, 1, by rw [dividedPower_one, dividedPower_zero, one_mul]⟩

/-- `θ_0 (θ_1 θ_0 - q θ_0 θ_1)` is a PBW monomial of the word `(0, 1)` in type `A₂`. -/
theorem theta_mul_rootVec_mem_pbwMonomials :
    theta (CartanDatum.typeA 2) 0 * rootVec ∈ pbwMonomials (CartanDatum.typeA 2) [0, 1] :=
  (mem_pbwMonomials_zero_one _).mpr ⟨1, 1, by rw [dividedPower_one, dividedPower_one]⟩

/-- The product in the other order, `(θ_1 θ_0 - q θ_0 θ_1) θ_0`, is not a PBW monomial of the
word `(0, 1)`: the root vectors are multiplied in the order of the word. -/
theorem rootVector_mul_theta_not_mem_pbwMonomials :
    (theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 -
        (RatFunc.X : RatFunc ℚ) •
          (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1)) *
      theta (CartanDatum.typeA 2) 0 ∉ pbwMonomials (CartanDatum.typeA 2) [0, 1] := by
  change rootVec * theta (CartanDatum.typeA 2) 0 ∉ pbwMonomials (CartanDatum.typeA 2) [0, 1]
  rw [mem_pbwMonomials_zero_one]
  rintro ⟨a, b, h⟩
  have hw1 : rootVec * theta (CartanDatum.typeA 2) 0 ∈
      LusztigAlgebraB.weightSpace (CartanDatum.typeA 2)
        (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 0 1) :=
    mul_mem_weightSpace _ rootVec_mem_weightSpace (theta_mem_weightSpace _ 0)
  have hw2 := pbw_zero_one_mem_weightSpace a b
  rw [← h] at hw2
  have hw := eq_of_mem_weightSpace _ rootVec_mul_theta_ne_zero hw1 hw2
  have h0 := DFunLike.congr_fun hw 0
  have h1 := DFunLike.congr_fun hw 1
  simp at h0 h1
  obtain rfl : b = 1 := by omega
  obtain rfl : a = 1 := by omega
  rw [dividedPower_one, dividedPower_one, theta_mul_rootVec] at h
  have h2 : ((1 : RatFunc ℚ) - RatFunc.X) • (rootVec * theta (CartanDatum.typeA 2) 0) = 0 := by
    rw [sub_smul, one_smul, ← h, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact ratFunc_X_pow_ne_one one_ne_zero (by rw [pow_one]; exact (sub_eq_zero.mp h3).symm)
  · exact rootVec_mul_theta_ne_zero h3

/-- `θ_1` is not a PBW monomial of the word `(0, 1)` in type `A₂`. -/
theorem theta_one_not_mem_pbwMonomials :
    theta (CartanDatum.typeA 2) 1 ∉ pbwMonomials (CartanDatum.typeA 2) [0, 1] := by
  rw [mem_pbwMonomials_zero_one]
  rintro ⟨a, b, h⟩
  have hw2 := pbw_zero_one_mem_weightSpace a b
  rw [← h] at hw2
  have hw := eq_of_mem_weightSpace _ (by simpa using theta_pow_ne_zero (CartanDatum.typeA 2) 1 1)
    (theta_mem_weightSpace _ 1) hw2
  have h0 := DFunLike.congr_fun hw 0
  have h1 := DFunLike.congr_fun hw 1
  simp at h0 h1
  omega

end typeA2

section third

variable {k : Type*} [Field k] {B : Type*} [Ring B] [Algebra k B]

/-- The computation behind `T'_{i,-1} T'_{j,-1} (E_i) = E_j` for `a i j = a j i = -1`, in any
algebra: with `E = E_i`, `F = F_i`, `K = K_i`, `K' = K_i⁻¹`, `X = E_j` and `c = v_i`. -/
theorem braid_third_aux (E F K K' X : B) (c ci s : k) (hc : c * ci = 1)
    (hs : s * (c - ci) = 1) (hFX : F * X = X * F) (hEF : E * F - F * E = s • (K - K'))
    (hEK' : E * K' = (c * c) • (K' * E)) (hXK' : X * K' = ci • (K' * X))
    (hXK : X * K = c • (K * X)) (hK'K : K' * K = 1) :
    -(K' * F) * (X * E - ci • (E * X)) - ci • ((X * E - ci • (E * X)) * -(K' * F)) = X := by
  have hci : ci * c = 1 := by rw [mul_comm, hc]
  -- the root vector `R = X E - c⁻¹ E X` commutes with `K'` up to `c`
  have hRK' : (X * E - ci • (E * X)) * K' = c • (K' * (X * E - ci • (E * X))) := by
    have hcc : c * c * ci = c := by rw [mul_assoc, hc, mul_one]
    have hcc' : ci * (c * c) = c := by rw [← mul_assoc, hci, one_mul]
    have e1 : X * E * K' = c • (K' * (X * E)) := by
      rw [mul_assoc, hEK', mul_smul_comm, ← mul_assoc, hXK', smul_mul_assoc, smul_smul, hcc,
        mul_assoc K' X E]
    have e2 : E * X * K' = c • (K' * (E * X)) := by
      rw [mul_assoc, hXK', mul_smul_comm, ← mul_assoc, hEK', smul_mul_assoc, smul_smul, hcc',
        mul_assoc K' E X]
    rw [sub_mul, smul_mul_assoc, e1, e2, mul_sub, smul_sub, mul_smul_comm, smul_comm ci c]
  -- the commutator of the root vector with `F`
  have hRF : (X * E - ci • (E * X)) * F - F * (X * E - ci • (E * X)) = K * X := by
    have e1 : X * E * F - F * (X * E) = X * (E * F - F * E) := by
      rw [mul_sub, ← mul_assoc F X E, hFX]
      noncomm_ring
    have e2 : E * X * F - F * (E * X) = (E * F - F * E) * X := by
      rw [sub_mul, mul_assoc E X F, ← hFX]
      noncomm_ring
    have e3 : (X * E - ci • (E * X)) * F - F * (X * E - ci • (E * X)) =
        (X * E * F - F * (X * E)) - ci • (E * X * F - F * (E * X)) := by
      rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
      abel
    rw [e3, e1, e2, hEF, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hXK, hXK', smul_sub,
      smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
    have h1 : s * c - ci * s = 1 := by rw [← hs]; ring
    have h2 : (s * c) • (K * X) - (s * ci) • (K' * X) - ((ci * s) • (K * X) - (ci * s) • (K' * X)) =
        (s * c - ci * s) • (K * X) := by
      rw [sub_smul, mul_comm s ci]
      abel
    rw [h2, h1, one_smul]
  have key : ∀ R : B, R * K' = c • (K' * R) → R * F - F * R = K * X →
      -(K' * F) * R - ci • (R * -(K' * F)) = X := by
    intro R h1 h2
    calc -(K' * F) * R - ci • (R * -(K' * F)) = K' * (R * F - F * R) := by
          rw [mul_neg, smul_neg, sub_neg_eq_add, ← mul_assoc R K' F, h1, smul_mul_assoc,
            smul_smul, hci, one_smul, mul_sub, neg_mul, mul_assoc, mul_assoc]
          abel
      _ = X := by rw [h2, ← mul_assoc, hK'K, one_mul]
  exact key _ hRK' hRF

end third

section thirdRootVector

variable {I : Type*} {k : Type*} [Field k] {B : Type*} [Ring B] [Algebra k B]
  (v : kˣ) (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (C : CartanDatum I) (e f g ginv : I → B)

/-- For `a i j = a j i = -1` and elements of an algebra that satisfy the relations of the
quantized enveloping algebra between `E_i`, `F_i`, `K_i`, `K_i⁻¹` and `E_j`, the third root
vector of a word beginning with `i, j, i` is `T'_{i,-1} T'_{j,-1} (E_i) = E_j`. -/
theorem rootVectorInv_two_of_cartan_eq_neg_one {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) (hd : C.d j = C.d i)
    (hFX : f i * e j = e j * f i)
    (hEF : e i * f i - f i * e i =
      (((v ^ C.d i : kˣ) : k) - ((v ^ C.d i)⁻¹ : kˣ))⁻¹ • (g i - ginv i))
    (hEK' : e i * ginv i = (((v ^ C.d i : kˣ) : k) * ((v ^ C.d i : kˣ) : k)) • (ginv i * e i))
    (hXK' : e j * ginv i = (((v ^ C.d i)⁻¹ : kˣ) : k) • (ginv i * e j))
    (hXK : e j * g i = ((v ^ C.d i : kˣ) : k) • (g i * e j))
    (hK'K : ginv i * g i = 1) (w : List I) :
    rootVectorInv v hv C e f g ginv (i :: j :: i :: w) ⟨2, by simp⟩ = e j := by
  have hne : ((v ^ C.d i : kˣ) : k) - ((v ^ C.d i)⁻¹ : kˣ) ≠ 0 := by
    intro h0
    refine hv (C.d i + C.d i) (by have := C.d_pos i; omega) ?_
    have h1 : v ^ C.d i = (v ^ C.d i)⁻¹ := Units.ext (sub_eq_zero.mp h0)
    rw [pow_add]
    nth_rewrite 2 [h1]
    exact mul_inv_cancel _
  have key := braid_third_aux (e i) (f i) (g i) (ginv i) (e j) ((v ^ C.d i : kˣ) : k)
    (((v ^ C.d i)⁻¹ : kˣ) : k) (((v ^ C.d i : kˣ) : k) - ((v ^ C.d i)⁻¹ : kˣ))⁻¹
    (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) (inv_mul_cancel₀ hne) hFX hEF hEK'
    hXK' hXK hK'K
  simp [rootVectorInv, braidSubstInv, dividedPowerB, hij, Ne.symm hij, h, h', hd, qFactorial,
    Finset.sum_range_succ, qInt, sub_eq_add_neg]
  simpa [sub_eq_add_neg] using key

end thirdRootVector

section typeA2Uq

/-- In `U_q(𝔰𝔩₃)` at `v = q⁻¹`, with the root lattice datum, the third root vector of the word
`(0, 1, 0)` is `T'_{0,-1} T'_{1,-1} (E_0) = E_1`. -/
theorem rootVectorInv_uq_010_2 :
    rootVectorInv (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
        LusztigAlgebraB.inv_mk0_X_pow_ne_one (CartanDatum.typeA 2)
        (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice (CartanDatum.typeA 2)))
        (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice (CartanDatum.typeA 2)))
        (fun i => Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice (CartanDatum.typeA 2))
          ((RootDatum.rootLattice (CartanDatum.typeA 2)).root i))
        (fun i => Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice (CartanDatum.typeA 2))
          (-(RootDatum.rootLattice (CartanDatum.typeA 2)).root i)) [0, 1, 0] ⟨2, by decide⟩ =
      Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
        (RootDatum.rootLattice (CartanDatum.typeA 2)) 1 := by
  have hd : (CartanDatum.typeA 2).d 0 = 1 := rfl
  have h00 : (((CartanDatum.typeA 2).d 0 : ℕ) : ℤ) * (CartanDatum.typeA 2).cartan 0 0 = 2 := by
    decide
  have h01 : (((CartanDatum.typeA 2).d 0 : ℕ) : ℤ) * (CartanDatum.typeA 2).cartan 0 1 = -1 := by
    decide
  refine rootVectorInv_two_of_cartan_eq_neg_one _ _ _ _ _ _ _ (i := 0) (j := 1) (by decide)
    (by decide) (by decide) rfl ?_ ?_ ?_ ?_ ?_ ?_ []
  · exact (Uq.E_mul_F_comm (by decide)).symm
  · exact Uq.E_mul_F_sub 0
  · rw [Uq.K_mul_E, smul_smul, map_neg, LatticeDatum.pairing_root, h00, hd, pow_one,
      ← Units.val_mul, ← Units.val_mul]
    have hx : (RatFunc.X : RatFunc ℚ)⁻¹ * RatFunc.X⁻¹ * RatFunc.X ^ 2 = 1 := by
      rw [pow_two, mul_assoc, ← mul_assoc RatFunc.X⁻¹ RatFunc.X RatFunc.X,
        inv_mul_cancel₀ RatFunc.X_ne_zero, one_mul, inv_mul_cancel₀ RatFunc.X_ne_zero]
    simp [zpow_neg, hx]
  · rw [Uq.K_mul_E, smul_smul, map_neg, LatticeDatum.pairing_root, h01, hd, pow_one,
      ← Units.val_mul]
    simp
  · rw [Uq.K_mul_E, smul_smul, LatticeDatum.pairing_root, h01, hd, pow_one, ← Units.val_mul]
    simp
  · exact Uq.K_neg_mul_K _

end typeA2Uq

section typeA2Word010

open LusztigAlgebraB

/-- The product of a list of three elements given by a function on `Fin n` with `n = 3`. -/
theorem prod_ofFn_three {M : Type*} [Monoid M] {n : ℕ} (hn : n = 3) (F : Fin n → M) :
    (List.ofFn F).prod = F ⟨0, by omega⟩ * F ⟨1, by omega⟩ * F ⟨2, by omega⟩ := by
  subst hn
  simp [List.ofFn_succ, mul_assoc]

/-- The PBW monomials of the reduced word `(0, 1, 0)` of the longest element in type `A₂` are
the products `θ_0^(a) (θ_1 θ_0 - q θ_0 θ_1)^(b) θ_1^(c)`. -/
theorem mem_pbwMonomials_zero_one_zero (x : LusztigAlgebraB (CartanDatum.typeA 2)) :
    x ∈ pbwMonomials (CartanDatum.typeA 2) [0, 1, 0] ↔
      ∃ a b c : ℕ, x =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (theta (CartanDatum.typeA 2) 0) a *
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) rootVec b *
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (theta (CartanDatum.typeA 2) 1) c := by
  have hd : ∀ i, (CartanDatum.typeA 2).d i = 1 := fun _ => rfl
  have hc : (CartanDatum.typeA 2).cartan 0 1 = -1 := by decide
  have key : ∀ l m n : ℕ,
      dividedPowerB ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ ^
            (CartanDatum.typeA 2).d 0)
          (rootVectorInv (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
            LusztigAlgebraB.inv_mk0_X_pow_ne_one (CartanDatum.typeA 2)
            (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2)))
            (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2)))
            (fun i => Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2))
              ((RootDatum.rootLattice (CartanDatum.typeA 2)).root i))
            (fun i => Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2))
              (-(RootDatum.rootLattice (CartanDatum.typeA 2)).root i)) [0, 1, 0]
            ⟨0, by decide⟩) l *
        dividedPowerB ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ ^
            (CartanDatum.typeA 2).d 1)
          (rootVectorInv (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
            LusztigAlgebraB.inv_mk0_X_pow_ne_one (CartanDatum.typeA 2)
            (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2)))
            (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2)))
            (fun i => Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2))
              ((RootDatum.rootLattice (CartanDatum.typeA 2)).root i))
            (fun i => Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2))
              (-(RootDatum.rootLattice (CartanDatum.typeA 2)).root i)) [0, 1, 0]
            ⟨1, by decide⟩) m *
        dividedPowerB ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ ^
            (CartanDatum.typeA 2).d 0)
          (rootVectorInv (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
            LusztigAlgebraB.inv_mk0_X_pow_ne_one (CartanDatum.typeA 2)
            (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2)))
            (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2)))
            (fun i => Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2))
              ((RootDatum.rootLattice (CartanDatum.typeA 2)).root i))
            (fun i => Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice (CartanDatum.typeA 2))
              (-(RootDatum.rootLattice (CartanDatum.typeA 2)).root i)) [0, 1, 0]
            ⟨2, by decide⟩) n =
      FreeAlgebra.lift (RatFunc ℚ)
        (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice (CartanDatum.typeA 2)))
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
            (FreeAlgebra.ι (RatFunc ℚ) 0) l *
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
            (FreeAlgebra.ι (RatFunc ℚ) 1 * FreeAlgebra.ι (RatFunc ℚ) 0 -
              (RatFunc.X : RatFunc ℚ) • (FreeAlgebra.ι (RatFunc ℚ) 0 * FreeAlgebra.ι (RatFunc ℚ) 1))
            m *
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
            (FreeAlgebra.ι (RatFunc ℚ) 1) n) := by
    intro l m n
    rw [rootVectorInv_zero, rootVectorInv_one_of_cartan_eq_neg_one _ _ _ _ _ _ _ (by decide) hc,
      rootVectorInv_uq_010_2, hd, hd, pow_one, map_mul, map_mul, map_dividedPower,
      map_dividedPower, map_dividedPower, map_sub, map_smul, map_mul, map_mul,
      FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    simp
  have mkval : ∀ l m n : ℕ, mk (CartanDatum.typeA 2)
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
            (FreeAlgebra.ι (RatFunc ℚ) 0) l *
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
            (FreeAlgebra.ι (RatFunc ℚ) 1 * FreeAlgebra.ι (RatFunc ℚ) 0 -
              (RatFunc.X : RatFunc ℚ) • (FreeAlgebra.ι (RatFunc ℚ) 0 * FreeAlgebra.ι (RatFunc ℚ) 1))
            m *
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
            (FreeAlgebra.ι (RatFunc ℚ) 1) n) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (theta (CartanDatum.typeA 2) 0) l *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) rootVec m *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (theta (CartanDatum.typeA 2) 1) n := by
    intro l m n
    rw [map_mul, map_mul, map_dividedPower, map_dividedPower, map_dividedPower, dividedPower_inv,
      dividedPower_inv, dividedPower_inv, map_sub, map_smul, map_mul, map_mul]
    rfl
  rw [mem_pbwMonomials_iff_exists_mk]
  constructor
  · rintro ⟨a, c, rfl, h⟩
    rw [prod_ofFn_three (n := ([0, 1, 0] : List (Fin 2)).length) rfl] at h
    refine ⟨c ⟨0, by decide⟩, c ⟨1, by decide⟩, c ⟨2, by decide⟩, ?_⟩
    rw [← mkval]
    exact mk_eq_of_lift_E_eq _ (h.trans (key _ _ _))
  · rintro ⟨l, m, n, rfl⟩
    refine ⟨_, fun r => if (r : ℕ) = 0 then l else if (r : ℕ) = 1 then m else n,
      (mkval l m n).symm, ?_⟩
    rw [prod_ofFn_three (n := ([0, 1, 0] : List (Fin 2)).length) rfl]
    exact (key l m n).symm

/-- `θ_0 θ_1` is a PBW monomial of the word `(0, 1, 0)` in type `A₂`. -/
theorem theta_mul_theta_mem_pbwMonomials :
    theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 ∈
      pbwMonomials (CartanDatum.typeA 2) [0, 1, 0] :=
  (mem_pbwMonomials_zero_one_zero _).mpr
    ⟨1, 0, 1, by rw [dividedPower_one, dividedPower_zero, mul_one, dividedPower_one]⟩

/-- `θ_1 θ_0 - q θ_0 θ_1` is a PBW monomial of the word `(0, 1, 0)` in type `A₂`. -/
theorem rootVector_mem_pbwMonomials :
    theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 -
        (RatFunc.X : RatFunc ℚ) •
          (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) ∈
      pbwMonomials (CartanDatum.typeA 2) [0, 1, 0] :=
  (mem_pbwMonomials_zero_one_zero _).mpr
    ⟨0, 1, 0, by rw [dividedPower_one, dividedPower_zero, dividedPower_zero, one_mul, mul_one]; rfl⟩

/-- `θ_1`, the last root vector, is a PBW monomial of the word `(0, 1, 0)` in type `A₂`; it is
not one of the word `(0, 1)`. -/
theorem theta_one_mem_pbwMonomials :
    theta (CartanDatum.typeA 2) 1 ∈ pbwMonomials (CartanDatum.typeA 2) [0, 1, 0] :=
  (mem_pbwMonomials_zero_one_zero _).mpr
    ⟨0, 0, 1, by rw [dividedPower_one, dividedPower_zero, dividedPower_zero, one_mul, one_mul]⟩

/-- `θ_0 θ_1` is not zero in `f`. -/
theorem theta_mul_theta_ne_zero :
    theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 ≠ 0 := by
  classical
  intro h
  have h1 := congrArg (der (CartanDatum.typeA 2) 0) h
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp only [der_theta_mul, der_theta, if_true, h10, if_false, mul_zero, smul_zero, add_zero,
    map_zero] at h1
  exact theta_pow_ne_zero (CartanDatum.typeA 2) 1 1 (by rw [pow_one]; exact h1)

/-- The example of the source for `𝔰𝔩₃` and the word `(0, 1, 0)`: the nonzero PBW monomials of
weight `α_0 + α_1` are `θ_0 θ_1` and `θ_1 θ_0 - q θ_0 θ_1`. -/
theorem eq_of_mem_pbwMonomials_of_mem_weightSpace {x : LusztigAlgebraB (CartanDatum.typeA 2)}
    (hx : x ∈ pbwMonomials (CartanDatum.typeA 2) [0, 1, 0]) (h0 : x ≠ 0)
    (hw : x ∈ LusztigAlgebraB.weightSpace (CartanDatum.typeA 2)
      (Finsupp.single 0 1 + Finsupp.single 1 1)) :
    x = theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 ∨
      x = theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 -
        (RatFunc.X : RatFunc ℚ) •
          (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) := by
  obtain ⟨a, b, c, rfl⟩ := (mem_pbwMonomials_zero_one_zero x).mp hx
  have hw2 : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (theta (CartanDatum.typeA 2) 0) a *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) rootVec b *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (theta (CartanDatum.typeA 2) 1) c ∈
      LusztigAlgebraB.weightSpace (CartanDatum.typeA 2)
        (a • Finsupp.single 0 1 + b • (Finsupp.single 0 1 + Finsupp.single 1 1) +
          c • Finsupp.single 1 1) :=
    mul_mem_weightSpace _ (pbw_zero_one_mem_weightSpace a b)
      (Submodule.smul_mem _ _ (pow_mem_weightSpace _ (theta_mem_weightSpace _ 1) c))
  have h := eq_of_mem_weightSpace _ h0 hw hw2
  have e0 := DFunLike.congr_fun h 0
  have e1 := DFunLike.congr_fun h 1
  simp at e0 e1
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    obtain rfl : a = 1 := by omega
    obtain rfl : c = 1 := by omega
    left
    rw [dividedPower_one, dividedPower_zero, mul_one, dividedPower_one]
  · obtain rfl : b = 1 := by omega
    obtain rfl : a = 0 := by omega
    obtain rfl : c = 0 := by omega
    right
    rw [dividedPower_one, dividedPower_zero, dividedPower_zero, one_mul, mul_one]
    rfl

/-- `θ_1 θ_0` is not a PBW monomial of the word `(0, 1, 0)` in type `A₂`. -/
theorem theta_mul_theta_not_mem_pbwMonomials :
    theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 ∉
      pbwMonomials (CartanDatum.typeA 2) [0, 1, 0] := by
  classical
  intro hx
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have hd : der (CartanDatum.typeA 2) 0
      (theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0) =
        (RatFunc.X : RatFunc ℚ) • theta (CartanDatum.typeA 2) 1 := by
    rw [der_theta_mul, h10, if_false, der_theta, if_pos rfl, mul_one, zero_add,
      typeA_two_pairing 0 1 (by decide), neg_neg, zpow_one]
  have hd' : der (CartanDatum.typeA 2) 0
      (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) =
        theta (CartanDatum.typeA 2) 1 := by
    rw [der_theta_mul, if_pos rfl, der_theta, h10, if_false, mul_zero, smul_zero, add_zero]
  have hθ : theta (CartanDatum.typeA 2) 1 ≠ 0 := by
    simpa using theta_pow_ne_zero (CartanDatum.typeA 2) 1 1
  have h0 : theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    rcases smul_eq_zero.mp hd.symm with h1 | h1
    · exact RatFunc.X_ne_zero h1
    · exact hθ h1
  have hw : theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 ∈
      LusztigAlgebraB.weightSpace (CartanDatum.typeA 2)
        (Finsupp.single 0 1 + Finsupp.single 1 1) := by
    rw [add_comm]
    exact mul_mem_weightSpace _ (theta_mem_weightSpace _ 1) (theta_mem_weightSpace _ 0)
  rcases eq_of_mem_pbwMonomials_of_mem_weightSpace hx h0 hw with h | h
  · have h1 := congrArg (der (CartanDatum.typeA 2) 0) h
    rw [hd, hd'] at h1
    have h2 : ((RatFunc.X : RatFunc ℚ) - 1) • theta (CartanDatum.typeA 2) 1 = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · exact ratFunc_X_pow_ne_one one_ne_zero (by rw [pow_one]; exact sub_eq_zero.mp h3)
    · exact hθ h3
  · have h1 : (RatFunc.X : RatFunc ℚ) •
        (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) = 0 := by
      have h2 := sub_eq_zero.mpr h
      rwa [sub_sub_cancel] at h2
    rcases smul_eq_zero.mp h1 with h3 | h3
    · exact RatFunc.X_ne_zero h3
    · exact theta_mul_theta_ne_zero h3

end typeA2Word010

section typeA2RootVectors

open LusztigAlgebraB RootVectorSample

/-- `θ_1 θ_0 - q⁻¹ θ_0 θ_1` is not a PBW monomial of the word `(0, 1, 0)` in type `A₂`: the root
vector of `α_0 + α_1` is `θ_1 θ_0 - q θ_0 θ_1`, with the power `v_i^(-r) = q^r` of Lusztig's
`T'_{i,-1}`.  The element with the inverse power of `q` is a multiple of the root vector
`θ_0 θ_1 - q θ_1 θ_0` of the other reduced word `(1, 0, 1)`. -/
theorem theta_mul_theta_sub_inv_smul_not_mem_pbwMonomials :
    theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 -
        (RatFunc.X : RatFunc ℚ)⁻¹ •
          (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) ∉
      pbwMonomials (CartanDatum.typeA 2) [0, 1, 0] := by
  classical
  intro hx
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have hθ0 : theta (CartanDatum.typeA 2) 0 ≠ 0 := by
    simpa using theta_pow_ne_zero (CartanDatum.typeA 2) 0 1
  have hθ1 : theta (CartanDatum.typeA 2) 1 ≠ 0 := by
    simpa using theta_pow_ne_zero (CartanDatum.typeA 2) 1 1
  -- the derivation of index `0`
  have hd0 : der (CartanDatum.typeA 2) 0
      (theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0) =
        (RatFunc.X : RatFunc ℚ) • theta (CartanDatum.typeA 2) 1 := by
    rw [der_theta_mul, h10, if_false, der_theta, if_pos rfl, mul_one, zero_add,
      typeA_two_pairing 0 1 (by decide), neg_neg, zpow_one]
  have hd0' : der (CartanDatum.typeA 2) 0
      (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) =
        theta (CartanDatum.typeA 2) 1 := by
    rw [der_theta_mul, if_pos rfl, der_theta, h10, if_false, mul_zero, smul_zero, add_zero]
  -- the derivation of index `1`
  have hd1 : der (CartanDatum.typeA 2) 1
      (theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0) =
        theta (CartanDatum.typeA 2) 0 := by
    rw [der_theta_mul, if_pos rfl, der_theta, h01, if_false, mul_zero, smul_zero, add_zero]
  have hd1' : der (CartanDatum.typeA 2) 1
      (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) =
        (RatFunc.X : RatFunc ℚ) • theta (CartanDatum.typeA 2) 0 := by
    rw [der_theta_mul, h01, if_false, der_theta, if_pos rfl, mul_one, zero_add,
      typeA_two_pairing 1 0 (by decide), neg_neg, zpow_one]
  have hX2 : (RatFunc.X : RatFunc ℚ) ^ 2 ≠ 1 := ratFunc_X_pow_ne_one two_ne_zero
  set x : LusztigAlgebraB (CartanDatum.typeA 2) :=
    theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 -
      (RatFunc.X : RatFunc ℚ)⁻¹ •
        (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) with hxdef
  have hx0 : der (CartanDatum.typeA 2) 0 x =
      ((RatFunc.X : RatFunc ℚ) - RatFunc.X⁻¹) • theta (CartanDatum.typeA 2) 1 := by
    rw [hxdef, map_sub, map_smul, hd0, hd0', sub_smul]
  have hx1 : der (CartanDatum.typeA 2) 1 x = 0 := by
    rw [hxdef, map_sub, map_smul, hd1, hd1', smul_smul, inv_mul_cancel₀ RatFunc.X_ne_zero,
      one_smul, sub_self]
  have h0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx0
    rcases smul_eq_zero.mp hx0.symm with h1 | h1
    · apply hX2
      have h2 : (RatFunc.X : RatFunc ℚ) = RatFunc.X⁻¹ := sub_eq_zero.mp h1
      rw [pow_two]
      nth_rewrite 2 [h2]
      exact mul_inv_cancel₀ RatFunc.X_ne_zero
    · exact hθ1 h1
  have hw : x ∈ LusztigAlgebraB.weightSpace (CartanDatum.typeA 2)
      (Finsupp.single 0 1 + Finsupp.single 1 1) := by
    refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · rw [add_comm]
      exact mul_mem_weightSpace _ (theta_mem_weightSpace _ 1) (theta_mem_weightSpace _ 0)
    · exact mul_mem_weightSpace _ (theta_mem_weightSpace _ 0) (theta_mem_weightSpace _ 1)
  rcases eq_of_mem_pbwMonomials_of_mem_weightSpace hx h0 hw with h | h
  · have h1 := congrArg (der (CartanDatum.typeA 2) 1) h
    rw [hx1, hd1'] at h1
    rcases smul_eq_zero.mp h1.symm with h3 | h3
    · exact RatFunc.X_ne_zero h3
    · exact hθ0 h3
  · have h1 := congrArg (der (CartanDatum.typeA 2) 1) h
    rw [hx1, map_sub, map_smul, hd1, hd1', smul_smul, ← pow_two] at h1
    have h2 : ((1 : RatFunc ℚ) - RatFunc.X ^ 2) • theta (CartanDatum.typeA 2) 0 = 0 := by
      rw [sub_smul, one_smul, ← h1]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · exact hX2 (sub_eq_zero.mp h3).symm
    · exact hθ0 h3

/-- `0` is not a PBW monomial of the word `(0, 1, 0)` in type `A₂`: a PBW monomial of a reduced
word has a non-zero square length for Lusztig's form, so that no root vector of the word
vanishes. -/
theorem zero_not_mem_pbwMonomials :
    (0 : LusztigAlgebraB (CartanDatum.typeA 2)) ∉ pbwMonomials (CartanDatum.typeA 2) [0, 1, 0] := by
  intro h
  exact form_self_ne_zero_of_mem_pbwMonomials CartanDatum.typeA2_isFiniteType_and_isIndecomposable.1
    CartanDatum.isLongestWord_typeA_two.1 h (by simp)

/-- In the vector representation of `U_q(𝔰𝔩₃)` at `q = 2` the root vector of the word `(0, 1, 0)`
at position `2` is the generator `E_1`, and accordingly `θ_1` is a PBW monomial of this word
in `f`. -/
theorem rootVectorInv_vec_010_2_and_theta_one_mem_pbwMonomials :
    rootVectorInv two two_pow_ne_one (CartanDatum.typeA 2) vecE vecF vecK vecKinv
      [0, 1, 0] ⟨2, by decide⟩ =
        vecE 1 ∧
      theta (CartanDatum.typeA 2) 1 ∈ pbwMonomials (CartanDatum.typeA 2) [0, 1, 0] :=
  ⟨rootVectorInv_vec_010_2, theta_one_mem_pbwMonomials⟩

end typeA2RootVectors

section mirror

open MulOpposite

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {B : Type*} [Ring B] [Algebra k B]
  (v : kˣ) (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (C : CartanDatum I) (e f g ginv : I → B)

/-- The link with the root vectors of the operators `T_i = T''_{i,1}`, for every word: when the
elements for the `K_j` and the `K_j⁻¹` commute, the root vector of `rootVectorInv` is the
root vector `rootVectorE` computed in the opposite algebra with the elements for `K_j` and
`K_j⁻¹` exchanged.  So the two kinds of root vectors are mirror images of each other under
the anti-automorphism that fixes the `E_j` and the `F_j` and inverts the `K_j`. -/
theorem rootVectorInv_eq_unop_rootVectorE (hgg : ∀ i j, Commute (g i) (g j))
    (hgk : ∀ i j, Commute (g i) (ginv j)) (hkk : ∀ i j, Commute (ginv i) (ginv j))
    (w : List I) (r : Fin w.length) :
    rootVectorInv v hv C e f g ginv w r =
      unop (rootVectorE v C (fun j => op (e j)) (fun j => op (f j)) (fun j => op (ginv j))
        (fun j => op (g j)) w r) :=
  QuantumGroup.rootVectorInv_eq_unop_rootVectorE v hv C e f g ginv hgg hgk hkk w r

/-- The ordered product of divided powers of the root vectors of `rootVectorInv`, taken in
the order of the word, is the mirror image of the monomial `pbwDividedE`, which multiplies
the divided powers of the root vectors of `rootVectorE` in the reverse order. -/
theorem prod_dividedPower_rootVectorInv_eq_unop_pbwDividedE
    (hgg : ∀ i j, Commute (g i) (g j)) (hgk : ∀ i j, Commute (g i) (ginv j))
    (hkk : ∀ i j, Commute (ginv i) (ginv j)) (w : List I) (c : Fin w.length → ℕ) :
    (List.ofFn fun r : Fin w.length =>
        dividedPowerB (v ^ C.d (w.get r)) (rootVectorInv v hv C e f g ginv w r) (c r)).prod =
      unop (pbwDividedE v C (fun j => op (e j)) (fun j => op (f j)) (fun j => op (ginv j))
        (fun j => op (g j)) w c) :=
  QuantumGroup.prod_dividedPower_rootVectorInv_eq_unop_pbwDividedE v hv C e f g ginv hgg hgk hkk w c

open LusztigAlgebraB in
/-- The PBW monomials of `f` attached to a word are the elements whose image in the quantum
group at `v = q⁻¹` is the mirror image of a monomial `pbwDividedE` of the same word: the
monomials of the operators `T_i`, with their reverse order, computed in the opposite algebra
with `K_i` and `K_i⁻¹` exchanged. -/
theorem mem_pbwMonomials_iff_pbwDividedE (w : List I) (x : LusztigAlgebraB C)
    (u : (RatFunc ℚ)ˣ) (hu : u = (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹) :
    x ∈ pbwMonomials C w ↔
      ∃ (a : FreeAlgebra (RatFunc ℚ) I) (c : Fin w.length → ℕ), x = LusztigAlgebraB.mk C a ∧
        FreeAlgebra.lift (RatFunc ℚ) (Uq.E (RatFunc ℚ) u (RootDatum.rootLattice C)) a =
          unop (pbwDividedE u C
            (fun i => op (Uq.E (RatFunc ℚ) u (RootDatum.rootLattice C) i))
            (fun i => op (Uq.F (RatFunc ℚ) u (RootDatum.rootLattice C) i))
            (fun i => op (Uq.K (RatFunc ℚ) u (RootDatum.rootLattice C)
              (-(RootDatum.rootLattice C).root i)))
            (fun i => op (Uq.K (RatFunc ℚ) u (RootDatum.rootLattice C)
              ((RootDatum.rootLattice C).root i))) w c) := by
  subst hu
  rw [LusztigPBWSanity.mem_pbwMonomials_iff_exists_mk]
  refine exists_congr fun a => exists_congr fun c => and_congr_right fun _ => ?_
  rw [QuantumGroup.prod_dividedPower_rootVectorInv_eq_unop_pbwDividedE _ _ C _ _ _ _
    (fun i j => Uq.K_comm _ _) (fun i j => Uq.K_comm _ _) (fun i j => Uq.K_comm _ _) w c]

open LusztigAlgebraB in
/-- **The PBW monomials of Habiro–Lê are the mirror images.**  The monomials `E^(n)` of
Habiro–Lê (`Uq.posDividedMonomial`) are formed with the operators `T_α = T''_{i,1}` and
multiplied in the reverse order of the word.  For every word, an element of `f` is a PBW
monomial exactly when it has a representative `a`, a noncommutative polynomial in the `θ_i`,
whose value at the `E_i` in the opposite algebra of the quantum group at `v = q⁻¹`, that is,
with every product reversed, is a monomial `E^(n)` of the same word. -/
theorem mem_pbwMonomials_iff_posDividedMonomial (w : List I) (x : LusztigAlgebraB C)
    (u : (RatFunc ℚ)ˣ) (hu : u = (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹) :
    x ∈ pbwMonomials C w ↔
      ∃ (a : FreeAlgebra (RatFunc ℚ) I) (n : Fin w.length → ℕ), x = LusztigAlgebraB.mk C a ∧
        FreeAlgebra.lift (RatFunc ℚ)
            (fun i => op (Uq.E (RatFunc ℚ) u (RootDatum.rootLattice C) i)) a =
          op (Uq.posDividedMonomial (RatFunc ℚ) u C w n) := by
  subst hu
  have hlift : ∀ a : FreeAlgebra (RatFunc ℚ) I,
      FreeAlgebra.lift (RatFunc ℚ) (fun i => op (Uq.E (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ (RootDatum.rootLattice C) i)) a =
      op (Uq.sigma (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
        (RootDatum.rootLattice C) (FreeAlgebra.lift (RatFunc ℚ) (Uq.E (RatFunc ℚ)
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C)) a)) := by
    intro a
    rw [Uq.sigma_apply, op_unop, ← AlgHom.comp_apply]
    congr 1
    apply FreeAlgebra.hom_ext
    funext i
    simp [Uq.sigmaHom, Uq.lift_E]
  rw [LusztigPBWSanity.mem_pbwMonomials_iff_exists_mk]
  refine exists_congr fun a => exists_congr fun n => and_congr_right fun _ => ?_
  simp only [LatticeDatum.rootLattice_root, ← Finsupp.single_neg]
  rw [Uq.prod_dividedPower_rootVectorInv_eq_sigma inv_mk0_X_pow_ne_one w n, hlift, op_inj]
  constructor
  · intro h
    rw [h, Uq.sigma_sigma]
    rfl
  · intro h
    rw [← Uq.sigma_sigma (FreeAlgebra.lift _ _ a), h]
    rfl

end mirror

section habiroLe

open LusztigAlgebraB

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The two maps of the comparison with Habiro–Lê, in finite type: `toUq` is an injective algebra
map from `f` to the quantum group at `v = q⁻¹` with `θ_i ↦ E_i`, whose image is the subalgebra
`U⁺` generated by the `E_i`, and `star` is a linear involution of `f` that reverses products and
fixes the `θ_i`. -/
theorem toUq_and_star (hC : C.IsFiniteType) :
    Function.Injective (toUq hC) ∧
      (∀ i, toUq hC (theta C i) = Uq.E (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ (RootDatum.rootLattice C) i) ∧
      LinearMap.range (toUq hC).toLinearMap = Subalgebra.toSubmodule (Uq.posPart (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ (RootDatum.rootLattice C)) ∧
      (∀ i, star C (theta C i) = theta C i) ∧
      (∀ x y, star C (x * y) = star C y * star C x) ∧ ∀ x, star C (star C x) = x :=
  ⟨toUq_injective hC, toUq_theta hC, (range_toUq hC).trans Uq.posSub_eq_posPart, star_theta C,
    star_mul C, star_star C⟩

/-- **The PBW basis of Habiro–Lê recovered.**  In finite type and for a longest word `w`, the set
`{E^(n) | n ∈ ℕ^t}` of Habiro–Lê at `v = q⁻¹` (`Uq.posDividedMonomial`), a basis of `U⁺`, is the
image of the PBW monomials of `w` under the anti-involution `*` of `f` followed by the
identification `θ_i ↦ E_i` of `f` with `U⁺`. -/
theorem image_pbwMonomials_eq_range_posDividedMonomial (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) :
    (fun x => toUq hC (star C x)) '' pbwMonomials C w =
      Set.range (Uq.posDividedMonomial (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ C w) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc⟩ := (mem_pbwMonomials_iff_toUq_star hC w x).mp hx
    exact ⟨c, hc.symm⟩
  · rintro ⟨n, rfl⟩
    have hspan := (Uq.linearIndependent_pbwMonomial (k := RatFunc ℚ) hC inv_mk0_X_pow_ne_one
      hw).2.2.1.2
    rw [← Uq.posSub_eq_posPart, ← range_toUq hC] at hspan
    have h1 : Uq.posDividedMonomial (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ C w n ∈
        LinearMap.range (toUq hC).toLinearMap := by
      rw [← hspan]
      have h2 := pbwDividedE_eq_smul (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ C
        (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C))
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C))
        (fun i => Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C) (Finsupp.single i (-1))) w n
      have h3 : Uq.posDividedMonomial (RatFunc ℚ)
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ C w n = _ := h2
      rw [h3]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
    obtain ⟨x, hx⟩ := h1
    have hx' : toUq hC (star C (star C x)) = Uq.posDividedMonomial (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ C w n := by
      rw [LusztigAlgebraB.star_star]
      exact hx
    exact ⟨star C x, (mem_pbwMonomials_iff_toUq_star hC w _).mpr ⟨n, hx'⟩, hx'⟩

/-- The word matters.  For the longest word `(0, 1, 0)` in type `A₂`, `θ_0 θ_1` is a PBW
monomial; its mirror image `θ_1 θ_0`, which `θ_i ↦ E_i` sends to a monomial `E^(n)` of Habiro–Lê
for the same word `(0, 1, 0)`, is not one: it is a PBW monomial of the corresponding word
`(1, 0, 1)` (`typeA_two_image_pbwMonomials_eq_range_posDividedMonomial`). -/
theorem star_theta_mul_theta_not_mem_pbwMonomials :
    theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 ∈
        pbwMonomials (CartanDatum.typeA 2) [0, 1, 0] ∧
      star (CartanDatum.typeA 2) (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) =
        theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 ∧
      toUq CartanDatum.typeA2_isFiniteType_and_isIndecomposable.1
          (theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0) ∈
        Set.range (Uq.posDividedMonomial (RatFunc ℚ)
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ (CartanDatum.typeA 2) [0, 1, 0]) ∧
      theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 ∉
        pbwMonomials (CartanDatum.typeA 2) [0, 1, 0] := by
  have hs : star (CartanDatum.typeA 2)
      (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) =
      theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 := by
    rw [star_mul, star_theta, star_theta]
  refine ⟨theta_mul_theta_mem_pbwMonomials, hs, ?_, theta_mul_theta_not_mem_pbwMonomials⟩
  rw [← image_pbwMonomials_eq_range_posDividedMonomial
    CartanDatum.typeA2_isFiniteType_and_isIndecomposable.1 CartanDatum.isLongestWord_typeA_two,
    ← hs]
  exact ⟨_, theta_mul_theta_mem_pbwMonomials, rfl⟩

/-- **The monomials `F^(m)` of Habiro–Lê.**  In finite type, let `ω` be an algebra endomorphism
of the quantum group at `v = q⁻¹` that exchanges `E_i` and `F_i` and inverts the `K_μ`: the
Chevalley involution.  For a longest word `w` and exponents `m`, the monomial `F^(m)` of
Habiro–Lê (`Uq.negDividedMonomial`) is, up to a sign and a power of `q`, the image of a PBW
monomial of `w` under the anti-involution `*` of `f`, the identification `θ_i ↦ E_i` and `ω`. -/
theorem exists_mem_pbwMonomials_negDividedMonomial_eq (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w)
    (ω : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
        (RootDatum.rootLattice C) →ₐ[RatFunc ℚ]
      Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
        (RootDatum.rootLattice C))
    (hE : ∀ i, ω (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
        (RootDatum.rootLattice C) i) =
      Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
        (RootDatum.rootLattice C) i)
    (hF : ∀ i, ω (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
        (RootDatum.rootLattice C) i) =
      Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
        (RootDatum.rootLattice C) i)
    (hK : ∀ μ, ω (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
        (RootDatum.rootLattice C) μ) =
      Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
        (RootDatum.rootLattice C) (-μ))
    (m : Fin w.length → ℕ) :
    ∃ p ∈ pbwMonomials C w, ∃ s a : ℤ,
      Uq.negDividedMonomial (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          C w m =
        ((-1 : RatFunc ℚ) ^ s * RatFunc.X ^ a) • ω (toUq hC (star C p)) := by
  have hω : ω = Uq.chevalleyHom (RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ (RootDatum.rootLattice C) :=
    Uq.hom_ext (fun i => by rw [hE, Uq.chevalleyHom_E]) (fun i => by rw [hF, Uq.chevalleyHom_F])
      (fun μ => by rw [hK, Uq.chevalleyHom_K])
  obtain ⟨s, a, h⟩ := Uq.exists_negDividedMonomial_eq_zpow_smul_chevalleyHom
    (k := RatFunc ℚ) hC inv_mk0_X_pow_ne_one w m
  have hmem : Uq.posDividedMonomial (RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ C w m ∈
      (fun x => toUq hC (star C x)) '' pbwMonomials C w := by
    rw [image_pbwMonomials_eq_range_posDividedMonomial hC hw]
    exact ⟨m, rfl⟩
  obtain ⟨p, hp, hpe⟩ := hmem
  have hpe' : toUq hC (star C p) = Uq.posDividedMonomial (RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ C w m := hpe
  refine ⟨p, hp, s, -a, ?_⟩
  rw [h, hω, hpe']
  congr 1
  simp [Units.val_mul, zpow_neg]

section reindex

omit [Fintype I] [DecidableEq I] in
/-- Every longest word `w` has its opposition involution `σ` of the index set: `w` sends each
simple root `α_i` to `-α_(σ i)`. -/
theorem exists_involutive_wordProd_single_eq_neg {w : List I} (hw : C.IsLongestWord w) :
    ∃ σ : I → I, Function.Involutive σ ∧
      ∀ i, C.wordProd w (Finsupp.single i 1) = -Finsupp.single (σ i) 1 := by
  obtain ⟨σ, hσ⟩ := CartanDatum.IsLongestWord.exists_opposition C hw
  exact ⟨σ, CartanDatum.IsLongestWord.opposition_involutive hσ hw, hσ⟩

/-- **The root vectors of Garoufalidis–Lê and Habiro–Lê recovered.**  With `w`, `σ` and
`w' = (σ i_t, …, σ i_1)` as above, the root vector `e_r = T_(i_1) ⋯ T_(i_(r-1)) (E_(i_r))` of
these sources for `w` (`Uq.posRootVector`, with `T_i = T''_{i,1}`), at `v = q⁻¹`, is the root
vector of the operators `T'_{i,-1}` at the opposite position of `w'`. -/
theorem rootVectorInv_reverse_map_eq_posRootVector (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) (σ : I → I)
    (hσ : ∀ i, C.wordProd w (Finsupp.single i 1) = -Finsupp.single (σ i) 1) (r : Fin w.length)
    (s : Fin (w.map σ).reverse.length) (hs : (s : ℕ) + r + 1 = w.length) :
    rootVectorInv (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ inv_mk0_X_pow_ne_one C
        (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ (RootDatum.rootLattice C))
        (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ (RootDatum.rootLattice C))
        (fun i => Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))
        (fun i => Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) (w.map σ).reverse s =
      Uq.posRootVector (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ C w r := by
  simp only [LatticeDatum.rootLattice_root, ← Finsupp.single_neg]
  exact Uq.rootVectorInv_reverse_map_eq_rootVectorE hC hw hσ r s hs

/-- **The PBW monomials of Habiro–Lê are PBW monomials of `f`.**  In finite type let
`w = (i_1, …, i_t)` be a longest word, `σ` its opposition involution and
`w' = (σ i_t, …, σ i_1)`, again a longest word.  Under the identification `θ_i ↦ E_i` of `f`
with `U⁺` at `v = q⁻¹`, with no mirror image, the PBW monomials of `w'` are exactly the monomials
`E^(n)` of Habiro–Lê for `w` (`Uq.posDividedMonomial`), and those of `w` are exactly the
monomials `E^(n)` for `w'`: the two conventions give the same sets, for words that correspond
under `w ↦ w'`. -/
theorem image_pbwMonomials_reverse_map_eq_range_posDividedMonomial (hC : C.IsFiniteType)
    {w : List I} (hw : C.IsLongestWord w) (σ : I → I)
    (hσ : ∀ i, C.wordProd w (Finsupp.single i 1) = -Finsupp.single (σ i) 1) :
    C.IsLongestWord (w.map σ).reverse ∧
      toUq hC '' pbwMonomials C (w.map σ).reverse =
        Set.range (Uq.posDividedMonomial (RatFunc ℚ)
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ C w) ∧
      toUq hC '' pbwMonomials C w =
        Set.range (Uq.posDividedMonomial (RatFunc ℚ)
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ C (w.map σ).reverse) := by
  have hw' := CartanDatum.IsLongestWord.reverse C (CartanDatum.IsLongestWord.map hσ hw)
  refine ⟨hw', image_toUq_pbwMonomials_reverse_map hC hw hσ, ?_⟩
  have h := image_toUq_pbwMonomials_reverse_map hC hw'
    (CartanDatum.IsLongestWord.wordProd_reverse_map hσ hw)
  rwa [CartanDatum.IsLongestWord.reverse_map_reverse_map hσ hw] at h

/-- The words `(0, 1, 0)` and `(1, 0, 1)` of type `A₂` correspond: the PBW monomials of `f` for
each of them are, under `θ_i ↦ E_i`, the monomials `E^(n)` of Habiro–Lê for the other. -/
theorem typeA_two_image_pbwMonomials_eq_range_posDividedMonomial :
    toUq CartanDatum.typeA2_isFiniteType_and_isIndecomposable.1 ''
        pbwMonomials (CartanDatum.typeA 2) [1, 0, 1] =
      Set.range (Uq.posDividedMonomial (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ (CartanDatum.typeA 2) [0, 1, 0]) ∧
    toUq CartanDatum.typeA2_isFiniteType_and_isIndecomposable.1 ''
        pbwMonomials (CartanDatum.typeA 2) [0, 1, 0] =
      Set.range (Uq.posDividedMonomial (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ (CartanDatum.typeA 2) [1, 0, 1]) := by
  have hσ : ∀ i : Fin 2, (CartanDatum.typeA 2).wordProd [0, 1, 0] (Finsupp.single i 1) =
      -Finsupp.single ((![1, 0] : Fin 2 → Fin 2) i) 1 := by
    intro i
    fin_cases i
    · have h : CartanDatum.RankTwo.evalWord (CartanDatum.typeA 2) [0, 1, 0] (1, 0) = (0, -1) := by
        decide
      rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, CartanDatum.RankTwo.wordProd_single_zero, h]
      simp
    · have h : CartanDatum.RankTwo.evalWord (CartanDatum.typeA 2) [0, 1, 0] (0, 1) = (-1, 0) := by
        decide
      rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, CartanDatum.RankTwo.wordProd_single_one, h]
      simp
  exact (image_pbwMonomials_reverse_map_eq_range_posDividedMonomial
    CartanDatum.typeA2_isFiniteType_and_isIndecomposable.1 CartanDatum.isLongestWord_typeA_two
    ![1, 0] hσ).2

end reindex

section hadic

open PowerSeries

omit [Fintype I] [DecidableEq I] in
/-- The map `Φ` of the comparison with `U_h(𝔤)`: the change of the ground field along
`ℚ(q) → Frac k⟦h⟧`, `q⁻¹ ↦ e^{t h}`, followed by the comparison map to `Frac k⟦h⟧ ⊗ U_h(𝔤)`, is
semilinear over the homomorphism of fields and sends the generators `E_i`, `F_i` and
`K_(α_i)` of the quantum group at `v = q⁻¹` to the classes of the elements of the same names
of `U_h(𝔤)`. -/
theorem uh_comparison (k : Type*) [Field k] [Algebra ℚ k] {t : k⟦X⟧} (ht : constantCoeff t ≠ 0) :
    UhB.genericHom k t ht (RatFunc.X : RatFunc ℚ)⁻¹ =
        ((UhB.qFrac k t : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) ∧
      (∀ (r : RatFunc ℚ) (x : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C)),
        UhB.ofUq k C t ht (Uq.fieldChange (UhB.genericHom k t ht) _ (UhB.qFrac k t) _
            (UhB.map_genericHom_vParameter ht) (r • x)) =
          UhB.genericHom k t ht r • UhB.ofUq k C t ht (Uq.fieldChange (UhB.genericHom k t ht) _
            (UhB.qFrac k t) _ (UhB.map_genericHom_vParameter ht) x)) ∧
      (∀ i, UhB.ofUq k C t ht (Uq.fieldChange (UhB.genericHom k t ht) _ (UhB.qFrac k t) _
          (UhB.map_genericHom_vParameter ht) (Uq.E (RatFunc ℚ)
            (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ (RootDatum.rootLattice C) i)) =
        Hadic.fracMk k (UhB k C t) (UhB.E k C t i)) ∧
      (∀ i, UhB.ofUq k C t ht (Uq.fieldChange (UhB.genericHom k t ht) _ (UhB.qFrac k t) _
          (UhB.map_genericHom_vParameter ht) (Uq.F (RatFunc ℚ)
            (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ (RootDatum.rootLattice C) i)) =
        Hadic.fracMk k (UhB k C t) (UhB.F k C t i)) ∧
      ∀ i, UhB.ofUq k C t ht (Uq.fieldChange (UhB.genericHom k t ht) _ (UhB.qFrac k t) _
          (UhB.map_genericHom_vParameter ht) (Uq.K (RatFunc ℚ)
            (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ (RootDatum.rootLattice C)
            ((RootDatum.rootLattice C).root i))) =
        Hadic.fracMk k (UhB k C t) (UhB.K k C t i : UhB k C t) := by
  refine ⟨?_, fun r x => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [map_inv₀, UhB.genericHom_X, ← Units.val_inv_eq_inv_val, ← UhB.qFrac_neg, neg_neg]
  · rw [Uq.fieldChange_smul, map_smul]
  · rw [Uq.fieldChange_E, UhB.ofUq_E]
  · rw [Uq.fieldChange_F, UhB.ofUq_F]
  · rw [Uq.fieldChange_K, LatticeDatum.rootLattice_root, UhB.ofUq_K_single]

/-- **The `h`-adic PBW monomials of Habiro–Lê recovered.**  Let `k` be a field of characteristic
zero and `t` a power series over `k` with nonzero constant coefficient, and let `Φ` be the ring
homomorphism from the quantum group over `ℚ(q)` at `v = q⁻¹` to `U_h(𝔤)` with the fractions of
`k⟦h⟧` adjoined that sends `q⁻¹` to `e^{t h}` and the generators to the generators.  In finite
type and for a longest word `w`, the set `{E^(n) | n ∈ ℕ^t}` of the `h`-adic monomials of
Habiro–Lê (`UhB.posDividedMonomial`) is the image of the PBW monomials of `w` under the
anti-involution `*` of `f`, the identification `θ_i ↦ E_i` and `Φ`. -/
theorem image_pbwMonomials_eq_range_uh_posDividedMonomial (k : Type*) [Field k] [Algebra ℚ k]
    (hC : C.IsFiniteType) {t : k⟦X⟧} (ht : constantCoeff t ≠ 0) {w : List I}
    (hw : C.IsLongestWord w) :
    (fun x => UhB.ofUq k C t ht (Uq.fieldChange (UhB.genericHom k t ht)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ (UhB.qFrac k t)
        (RootDatum.rootLattice C) (UhB.map_genericHom_vParameter ht) (toUq hC (star C x)))) ''
        pbwMonomials C w =
      Set.range fun n => Hadic.fracMk k (UhB k C t) (UhB.posDividedMonomial k C t w n) := by
  have h := image_pbwMonomials_eq_range_posDividedMonomial hC hw
  have h2 : (fun x => UhB.ofUq k C t ht (Uq.fieldChange (UhB.genericHom k t ht)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ (UhB.qFrac k t)
        (RootDatum.rootLattice C) (UhB.map_genericHom_vParameter ht) (toUq hC (star C x)))) =
      (fun y => UhB.ofUq k C t ht (Uq.fieldChange (UhB.genericHom k t ht)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ (UhB.qFrac k t)
        (RootDatum.rootLattice C) (UhB.map_genericHom_vParameter ht) y)) ∘
        fun x => toUq hC (star C x) := rfl
  rw [h2, Set.image_comp, h, ← Set.range_comp]
  congr 1
  funext n
  exact UhB.ofUq_fieldChange_posDividedMonomial ht w n

/-- **The monomials `F^(m)` of `U_h(𝔤)`.**  With `Φ` as above and `ω` the Chevalley involution
of the quantum group at `v = q⁻¹`, for a longest word `w` in finite type each `h`-adic monomial
`F^(m)` of Habiro–Lê (`UhB.negDividedMonomial`) is, up to a sign and a power of `e^{t h}`, the
image of a PBW monomial of `w` under `*`, `θ_i ↦ E_i`, `ω` and `Φ`. -/
theorem exists_mem_pbwMonomials_uh_negDividedMonomial_eq (k : Type*) [Field k] [Algebra ℚ k]
    (hC : C.IsFiniteType) {t : k⟦X⟧} (ht : constantCoeff t ≠ 0) {w : List I}
    (hw : C.IsLongestWord w)
    (ω : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
        (RootDatum.rootLattice C) →ₐ[RatFunc ℚ]
      Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
        (RootDatum.rootLattice C))
    (hE : ∀ i, ω (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
        (RootDatum.rootLattice C) i) =
      Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
        (RootDatum.rootLattice C) i)
    (hF : ∀ i, ω (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
        (RootDatum.rootLattice C) i) =
      Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
        (RootDatum.rootLattice C) i)
    (hK : ∀ μ, ω (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
        (RootDatum.rootLattice C) μ) =
      Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
        (RootDatum.rootLattice C) (-μ))
    (m : Fin w.length → ℕ) :
    ∃ p ∈ pbwMonomials C w, ∃ s a : ℤ,
      Hadic.fracMk k (UhB k C t) (UhB.negDividedMonomial k C t w m) =
        ((-1 : FractionRing k⟦X⟧) ^ s *
            ((UhB.qFrac k t : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) ^ a) •
          UhB.ofUq k C t ht (Uq.fieldChange (UhB.genericHom k t ht) _ (UhB.qFrac k t) _
            (UhB.map_genericHom_vParameter ht) (ω (toUq hC (star C p)))) := by
  obtain ⟨p, hp, s, a, h⟩ := exists_mem_pbwMonomials_negDividedMonomial_eq hC hw ω hE hF hK m
  refine ⟨p, hp, s, -a, ?_⟩
  rw [← UhB.ofUq_fieldChange_negDividedMonomial ht w m]
  have h' : Uq.negDividedMonomial (RatFunc ℚ) LusztigFree.vParameter C w m = _ := h
  rw [h', Uq.fieldChange_smul, map_smul]
  congr 1
  rw [map_mul, map_zpow₀, map_zpow₀, map_neg, map_one, UhB.genericHom_X, zpow_neg,
    ← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_inv_eq_inv_val,
    ← inv_zpow, ← UhB.qFrac_neg]

end hadic

end habiroLe

section weight

open MulOpposite

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] (q : kˣ)
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (C : CartanDatum I)

/-- The weight of a root vector: in `U_q(𝔤)` with torus part indexed by the root lattice,
graded by the root lattice with `E i` of degree `α_i`, `F i` of degree `-α_i` and the `K λ` of
degree `0`, the root vector at position `r` of any word is homogeneous of degree the root
`s_{w_0} ⋯ s_{w_(r-1)} (α_{w_r})` of that position. -/
theorem rootVectorInv_mem_gradedPart (w : List I) (r : Fin w.length) :
    rootVectorInv q hq C (Uq.E k q (RootDatum.rootLattice C)) (Uq.F k q (RootDatum.rootLattice C))
      (fun i => Uq.K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))
      (fun i => Uq.K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) w r
      ∈ Uq.gradedPart k q (RootDatum.rootLattice C) (C.wordRoot w r) := by
  let 𝒜 : (I →₀ ℤ) → Submodule k (Uq k q (RootDatum.rootLattice C))ᵐᵒᵖ := fun μ =>
    (Uq.gradedPart k q (RootDatum.rootLattice C) μ).map (opLinearEquiv k).toLinearMap
  have hop : ∀ {μ : I →₀ ℤ} {x : Uq k q (RootDatum.rootLattice C)},
      x ∈ Uq.gradedPart k q (RootDatum.rootLattice C) μ → op x ∈ 𝒜 μ :=
    fun {μ x} hx => Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  have : SetLike.GradedMonoid 𝒜 :=
    { one_mem := hop (SetLike.GradedOne.one_mem (A := Uq.gradedPart k q (RootDatum.rootLattice C)))
      mul_mem := by
        rintro μ ν _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        have h := SetLike.mul_mem_graded hy hx
        rw [add_comm] at h
        exact hop h }
  rw [QuantumGroup.rootVectorInv_eq_unop_rootVectorE _ hq C _ _ _ _ (fun i j => Uq.K_comm _ _)
    (fun i j => Uq.K_comm _ _) (fun i j => Uq.K_comm _ _) w r]
  obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.mp
    (RootVectorSanity.rootVectorE_mem_graded q C 𝒜 _ _ _ _
      (fun j => hop (Uq.E_mem_gradedPart k q (RootDatum.rootLattice C) j))
      (fun j => hop (Uq.F_mem_gradedPart k q (RootDatum.rootLattice C) j))
      (fun j => hop (Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) _))
      (fun j => hop (Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) _)) w r)
  rw [← hxe]
  exact hx

end weight

section automorphism

open Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ}

/-- **`T'_{i,-1}` is an automorphism of `U_q(𝔤)`.**  For a Cartan datum of finite type and `q`
not a root of unity, the substitution `braidSubstInv` on the free algebra descends to an
algebra automorphism of `U_q(𝔤)`: there is an automorphism `T` whose value at the evaluation
of a noncommutative polynomial `x` in the symbols, at the generators `E_j`, `F_j`, `K_j` and
`K_j⁻¹`, is the evaluation of the substituted polynomial.  So the substitution respects every
relation of `U_q(𝔤)` and is invertible there, for the Cartan integers `0`, `-1`, `-2` and `-3`
alike. -/
theorem exists_algEquiv_lift_braidSubstInv (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    ∃ T : Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C),
      ∀ x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I),
        T (FreeAlgebra.lift k (Sum.elim (Uq.E k q (RootDatum.rootLattice C))
            (Sum.elim (Uq.F k q (RootDatum.rootLattice C))
              (Sum.elim (fun j => Uq.K k q (RootDatum.rootLattice C) (single j 1))
                (fun j => Uq.K k q (RootDatum.rootLattice C) (single j (-1)))))) x) =
          FreeAlgebra.lift k (Sum.elim (Uq.E k q (RootDatum.rootLattice C))
            (Sum.elim (Uq.F k q (RootDatum.rootLattice C))
              (Sum.elim (fun j => Uq.K k q (RootDatum.rootLattice C) (single j 1))
                (fun j => Uq.K k q (RootDatum.rootLattice C) (single j (-1))))))
            (braidSubstInv k q hq C i x) := by
  have hσ : Function.Bijective (Uq.sigma k q (RootDatum.rootLattice C)) :=
    Function.Involutive.bijective fun x => Uq.sigma_sigma x
  have hb : Function.Bijective (Uq.braidHomConj k q hC hq i) :=
    hσ.comp ((Uq.bijective_braidHom hC hq i).comp hσ)
  exact ⟨AlgEquiv.ofBijective _ hb, fun x => (Uq.lift_braidSubstInv hC hq i x).symm⟩

/-- **`T'_{i,-1} = σ T''_{i,1} σ` in `U_q(𝔤)`.**  For a Cartan datum of finite type and `q` not
a root of unity there are a family of automorphisms `T_i` of `U_q(𝔤)` with the values of
Lusztig's `T''_{i,1}` on the generators, and an anti-automorphism `σ` that fixes the `E_j` and
the `F_j` and inverts the `K_μ`, such that the evaluation of a polynomial substituted by
`braidSubstInv` is the image under `σ ∘ T_i ∘ σ` of the evaluation of the polynomial. -/
theorem exists_lift_braidSubstInv_eq_sigma_braid_sigma (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    ∃ (T : I → Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C))
      (σ : Uq k q (RootDatum.rootLattice C) →ₗ[k] Uq k q (RootDatum.rootLattice C)),
      RootVectorSanity.IsBraidFamily k q C T ∧
      (∀ x y, σ (x * y) = σ y * σ x) ∧
      (∀ j, σ (Uq.E k q (RootDatum.rootLattice C) j) = Uq.E k q (RootDatum.rootLattice C) j) ∧
      (∀ j, σ (Uq.F k q (RootDatum.rootLattice C) j) = Uq.F k q (RootDatum.rootLattice C) j) ∧
      (∀ μ, σ (Uq.K k q (RootDatum.rootLattice C) μ) =
        Uq.K k q (RootDatum.rootLattice C) (-μ)) ∧
      ∀ (i : I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)),
        FreeAlgebra.lift k (Sum.elim (Uq.E k q (RootDatum.rootLattice C))
            (Sum.elim (Uq.F k q (RootDatum.rootLattice C))
              (Sum.elim (fun j => Uq.K k q (RootDatum.rootLattice C) (single j 1))
                (fun j => Uq.K k q (RootDatum.rootLattice C) (single j (-1))))))
            (braidSubstInv k q hq C i x) =
          σ (T i (σ (FreeAlgebra.lift k (Sum.elim (Uq.E k q (RootDatum.rootLattice C))
            (Sum.elim (Uq.F k q (RootDatum.rootLattice C))
              (Sum.elim (fun j => Uq.K k q (RootDatum.rootLattice C) (single j 1))
                (fun j => Uq.K k q (RootDatum.rootLattice C) (single j (-1)))))) x))) := by
  refine ⟨fun i => Uq.braid k q hC hq i, Uq.sigma k q (RootDatum.rootLattice C), ?_,
    Uq.sigma_mul, Uq.sigma_E, Uq.sigma_F, Uq.sigma_K, fun i x => Uq.lift_braidSubstInv hC hq i x⟩
  refine ⟨fun i μ => Uq.braid_K hC hq i μ, fun i => ?_, fun i => ?_, fun i j hji => ?_,
    fun i j hji => ?_⟩
  · rw [Uq.braid_E, Uq.braidE, if_pos rfl]
  · rw [Uq.braid_F, Uq.braidF, if_pos rfl]
  · rw [Uq.braid_E, Uq.braidE_eq_sum hq hji]
  · rw [Uq.braid_F, Uq.braidF_eq_sum hq hji]

/-- **`T'_{i,-1}` is the inverse of `T''_{i,1}` in `U_q(𝔤)`.**  For a Cartan datum of finite type
and `q` not a root of unity, let `T_i` be automorphisms of `U_q(𝔤)` with the values of Lusztig's
`T''_{i,1}` on the generators (they exist, and there is at most one such family).  Then the
evaluation at the generators `E_j`, `F_j`, `K_j`, `K_j⁻¹` of a polynomial substituted by
`braidSubstInv` is the image under the inverse of `T_i` of the evaluation of the polynomial. -/
theorem lift_braidSubstInv_eq_symm_of_isBraidFamily (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (T : I → Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C))
    (hT : RootVectorSanity.IsBraidFamily k q C T) (i : I)
    (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    FreeAlgebra.lift k (Sum.elim (Uq.E k q (RootDatum.rootLattice C))
        (Sum.elim (Uq.F k q (RootDatum.rootLattice C))
          (Sum.elim (fun j => Uq.K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => Uq.K k q (RootDatum.rootLattice C) (single j (-1))))))
        (braidSubstInv k q hq C i x) =
      (T i).symm (FreeAlgebra.lift k (Sum.elim (Uq.E k q (RootDatum.rootLattice C))
        (Sum.elim (Uq.F k q (RootDatum.rootLattice C))
          (Sum.elim (fun j => Uq.K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => Uq.K k q (RootDatum.rootLattice C) (single j (-1)))))) x) := by
  have hTi : T i = Uq.braid k q hC hq i := by
    have h : (T i : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)) =
        (Uq.braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k]
          Uq k q (RootDatum.rootLattice C)) := by
      refine Uq.hom_ext (fun j => ?_) (fun j => ?_) (fun μ => ?_)
      · rw [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, Uq.braid_E]
        by_cases hj : j = i
        · subst hj
          rw [hT.2.1 j, Uq.braidE, if_pos rfl]
        · rw [hT.2.2.2.1 i j hj, Uq.braidE_eq_sum hq hj]
      · rw [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, Uq.braid_F]
        by_cases hj : j = i
        · subst hj
          rw [hT.2.2.1 j, Uq.braidF, if_pos rfl]
        · rw [hT.2.2.2.2 i j hj, Uq.braidF_eq_sum hq hj]
      · rw [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, hT.1 i μ, Uq.braid_K]
    exact AlgEquiv.ext fun y => DFunLike.congr_fun h y
  rw [hTi]
  exact Uq.lift_braidSubstInv_eq_braid_symm hC hq i x

/-- **The braid relation.**  For a Cartan datum of finite type with two indices `i ≠ j`,
`a i j = a j i = -1`, and `q` not a root of unity, the substitutions satisfy
`T'_i T'_j T'_i = T'_j T'_i T'_j` after evaluation at the generators `E_l`, `F_l`, `K_l` and
`K_l⁻¹` of `U_q(𝔤)`: the relation of the braid group of type `A₂`. -/
theorem lift_braidSubstInv_braid_three (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1) (h' : C.cartan j i = -1)
    (hl : ∀ l : I, l = i ∨ l = j) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    FreeAlgebra.lift k (Sum.elim (Uq.E k q (RootDatum.rootLattice C))
        (Sum.elim (Uq.F k q (RootDatum.rootLattice C))
          (Sum.elim (fun l => Uq.K k q (RootDatum.rootLattice C) (single l 1))
            (fun l => Uq.K k q (RootDatum.rootLattice C) (single l (-1))))))
        (braidSubstInv k q hq C i (braidSubstInv k q hq C j (braidSubstInv k q hq C i x))) =
      FreeAlgebra.lift k (Sum.elim (Uq.E k q (RootDatum.rootLattice C))
        (Sum.elim (Uq.F k q (RootDatum.rootLattice C))
          (Sum.elim (fun l => Uq.K k q (RootDatum.rootLattice C) (single l 1))
            (fun l => Uq.K k q (RootDatum.rootLattice C) (single l (-1))))))
        (braidSubstInv k q hq C j (braidSubstInv k q hq C i (braidSubstInv k q hq C j x))) :=
  Uq.lift_braidSubstInv_braid_three hC hq hij h h' hl x

omit [Fintype I] [DecidableEq I] in
/-- **The braid relation in `U_q(𝔰𝔩₃)`**: `T'_0 T'_1 T'_0 = T'_1 T'_0 T'_1` for the substitutions
of type `A₂`, after evaluation at the generators of `U_q(𝔰𝔩₃)`, at every `q` that is not a root
of unity. -/
theorem lift_braidSubstInv_braid_typeA_two (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (x : FreeAlgebra k (Fin 2 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 2)) :
    FreeAlgebra.lift k (Sum.elim (Uq.E k q (RootDatum.rootLattice (CartanDatum.typeA 2)))
        (Sum.elim (Uq.F k q (RootDatum.rootLattice (CartanDatum.typeA 2)))
          (Sum.elim (fun l => Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA 2)) (single l 1))
            (fun l => Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA 2)) (single l (-1))))))
        (braidSubstInv k q hq (CartanDatum.typeA 2) 0 (braidSubstInv k q hq (CartanDatum.typeA 2) 1
          (braidSubstInv k q hq (CartanDatum.typeA 2) 0 x))) =
      FreeAlgebra.lift k (Sum.elim (Uq.E k q (RootDatum.rootLattice (CartanDatum.typeA 2)))
        (Sum.elim (Uq.F k q (RootDatum.rootLattice (CartanDatum.typeA 2)))
          (Sum.elim (fun l => Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA 2)) (single l 1))
            (fun l => Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA 2)) (single l (-1))))))
        (braidSubstInv k q hq (CartanDatum.typeA 2) 1 (braidSubstInv k q hq (CartanDatum.typeA 2) 0
          (braidSubstInv k q hq (CartanDatum.typeA 2) 1 x))) :=
  Uq.lift_braidSubstInv_braid_typeA_two hq x

end automorphism

section basis

open LusztigAlgebraB

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

omit [DecidableEq I] in
/-- In finite type the image of `x ↦ x⁺` is the positive part of the quantum group at
`v = q⁻¹`, the span of the products of the generators `E_i`: the map identifies `f` with the
positive part. -/
theorem range_toUqPos (hC : C.IsFiniteType) :
    LinearMap.range (toUqPos C).toLinearMap =
      Uq.posSub LusztigFree.vParameter (RootDatum.rootLattice C) :=
  range_toUq hC

/-- In finite type, every ordered product of divided powers of the root vectors of a reduced
word is the image of an element of `f`: each exponent vector gives a PBW monomial. -/
theorem exists_toUqPos_eq_prod (hC : C.IsFiniteType) :
    ∀ {u : List I}, C.IsReducedWord u → ∀ c : Fin u.length → ℕ, ∃ x : LusztigAlgebraB C,
      toUqPos C x =
        (List.ofFn fun r : Fin u.length =>
          dividedPowerB ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ ^ C.d (u.get r))
            (rootVectorInv (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
              inv_mk0_X_pow_ne_one C
              (Uq.E (RatFunc ℚ) _ (RootDatum.rootLattice C))
              (Uq.F (RatFunc ℚ) _ (RootDatum.rootLattice C))
              (fun j => Uq.K (RatFunc ℚ) _ (RootDatum.rootLattice C) (Finsupp.single j 1))
              (fun j => Uq.K (RatFunc ℚ) _ (RootDatum.rootLattice C) (Finsupp.single j (-1)))
              u r)
            (c r)).prod := by
  intro u
  induction u with
  | nil =>
    intro _ c
    exact ⟨1, by rw [map_one]; rfl⟩
  | cons i u ih =>
    intro hu c
    obtain ⟨x', hx'⟩ := ih (CartanDatum.IsReducedWord.of_append_right C (u := [i]) hu)
      fun r => c r.succ
    have hmem : x' ∈ pbwMonomials C u := (mem_pbwMonomials_iff_single hC u x').mpr ⟨_, hx'⟩
    refine ⟨dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (theta C i) (c 0) * braidInv hC i x', ?_⟩
    have h := toUq_dividedPower_theta_mul_braidInv hC i (c 0)
      (derRight_eq_zero_of_mem_pbwMonomials hC hu hmem)
    rw [Uq.prod_dividedPower_rootVectorInv_cons hC inv_mk0_X_pow_ne_one i u c, ← hx']
    exact h

/-- **Each exponent vector gives exactly one PBW monomial.**  In finite type, for a reduced
word `u = (i_1, …, i_N)` and exponents `c_1, …, c_N`, exactly one element of `f` is sent by
`x ↦ x⁺` to the ordered product
`E_{i_1}^(c_1) T'_{i_1,-1}(E_{i_2}^(c_2)) ⋯` of the divided powers of the root vectors of `u`:
transporting the monomials from the quantum group to `f` involves no choice and loses none. -/
theorem existsUnique_toUqPos_eq_prod (hC : C.IsFiniteType) {u : List I}
    (hu : C.IsReducedWord u) (c : Fin u.length → ℕ) :
    ∃! x : LusztigAlgebraB C, toUqPos C x =
      (List.ofFn fun r : Fin u.length =>
        dividedPowerB ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ ^ C.d (u.get r))
          (rootVectorInv (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
            inv_mk0_X_pow_ne_one C
            (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ (RootDatum.rootLattice C))
            (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ (RootDatum.rootLattice C))
            (fun i => Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))
            (fun i => Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
              (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) u r) (c r)).prod := by
  obtain ⟨x, hx⟩ := exists_toUqPos_eq_prod hC hu c
  simp only [LatticeDatum.rootLattice_root, ← Finsupp.single_neg]
  exact ⟨x, hx, fun y hy => LusztigPBWSanity.toUqPos_injective C (hy.trans hx.symm)⟩

/-- In finite type, the square length of a PBW monomial of a reduced word has an expansion in
`1 + q ℤ[[q]]`: it is a product of factors `(1 - q_i ^ (2 s))⁻¹`. -/
theorem isOnePlusExpansion_form_self_of_mem_pbwMonomials (hC : C.IsFiniteType) {u : List I}
    (hu : C.IsReducedWord u) {p : LusztigAlgebraB C} (hp : p ∈ pbwMonomials C u) :
    IsOnePlusExpansion (form C p p) := by
  obtain ⟨c, hc⟩ := exists_form_self_of_mem_pbwMonomials hC hu hp
  rw [hc]
  refine isOnePlusExpansion_prod _ _ fun r _ => isOnePlusExpansion_prod _ _ fun s _ => ?_
  rw [← pow_mul]
  exact isOnePlusExpansion_inv_one_sub_X_pow
    (Nat.mul_ne_zero (C.d_pos _).ne' (by omega))

/-- In finite type, the PBW monomials of a reduced word are almost orthonormal for Lusztig's
form: two distinct ones are orthogonal, and each has square length in `1 + q ℤ[[q]]`. -/
theorem isAlmostOrthonormal_pbwMonomials (hC : C.IsFiniteType) {u : List I}
    (hu : C.IsReducedWord u) : IsAlmostOrthonormal C (pbwMonomials C u) := by
  intro p hp p' hp'
  by_cases h : p = p'
  · subst h
    rw [if_pos rfl]
    exact isOnePlusExpansion_form_self_of_mem_pbwMonomials hC hu hp
  · refine ⟨0, ?_⟩
    rw [form_eq_zero_of_mem_pbwMonomials hC hu hp hp' h, if_neg h]
    simp

/-- In finite type, the PBW monomials of a reduced word are linearly independent. -/
theorem linearIndependent_pbwMonomials (hC : C.IsFiniteType) {u : List I}
    (hu : C.IsReducedWord u) :
    LinearIndependent (RatFunc ℚ) (fun p : pbwMonomials C u => (p : LusztigAlgebraB C)) := by
  refine LinearMap.linearIndependent_of_isOrthoᵢ (B := form C) ?_ ?_
  · intro p p' hne
    exact form_eq_zero_of_mem_pbwMonomials hC hu p.2 p'.2 fun h => hne (Subtype.ext h)
  · intro p
    exact (isOnePlusExpansion_form_self_of_mem_pbwMonomials hC hu p.2).ne_zero

/-- **The PBW theorem for `f`.**  In finite type, the PBW monomials of a reduced word of the
longest element of the Weyl group form a basis of `f` over `ℚ(q)`. -/
theorem linearIndependent_and_span_pbwMonomials (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) :
    LinearIndependent (RatFunc ℚ) (fun p : pbwMonomials C w => (p : LusztigAlgebraB C)) ∧
      Submodule.span (RatFunc ℚ) (pbwMonomials C w) = ⊤ :=
  ⟨linearIndependent_pbwMonomials hC hw.1, span_pbwMonomials hC hw⟩

/-- In finite type, the PBW monomials of a reduced word lie in the integral form `A_f`, the
`ℤ[q, q⁻¹]`-subalgebra of `f` generated by the divided powers `θ_i^(n)`. -/
theorem pbwMonomials_subset_integralForm (hC : C.IsFiniteType) {u : List I}
    (hu : C.IsReducedWord u) : pbwMonomials C u ⊆ integralForm C :=
  fun _ hp => mem_integralForm_of_mem_pbwMonomials hC hu hp

/-- **The PBW basis of the integral form.**  In finite type, the PBW monomials of a reduced word
of the longest element of the Weyl group form a basis of the integral form `A_f` over
`ℤ[q, q⁻¹]`: they are linearly independent and their `ℤ[q, q⁻¹]`-span is `A_f`. -/
theorem linearIndependent_and_span_laurent_pbwMonomials (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) :
    LinearIndependent (laurentSubalgebra ℤ ℚ)
        (fun p : pbwMonomials C w => (p : LusztigAlgebraB C)) ∧
      Submodule.span (laurentSubalgebra ℤ ℚ) (pbwMonomials C w) =
        Subalgebra.toSubmodule (integralForm C) :=
  ⟨(linearIndependent_pbwMonomials hC hw.1).restrict_scalars' (laurentSubalgebra ℤ ℚ),
    span_laurent_pbwMonomials hC hw⟩

end basis

end LusztigPBWSanity

end QuantumGroup
