/-
Tests for the monomials `e_h(n)`, the quantum group `U_√h` and the submodule `X_h`.
-/
import Canon.QuantumGroup.UhCore
import Canon.QuantumGroup.UhCartan.Sanity
import Canon.Hadic.Basic.Sanity
import Canon.Hadic.Convergent.Sanity
import Canon.Lemmas.Hadic.ConvergentSpanBasis
import Canon.Lemmas.QuantumGroup.CoreWordIndependence
import Canon.Lemmas.QuantumGroup.PBW
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.HadicPBW.SqrtBaseChange
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.RootVectorValues
import Canon.Lemmas.QuantumGroup.UhExp
import Canon.Lemmas.QuantumGroup.OrderedSpan
import Canon.Lemmas.QuantumGroup.UhRootVectorTriple
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.ReducedWord

/-!
# Tests for `e_h(n)`, `U_√h` and `X_h`

* The monomials `e_h(n)`: `e_h(0) = 1`; without root vectors they are the Cartan monomials; for a
  one-letter word `e_h(m, p, n) = F^(m) K^m H^p E^(n)`, and the monomials with one entry `1` are
  `F K`, `H_α` and `E`; in the vector representation of rank one `F K H_α E` acts by the matrix
  with the one entry `d q^d`, which shows the place of `K`; in type `A₂` the factor `K_(n₁)` is
  formed with the roots of the word.
* The longest word `[0, 1, 0]` of type `A₂`: at its third root, the simple root `α_1`, the root
  vectors are the generators `E_1` and `F_1`; the monomial with `n₁ = n₃ = (1, 0, 1)` is
  `F_1 F_0 K_0 K_1 E_1 E_0`, the products being taken in the reverse order of the roots; the
  vector representation tells this order from the other one.
* The algebra `U_√h`: it has the universal property of the completed extension of scalars of
  `U_h`, the member of the family at the constant parameter `1/2`, along `h ↦ X ^ 2`; the
  relation between `E_i` and `F_i` holds at `v_i = e^{d_i X² / 2}`; in the vector representation
  of rank one `K_i` acts by `e^{± d_i X² / 2}`, with linear coefficient `0` and quadratic
  coefficient `d_i / 2`.
* The submodule `X_h`: it contains `1`, the scaled monomials, `√h H_α`, `√h E` and `√h F K`, and
  every `K_γ`, hence the `K_i^{±1}` and `K_(±2ρ)`; in rank one its elements act on the vector
  representation by scalar matrices modulo `X`, so that `E` and `H` are not in it.
* The choice of the word: in every finite type all longest reduced words give the same `X_h`, over
  a field of characteristic zero; over every `ℚ`-algebra this is shown in type `A₂` and for the
  words `[i, j]` and `[j, i]` of two orthogonal simple roots.
* For a longest reduced word the scaled monomials are a topological basis of `X_h`, and the
  stability principle holds: a linear map that respects `V_h` respects `X_h`.  The module `X_h` is
  not closed in `U_√h`: the sum of the series `∑ (√h H_α)^m` lies in its closure only.
* The diagonal part of the universal R-matrix and its inverse lie in the closure of `X_h ⊗ X_h`.
-/

namespace QuantumGroup

namespace UhCoreSanity

open PowerSeries UhB

section General

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

omit [DecidableEq I] in
/-- The root of a one-letter word is the simple root of its letter. -/
theorem wordRoot_singleton (i : I) (r : Fin 1) :
    C.wordRoot [i] r = Finsupp.single i 1 := by
  have hr : r = 0 := Subsingleton.elim _ _
  subst hr
  simp [CartanDatum.wordRoot, CartanDatum.wordProd]

/-- With no root vectors, `e_h(0, p, 0)` is the Cartan monomial `H^p`, for every word. -/
theorem pbwElement_cartan (w : List I) (p : I →₀ ℕ) :
    pbwElement k C t w (0, p, 0) = cartanMonomial k C t p := by
  have hE : pbwDividedE (UhB.q k t) C (UhB.E k C t) (UhB.F k C t)
      (fun i => (UhB.K k C t i : UhB k C t))
      (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w 0 = 1 := by
    simp [pbwDividedE, dividedPower_zero, List.ofFn_const]
  have hF : pbwDividedF (UhB.q k t) C (UhB.E k C t) (UhB.F k C t)
      (fun i => (UhB.K k C t i : UhB k C t))
      (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w 0 = 1 := by
    simp [pbwDividedF, dividedPower_zero, List.ofFn_const]
  simp only [pbwElement, hE, hF, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    UhCartanSanity.rootK_zero, Units.val_one, mul_one, one_mul]

/-- With the one family `n₃`, `e_h(0, 0, n₃)` is the ordered monomial `E^(n₃)`. -/
theorem pbwElement_E (w : List I) (n : Fin w.length → ℕ) :
    pbwElement k C t w (0, 0, n) =
      pbwDividedE (UhB.q k t) C (UhB.E k C t) (UhB.F k C t) (fun i => (UhB.K k C t i : UhB k C t))
        (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w n := by
  have hF : pbwDividedF (UhB.q k t) C (UhB.E k C t) (UhB.F k C t)
      (fun i => (UhB.K k C t i : UhB k C t))
      (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w 0 = 1 := by
    simp [pbwDividedF, dividedPower_zero, List.ofFn_const]
  simp only [pbwElement, hF, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    UhCartanSanity.rootK_zero, Units.val_one, UhCartanSanity.cartanMonomial_zero, mul_one, one_mul]

/-- With the one family `n₁`, `e_h(n₁, 0, 0) = F^(n₁) K_(n₁)`, where `K_(n₁) = K_γ` for the sum
`γ` of the roots of the word with the multiplicities `n₁`. -/
theorem pbwElement_F (w : List I) (m : Fin w.length → ℕ) :
    pbwElement k C t w (m, 0, 0) =
      pbwDividedF (UhB.q k t) C (UhB.E k C t) (UhB.F k C t) (fun i => (UhB.K k C t i : UhB k C t))
          (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w m *
        (rootK k C t (∑ r, m r • C.wordRoot w r) : UhB k C t) := by
  have hE : pbwDividedE (UhB.q k t) C (UhB.E k C t) (UhB.F k C t)
      (fun i => (UhB.K k C t i : UhB k C t))
      (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w 0 = 1 := by
    simp [pbwDividedE, dividedPower_zero, List.ofFn_const]
  simp only [pbwElement, hE, UhCartanSanity.cartanMonomial_zero, mul_one]

/-- `e_h(0) = 1`, for every word. -/
theorem pbwElement_zero (w : List I) : pbwElement k C t w (0, 0, 0) = 1 := by
  rw [pbwElement_cartan, UhCartanSanity.cartanMonomial_zero]

/-- For the empty word `e_h(n)` is the Cartan monomial `H^(n₂)`. -/
theorem pbwElement_nil (n : (Fin 0 → ℕ) × (I →₀ ℕ) × (Fin 0 → ℕ)) :
    pbwElement k C t [] n = cartanMonomial k C t n.2.1 := by
  have h0 : n = (0, n.2.1, 0) :=
    Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (Subsingleton.elim _ _))
  rw [h0]
  exact pbwElement_cartan k C t [] n.2.1

/-- For a one-letter word `[i]`, `e_h(m, p, n) = F_i^(m) K_i^m H^p E_i^(n)`, with the divided
powers taken at `q_i = q ^ d_i`. -/
theorem pbwElement_singleton (i : I) (n : (Fin 1 → ℕ) × (I →₀ ℕ) × (Fin 1 → ℕ)) :
    pbwElement k C t [i] n =
      dividedPowerB (UhB.q k t ^ C.d i) (F k C t i) (n.1 0) *
        ((K k C t i ^ n.1 0 : (UhB k C t)ˣ) : UhB k C t) *
        cartanMonomial k C t n.2.1 *
        dividedPowerB (UhB.q k t ^ C.d i) (E k C t i) (n.2.2 0) := by
  have h0 : (∑ r : Fin 1, n.1 r • C.wordRoot [i] r) = Finsupp.single i ((n.1 0 : ℕ) : ℤ) := by
    rw [Fin.sum_univ_one, wordRoot_singleton, Finsupp.smul_single, nsmul_eq_mul, mul_one]
  have h1 : pbwElement k C t [i] n =
      pbwDividedF (UhB.q k t) C (UhB.E k C t) (UhB.F k C t) (fun i => (UhB.K k C t i : UhB k C t))
          (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) [i] n.1 *
        (rootK k C t (∑ r : Fin 1, n.1 r • C.wordRoot [i] r) : UhB k C t) *
        cartanMonomial k C t n.2.1 *
        pbwDividedE (UhB.q k t) C (UhB.E k C t) (UhB.F k C t) (fun i => (UhB.K k C t i : UhB k C t))
          (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) [i] n.2.2 :=
    rfl
  rw [h1, h0, UhCartanSanity.rootK_single_zsmul, zpow_natCast, pbwDividedE_singleton,
    pbwDividedF_singleton]

/-- The monomial of a one-letter word with the one entry `n₁ = 1` is `F_i K_i`. -/
theorem pbwElement_singleton_F (i : I) :
    pbwElement k C t [i] (fun _ => 1, 0, fun _ => 0) = F k C t i * (K k C t i : UhB k C t) := by
  rw [pbwElement_singleton]
  simp [dividedPower_zero, dividedPower_one, UhCartanSanity.cartanMonomial_zero]

/-- The monomial with the one entry `n₂ = e_j` is the Cartan element `H_(α_j) = d_j • H_j` of the
simple root. -/
theorem pbwElement_cartan_single (w : List I) (j : I) :
    pbwElement k C t w (0, Finsupp.single j 1, 0) = C.d j • H k C t j := by
  rw [pbwElement_cartan, UhCartanSanity.cartanMonomial_single, pow_one]

/-- The monomial of a one-letter word with the one entry `n₃ = 1` is `E_i`. -/
theorem pbwElement_singleton_E (i : I) :
    pbwElement k C t [i] (fun _ => 0, 0, fun _ => 1) = E k C t i := by
  rw [pbwElement_singleton]
  simp [dividedPower_zero, dividedPower_one, UhCartanSanity.cartanMonomial_zero]

end General

section TypeA2

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : k⟦X⟧)

open CartanDatum in
/-- In type `A₂` the roots of the word `[0, 1]` are `α_0` and `α_0 + α_1`.  The monomial with the
one entry `n₁ = (0, 1)` is `F_γ K_0 K_1`, where `F_γ = F_1 F_0 - q F_0 F_1` is the root vector of
`γ = α_0 + α_1`: the factor `K_(n₁)` is formed with the roots of the word, not with the simple
roots of its letters. -/
theorem typeA2_pbwElement :
    pbwElement k (typeA 2) t [0, 1] (![0, 1], 0, ![0, 0]) =
      (F k (typeA 2) t 1 * F k (typeA 2) t 0 -
          ((q k t : (k⟦X⟧)ˣ) : k⟦X⟧) • (F k (typeA 2) t 0 * F k (typeA 2) t 1)) *
        ((K k (typeA 2) t 0 : UhB k (typeA 2) t) * (K k (typeA 2) t 1 : UhB k (typeA 2) t)) := by
  have hr : (typeA 2).wordRoot [0, 1] (1 : Fin 2) = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    have h := RankTwo.wordProd_single_one (typeA 2) [0]
    have e : RankTwo.evalWord (typeA 2) [0] (0, 1) = (1, 1) := by decide
    rw [e] at h
    simpa [wordRoot] using h
  have h0 : (∑ r : Fin 2, (![0, 1] : Fin 2 → ℕ) r • (typeA 2).wordRoot [0, 1] r) =
      Finsupp.single 0 1 + Finsupp.single 1 1 := by
    rw [Fin.sum_univ_two, hr]
    simp
  have h1 : pbwElement k (typeA 2) t [0, 1] (![0, 1], 0, ![0, 0]) =
      pbwDividedF (UhB.q k t) (typeA 2) (UhB.E k (typeA 2) t) (UhB.F k (typeA 2) t)
          (fun i => (UhB.K k (typeA 2) t i : UhB k (typeA 2) t))
          (fun i => ((UhB.K k (typeA 2) t i)⁻¹ : (UhB k (typeA 2) t)ˣ)) [0, 1] ![0, 1] *
        (rootK k (typeA 2) t
          (∑ r : Fin 2, (![0, 1] : Fin 2 → ℕ) r • (typeA 2).wordRoot [0, 1] r) :
          UhB k (typeA 2) t) *
        cartanMonomial k (typeA 2) t 0 *
        pbwDividedE (UhB.q k t) (typeA 2) (UhB.E k (typeA 2) t) (UhB.F k (typeA 2) t)
          (fun i => (UhB.K k (typeA 2) t i : UhB k (typeA 2) t))
          (fun i => ((UhB.K k (typeA 2) t i)⁻¹ : (UhB k (typeA 2) t)ˣ)) [0, 1] ![0, 0] :=
    rfl
  have hd : (typeA 2).d 0 = 1 := rfl
  rw [h1, h0, UhCartanSanity.rootK_add, UhCartanSanity.rootK_single,
    UhCartanSanity.rootK_single, UhCartanSanity.cartanMonomial_zero, pbwDividedE_pair,
    pbwDividedF_pair, rootVectorF_pair_of_cartan_eq_neg_one _ _ _ _ _ (by decide) (by decide), hd]
  simp [dividedPower_zero, dividedPower_one]

open CartanDatum in
/-- In type `A₂` the roots of the longest word `[0, 1, 0]` are `α_0`, `α_0 + α_1` and the simple
root `α_1`, at a position whose letter is `0`. -/
theorem typeA2_wordRoot :
    (typeA 2).wordRoot [0, 1, 0] (0 : Fin 3) = Finsupp.single 0 1 ∧
      (typeA 2).wordRoot [0, 1, 0] (1 : Fin 3) = Finsupp.single 0 1 + Finsupp.single 1 1 ∧
      (typeA 2).wordRoot [0, 1, 0] (2 : Fin 3) = Finsupp.single 1 1 := by
  refine ⟨wordRoot_zero _ 0 [1, 0], ?_, ?_⟩
  · have h := RankTwo.wordProd_single_one (typeA 2) [0]
    have e : RankTwo.evalWord (typeA 2) [0] (0, 1) = (1, 1) := by decide
    rw [e] at h
    simpa [wordRoot] using h
  · have h := RankTwo.wordProd_single_zero (typeA 2) [0, 1]
    have e : RankTwo.evalWord (typeA 2) [0, 1] (1, 0) = (0, 1) := by decide
    rw [e] at h
    simpa [wordRoot] using h

open CartanDatum in
/-- At a simple root the root vector is the generator, whatever the word: for the longest word
`[0, 1, 0]` of type `A₂`, whose third root is `α_1`, the monomials with the one entry `1` at the
third position are `E_1` and `F_1 K_1`, although the letter at that position is `0`. -/
theorem typeA2_pbwElement_simple :
    pbwElement k (typeA 2) t [0, 1, 0] (0, 0, ![0, 0, 1]) = E k (typeA 2) t 1 ∧
      pbwElement k (typeA 2) t [0, 1, 0] (![0, 0, 1], 0, 0) =
        F k (typeA 2) t 1 * (K k (typeA 2) t 1 : UhB k (typeA 2) t) := by
  have hK : (∑ r : Fin ([0, 1, 0] : List (Fin 2)).length,
      (![0, 0, 1] : Fin 3 → ℕ) r • (typeA 2).wordRoot [0, 1, 0] r) = Finsupp.single 1 1 := by
    refine (Fin.sum_univ_three _).trans ?_
    rw [(typeA2_wordRoot).2.2]
    simp
  constructor
  · rw [pbwElement_E, pbwDividedE_triple,
      rootVectorE_triple_K k (typeA 2) t (by decide) (by decide) (by decide)]
    simp [dividedPower_zero, dividedPower_one]
  · rw [pbwElement_F, pbwDividedF_triple,
      rootVectorF_triple_K k (typeA 2) t (by decide) (by decide) (by decide), hK,
      UhCartanSanity.rootK_single]
    simp [dividedPower_zero, dividedPower_one]

open CartanDatum in
/-- The products are taken in the reverse order of the roots.  For the longest word `[0, 1, 0]`
of type `A₂`, with roots `γ₁ = α_0`, `γ₂ = α_0 + α_1`, `γ₃ = α_1`, the monomial with
`n₁ = n₃ = (1, 0, 1)` is `F_(γ₃) F_(γ₁) K_(γ₁ + γ₃) E_(γ₃) E_(γ₁) = F_1 F_0 K_0 K_1 E_1 E_0`. -/
theorem typeA2_pbwElement_reverse :
    pbwElement k (typeA 2) t [0, 1, 0] (![1, 0, 1], 0, ![1, 0, 1]) =
      F k (typeA 2) t 1 * F k (typeA 2) t 0 *
        ((K k (typeA 2) t 0 : UhB k (typeA 2) t) * (K k (typeA 2) t 1 : UhB k (typeA 2) t)) *
        (E k (typeA 2) t 1 * E k (typeA 2) t 0) := by
  have hK : (∑ r : Fin ([0, 1, 0] : List (Fin 2)).length,
      (![1, 0, 1] : Fin 3 → ℕ) r • (typeA 2).wordRoot [0, 1, 0] r) =
      Finsupp.single 0 1 + Finsupp.single 1 1 := by
    refine (Fin.sum_univ_three _).trans ?_
    rw [(typeA2_wordRoot).1, (typeA2_wordRoot).2.2]
    simp
  have h1 : pbwElement k (typeA 2) t [0, 1, 0] (![1, 0, 1], 0, ![1, 0, 1]) =
      pbwDividedF (UhB.q k t) (typeA 2) (UhB.E k (typeA 2) t) (UhB.F k (typeA 2) t)
          (fun i => (UhB.K k (typeA 2) t i : UhB k (typeA 2) t))
          (fun i => ((UhB.K k (typeA 2) t i)⁻¹ : (UhB k (typeA 2) t)ˣ)) [0, 1, 0] ![1, 0, 1] *
        (rootK k (typeA 2) t
          (∑ r : Fin ([0, 1, 0] : List (Fin 2)).length,
            (![1, 0, 1] : Fin 3 → ℕ) r • (typeA 2).wordRoot [0, 1, 0] r) :
          UhB k (typeA 2) t) *
        cartanMonomial k (typeA 2) t 0 *
        pbwDividedE (UhB.q k t) (typeA 2) (UhB.E k (typeA 2) t) (UhB.F k (typeA 2) t)
          (fun i => (UhB.K k (typeA 2) t i : UhB k (typeA 2) t))
          (fun i => ((UhB.K k (typeA 2) t i)⁻¹ : (UhB k (typeA 2) t)ˣ)) [0, 1, 0] ![1, 0, 1] :=
    rfl
  rw [h1, hK, UhCartanSanity.rootK_add, UhCartanSanity.rootK_single,
    UhCartanSanity.rootK_single, UhCartanSanity.cartanMonomial_zero, pbwDividedE_triple,
    pbwDividedF_triple, rootVectorE_triple_K k (typeA 2) t (by decide) (by decide) (by decide),
    rootVectorF_triple_K k (typeA 2) t (by decide) (by decide) (by decide)]
  simp [dividedPower_zero, dividedPower_one]

open CartanDatum in
/-- The order of the products, seen in the vector representation of type `A₂`.  For the word
`[0, 1, 0]` the monomial with `n₁ = (1, 0, 1)` is `F_1 F_0 K_0 K_1`, which acts by the matrix
with the one entry `q` at the place `(2, 0)`, and the monomial with `n₃ = (1, 0, 1)` is
`E_1 E_0`, which acts by `0`; the products in the other order, `F_0 F_1` and `E_0 E_1`, act by
`0` and by a matrix unit. -/
theorem vectorRepA2_pbwElement :
    vectorRepA2 k t (pbwElement k (typeA 2) t [0, 1, 0] (![1, 0, 1], 0, 0)) =
        Matrix.single 2 0 ((q k t : (k⟦X⟧)ˣ) : k⟦X⟧) ∧
      vectorRepA2 k t (pbwElement k (typeA 2) t [0, 1, 0] (0, 0, ![1, 0, 1])) = 0 := by
  have hF : pbwElement k (typeA 2) t [0, 1, 0] (![1, 0, 1], 0, 0) =
      F k (typeA 2) t 1 * F k (typeA 2) t 0 *
        ((K k (typeA 2) t 0 : UhB k (typeA 2) t) * (K k (typeA 2) t 1 : UhB k (typeA 2) t)) := by
    have hK : (∑ r : Fin ([0, 1, 0] : List (Fin 2)).length,
        (![1, 0, 1] : Fin 3 → ℕ) r • (typeA 2).wordRoot [0, 1, 0] r) =
        Finsupp.single 0 1 + Finsupp.single 1 1 := by
      refine (Fin.sum_univ_three _).trans ?_
      rw [(typeA2_wordRoot).1, (typeA2_wordRoot).2.2]
      simp
    rw [pbwElement_F, pbwDividedF_triple,
      rootVectorF_triple_K k (typeA 2) t (by decide) (by decide) (by decide), hK,
      UhCartanSanity.rootK_add, UhCartanSanity.rootK_single, UhCartanSanity.rootK_single]
    simp [dividedPower_zero, dividedPower_one]
  have hE : pbwElement k (typeA 2) t [0, 1, 0] (0, 0, ![1, 0, 1]) =
      E k (typeA 2) t 1 * E k (typeA 2) t 0 := by
    rw [pbwElement_E, pbwDividedE_triple,
      rootVectorE_triple_K k (typeA 2) t (by decide) (by decide) (by decide)]
    simp [dividedPower_zero, dividedPower_one]
  constructor
  · rw [hF, map_mul, map_mul, vectorRepA2_F_one, vectorRepA2_F_zero,
      Matrix.single_mul_single_same, mul_one, vectorRepA2_K_zero_mul_K_one]
    ext a b
    rw [Matrix.mul_diagonal]
    fin_cases a <;> fin_cases b <;> simp [Matrix.single]
  · rw [hE, map_mul, vectorRepA2_E_one, vectorRepA2_E_zero]
    exact Matrix.single_mul_single_of_ne (1 : k⟦X⟧) (1 : Fin 3) (2 : Fin 3) (0 : Fin 3)
      (by decide) (1 : k⟦X⟧)

end TypeA2

section RankOne

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} [DecidableEq I] [Subsingleton I]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- In the vector representation of rank one, the monomial `e_h(1, 1, 1) = F K H_α E` of the
one-letter word is the matrix with the one entry `d q^d`, at the second diagonal place: the
factor `K` stands to the right of `F`. -/
theorem rankOneRep_pbwElement (i : I) :
    rankOneRep k C t (pbwElement k C t [i] (fun _ => 1, Finsupp.single i 1, fun _ => 1)) =
      !![0, 0; 0, (C.d i : k⟦X⟧) * ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧)] := by
  rw [pbwElement_singleton, dividedPower_one, dividedPower_one, pow_one, map_mul, map_mul,
    map_mul, rankOneRep_F, rankOneRep_K, rankOneRep_E, UhCartanSanity.rankOneRep_cartanMonomial]
  ext a b : 1
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm, Matrix.vecMul_diagonal]

end RankOne

/-! ### The algebra `U_√h` -/

section Sqrt

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I)

/-- **`U_√h` is the completed extension of scalars of `U_h` along `h ↦ X ^ 2`.**  Let `U_h` be
the member of the family of `h`-adic quantum groups at the constant parameter `1/2`, which is the
quantum group of Habiro and Lê at `v = e^{h/2}`, and let `σ` be the expansion `p(X) ↦ p(X ^ 2)`
of power series, which substitutes `X ^ 2` for `h`.  There is a ring homomorphism
`Θ : U_h → U_√h` that is semilinear over `σ` and preserves the generators `E_i`, `F_i`, `H_i`,
and every ring homomorphism from `U_h` to a complete `k⟦X⟧`-algebra that is semilinear over `σ`
factors through `Θ` by exactly one homomorphism of `k⟦X⟧`-algebras.  This is the universal
property of the completion of `U_h ⊗ k⟦√h⟧`, the tensor product being taken over `k⟦h⟧`. -/
theorem exists_ringHom_uhSqrt_universal :
    ∃ Θ : UhB k C ((2⁻¹ : ℚ) • (1 : k⟦X⟧)) →+* UhSqrt k C,
      (∀ (r : k⟦X⟧) (u : UhB k C ((2⁻¹ : ℚ) • (1 : k⟦X⟧))),
        Θ (r • u) = expand 2 two_ne_zero r • Θ u) ∧
      (∀ i, Θ (E k C _ i) = (E k C _ i : UhSqrt k C)) ∧
      (∀ i, Θ (F k C _ i) = (F k C _ i : UhSqrt k C)) ∧
      (∀ i, Θ (H k C _ i) = (H k C _ i : UhSqrt k C)) ∧
      ∀ {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]
        (Ψ : UhB k C ((2⁻¹ : ℚ) • (1 : k⟦X⟧)) →+* B),
        (∀ (r : k⟦X⟧) (u : UhB k C ((2⁻¹ : ℚ) • (1 : k⟦X⟧))),
          Ψ (r • u) = expand 2 two_ne_zero r • Ψ u) →
        ∃! φ : UhSqrt k C →ₐ[k⟦X⟧] B, ∀ u, φ (Θ u) = Ψ u :=
  exists_ringHom_expand_universal C _ (by
    rw [UhSqrt.parameter, map_rat_smul, map_one, mul_smul_comm, mul_one])

/-- In `U_√h` the relation between `E_i` and `F_i` is that of `U_h` at `v = e^{h/2}` with
`h = X ^ 2`: `(v_i - v_i⁻¹) (E_i F_i - F_i E_i) = K_i - K_i⁻¹`, where `v_i = e^{d_i X² / 2}`. -/
theorem uhSqrt_smul_E_mul_F_sub (i : I) :
    ((exp k).subst ((C.d i : k⟦X⟧) * (2⁻¹ : ℚ) • (X : k⟦X⟧) ^ 2) -
          (exp k).subst (-((C.d i : k⟦X⟧) * (2⁻¹ : ℚ) • (X : k⟦X⟧) ^ 2))) •
        (E k C _ i * F k C _ i - F k C _ i * E k C _ i : UhSqrt k C) =
      ((K k C _ i : (UhSqrt k C)ˣ) : UhSqrt k C) -
        (((K k C _ i)⁻¹ : (UhSqrt k C)ˣ) : UhSqrt k C) := by
  have h := smul_E_mul_F_sub k C (UhSqrt.parameter k) i
  rw [q_pow_val, q_pow_inv_val] at h
  have e : (X : k⟦X⟧) * (C.d i • UhSqrt.parameter k) =
      (C.d i : k⟦X⟧) * (2⁻¹ : ℚ) • (X : k⟦X⟧) ^ 2 := by
    rw [UhSqrt.parameter, nsmul_eq_mul, pow_two, mul_left_comm, mul_smul_comm]
  rw [e] at h
  exact h

variable [Subsingleton I]

/-- In the vector representation of rank one, the generator `K_i` of `U_√h` is the diagonal
matrix with entries `e^{d_i X² / 2}` and `e^{-d_i X² / 2}`: it is `e^{d_i h H_i / 2}` for
`h = X ^ 2`. -/
theorem rankOneRep_uhSqrt_K (i : I) :
    rankOneRep k C _ ((K k C _ i : (UhSqrt k C)ˣ) : UhSqrt k C) =
      !![(exp k).subst ((C.d i : k⟦X⟧) * (2⁻¹ : ℚ) • (X : k⟦X⟧) ^ 2), 0;
        0, (exp k).subst (-((C.d i : k⟦X⟧) * (2⁻¹ : ℚ) • (X : k⟦X⟧) ^ 2))] := by
  have e : (X : k⟦X⟧) * (C.d i • UhSqrt.parameter k) =
      (C.d i : k⟦X⟧) * (2⁻¹ : ℚ) • (X : k⟦X⟧) ^ 2 := by
    rw [UhSqrt.parameter, nsmul_eq_mul, pow_two, mul_left_comm, mul_smul_comm]
  rw [rankOneRep_K, q_pow_val, q_pow_inv_val, e]

/-- The generator `K_i` of `U_√h` has no term of degree one in `X = √h`: in the vector
representation of rank one the linear coefficient of its first diagonal entry is `0`. -/
theorem coeff_one_rankOneRep_uhSqrt_K (i : I) :
    coeff 1 (rankOneRep k C _ ((K k C _ i : (UhSqrt k C)ˣ) : UhSqrt k C) 0 0) = 0 := by
  rw [rankOneRep_K]
  simp only [Matrix.of_apply, Matrix.cons_val_zero]
  rw [← zpow_natCast, coeff_one_q_zpow]
  simp [UhSqrt.parameter]

/-- The generator `K_i` of `U_√h` is `1 + d_i h H_i / 2 + ⋯` with `h = X ^ 2`: in the vector
representation of rank one the quadratic coefficient of its first diagonal entry is
`d_i / 2`. -/
theorem coeff_two_rankOneRep_uhSqrt_K (i : I) :
    coeff 2 (rankOneRep k C _ ((K k C _ i : (UhSqrt k C)ˣ) : UhSqrt k C) 0 0) =
      (C.d i : k) * algebraMap ℚ k 2⁻¹ := by
  rw [rankOneRep_uhSqrt_K]
  simp only [Matrix.of_apply, Matrix.cons_val_zero]
  have e : (C.d i : k⟦X⟧) * (2⁻¹ : ℚ) • (X : k⟦X⟧) ^ 2 =
      X ^ 2 * ((C.d i : k⟦X⟧) * (2⁻¹ : ℚ) • (1 : k⟦X⟧)) :=
    (congrArg (fun z => (C.d i : k⟦X⟧) * z) (by rw [mul_smul_comm, mul_one])).trans
      (mul_left_comm _ _ _)
  rw [coeff_two_exp_subst k ⟨_, e⟩]
  rw [← map_natCast (PowerSeries.C (R := k)), coeff_C_mul, coeff_smul, coeff_X_pow_self,
    Algebra.smul_def, mul_one]

end Sqrt

/-! ### The submodule `X_h` -/

section Core

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)

/-- The scaled monomials `X ^ ‖n‖ • e_h(n)` lie in `X_h`. -/
theorem smul_pbwElement_mem (w : List I)
    (n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ)) :
    (X ^ (∑ r, n.1 r + (n.2.1.sum fun _ m => m) + ∑ r, n.2.2 r) : k⟦X⟧) •
        pbwElement k C (UhSqrt.parameter k) w n ∈ UhSqrt.coreSubmodule k C w :=
  Hadic.ConvergentSanity.span_le_convergentSpan k _ (Submodule.subset_span ⟨n, rfl⟩)

/-- `1` lies in `X_h`. -/
theorem one_mem (w : List I) : (1 : UhSqrt k C) ∈ UhSqrt.coreSubmodule k C w := by
  have h := smul_pbwElement_mem k C w (0, 0, 0)
  rw [pbwElement_zero] at h
  simpa using h

/-- `√h H_α` lies in `X_h` for every simple root `α`. -/
theorem X_smul_H_mem (w : List I) (j : I) :
    (X : k⟦X⟧) • (C.d j • H k C _ j : UhSqrt k C) ∈ UhSqrt.coreSubmodule k C w := by
  have h := smul_pbwElement_mem k C w (0, Finsupp.single j 1, 0)
  rw [pbwElement_cartan_single] at h
  simpa using h

/-- `√h E_i` lies in the module `X_h` of the one-letter word `[i]`. -/
theorem X_smul_E_mem (i : I) :
    (X : k⟦X⟧) • (E k C _ i : UhSqrt k C) ∈ UhSqrt.coreSubmodule k C [i] := by
  have h := smul_pbwElement_mem k C [i] (fun _ => 0, 0, fun _ => 1)
  rw [pbwElement_singleton_E] at h
  simpa using h

/-- `√h F_i K_i` lies in the module `X_h` of the one-letter word `[i]`. -/
theorem X_smul_F_mul_K_mem (i : I) :
    (X : k⟦X⟧) • (F k C _ i * ((K k C _ i : (UhSqrt k C)ˣ) : UhSqrt k C)) ∈
      UhSqrt.coreSubmodule k C [i] := by
  have h := smul_pbwElement_mem k C [i] (fun _ => 1, 0, fun _ => 0)
  rw [pbwElement_singleton_F] at h
  simpa using h

omit [DecidableEq I] [Algebra ℚ k] in
/-- The sum of a series `∑ Xᵐ uₘ` of elements `uₘ` of the span of a family lies in its convergent
span. -/
theorem hasSum_X_pow_smul_mem_convergentSpan {V ι : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V] (b : ι → V) (u : ℕ → V)
    (hu : ∀ m, u m ∈ Submodule.span k⟦X⟧ (Set.range b)) {s : V}
    (hs : Hadic.HasSum k (fun m => (X : k⟦X⟧) ^ m • u m) s) :
    s ∈ Hadic.convergentSpan k b := by
  rw [Hadic.convergentSpan_eq_range_moduleCompletionLift k b _ rfl]
  obtain ⟨z, hz⟩ := ((Hadic.ConvergentSanity.isZeroConvergent_X_pow k).smul_right k fun m =>
    Hadic.toModuleCompletion k _ (⟨u m, hu m⟩ : Submodule.span k⟦X⟧ (Set.range b))).exists_hasSum k
  refine ⟨z, Hadic.HasSum.unique k (hz.map k _) ?_⟩
  convert hs using 2 with m
  rw [map_smul, Hadic.moduleCompletionLift_toModuleCompletion]
  rfl

/-- The scaled Cartan monomials `√h^(‖p‖) H^p` are among the scaled monomials of every word. -/
theorem smul_cartanMonomial_mem (w : List I) (p : I →₀ ℕ) :
    (X : k⟦X⟧) ^ (p.sum fun _ m => m) • cartanMonomial k C (UhSqrt.parameter k) p ∈
      Submodule.span k⟦X⟧ (Set.range fun n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ) =>
        (X : k⟦X⟧) ^ (∑ r, n.1 r + (n.2.1.sum fun _ m => m) + ∑ r, n.2.2 r) •
          UhB.pbwElement k C (UhSqrt.parameter k) w n) := by
  refine Submodule.subset_span ⟨(0, p, 0), ?_⟩
  simp [pbwElement_cartan]

omit [DecidableEq I] in
/-- The span of the scaled Cartan monomials `√h^(‖p‖) H^p` is closed under products. -/
theorem pow_mem_span_cartanMonomial (t : k⟦X⟧) {z : UhB k C t}
    (hz : z ∈ Submodule.span k⟦X⟧ (Set.range fun p : I →₀ ℕ =>
      (X : k⟦X⟧) ^ (p.sum fun _ m => m) • cartanMonomial k C t p)) (m : ℕ) :
    z ^ m ∈ Submodule.span k⟦X⟧ (Set.range fun p : I →₀ ℕ =>
      (X : k⟦X⟧) ^ (p.sum fun _ m => m) • cartanMonomial k C t p) := by
  induction m with
  | zero =>
    refine Submodule.subset_span ⟨0, ?_⟩
    simp [UhCartanSanity.cartanMonomial_zero]
  | succ m ih =>
    rw [pow_succ]
    have h := Submodule.mul_mem_mul ih hz
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨p + q, ?_⟩
    simp only [smul_mul_smul_comm, ← pow_add, ← UhCartanSanity.cartanMonomial_add]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]

omit [DecidableEq I] in
/-- `√h H_γ` lies in the span of the scaled Cartan monomials. -/
theorem X_smul_rootH_mem_span {R : Type*} [CommSemiring R] [Algebra R k] (t : k⟦X⟧)
    (γ : I →₀ R) :
    (X : k⟦X⟧) • rootH k C t γ ∈ Submodule.span k⟦X⟧ (Set.range fun p : I →₀ ℕ =>
      (X : k⟦X⟧) ^ (p.sum fun _ m => m) • cartanMonomial k C t p) := by
  rw [UhCartanSanity.rootH_eq_sum, Finsupp.sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_comm]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Finsupp.single i 1, ?_⟩)
  simp [UhCartanSanity.cartanMonomial_single, simpleRootH, nsmul_eq_mul]

omit [DecidableEq I] in
/-- `K_γ` is the exponential of `√h` times `√h H_γ / 2`. -/
theorem rootK_parameter_eq_exp {R : Type*} [CommSemiring R] [Algebra R k] (γ : I →₀ R) :
    (rootK k C (UhSqrt.parameter k) γ : UhB k C (UhSqrt.parameter k)) =
      Hadic.exp k ((X : k⟦X⟧) • ((PowerSeries.C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) •
        ((X : k⟦X⟧) • rootH k C (UhSqrt.parameter k) γ))) := by
  rw [UhCartanSanity.rootK_val, cartanEval_exp_eq_exp, smul_smul, smul_smul]
  congr 2
  rw [UhSqrt.parameter, Algebra.smul_def, PowerSeries.algebraMap_apply]
  ring

/-- `K_γ = e^{h H_γ / 2}` lies in `X_h`, for every combination `γ` of the simple roots and every
word: for the root lattice this gives `K_(±2ρ) ∈ X_h`. -/
theorem rootK_mem {R : Type*} [CommSemiring R] [Algebra R k] (w : List I) (γ : I →₀ R) :
    ((rootK k C (UhSqrt.parameter k) γ : (UhB k C (UhSqrt.parameter k))ˣ) : UhSqrt k C) ∈
      UhSqrt.coreSubmodule k C w := by
  have hz := Submodule.smul_mem _ (PowerSeries.C (algebraMap ℚ k 2⁻¹) : k⟦X⟧)
    (X_smul_rootH_mem_span k C (UhSqrt.parameter k) γ)
  have hK := rootK_parameter_eq_exp k C γ
  generalize (PowerSeries.C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) •
    ((X : k⟦X⟧) • rootH k C (UhSqrt.parameter k) γ) = z at hz hK
  refine hasSum_X_pow_smul_mem_convergentSpan (V := UhB k C (UhSqrt.parameter k)) k _
    (fun m => (PowerSeries.C (algebraMap ℚ k (m.factorial : ℚ)⁻¹) : k⟦X⟧) • z ^ m)
    (fun m => Submodule.smul_mem _ _ (Submodule.span_le.2 ?_
      (pow_mem_span_cartanMonomial k C _ hz m))) ?_
  · rintro _ ⟨p, rfl⟩
    exact smul_cartanMonomial_mem k C w p
  · rw [hK, Hadic.exp]
    have e : (fun m : ℕ => (PowerSeries.C (algebraMap ℚ k (m.factorial : ℚ)⁻¹) : k⟦X⟧) •
        ((X : k⟦X⟧) • z) ^ m) = fun m => (X : k⟦X⟧) ^ m •
          (PowerSeries.C (algebraMap ℚ k (m.factorial : ℚ)⁻¹) : k⟦X⟧) • z ^ m := by
      funext m
      rw [smul_pow, smul_comm]
    rw [e]
    exact Hadic.ConvergentSanity.hasSum_tsum k
      ((Hadic.ConvergentSanity.isZeroConvergent_X_pow k).smul_right k _)

/-- The generators `K_i` and their inverses lie in `X_h`. -/
theorem K_mem (w : List I) (i : I) :
    ((K k C (UhSqrt.parameter k) i : (UhB k C (UhSqrt.parameter k))ˣ) : UhSqrt k C) ∈
        UhSqrt.coreSubmodule k C w ∧
      (((K k C (UhSqrt.parameter k) i)⁻¹ : (UhB k C (UhSqrt.parameter k))ˣ) : UhSqrt k C) ∈
        UhSqrt.coreSubmodule k C w := by
  have h1 := rootK_mem k C w (Finsupp.single i (1 : ℤ))
  have h2 := rootK_mem k C w (-Finsupp.single i (1 : ℤ))
  rw [UhCartanSanity.rootK_neg, UhCartanSanity.rootK_single] at h2
  rw [UhCartanSanity.rootK_single] at h1
  exact ⟨h1, h2⟩


omit [DecidableEq I] [Algebra ℚ k] in
/-- The convergent span of a family does not change under a relabelling of the family. -/
theorem convergentSpan_comp_equiv {V ι ι' : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    {b : ι → V} {b' : ι' → V} (e : ι' ≃ ι) (he : ∀ x, b (e x) = b' x) :
    Hadic.convergentSpan k b' = Hadic.convergentSpan k b := by
  classical
  ext x
  constructor
  · rintro ⟨a, ha, hx⟩
    refine ⟨a ∘ e.symm, fun n => (ha n).preimage e.symm.injective.injOn, fun n => ?_⟩
    obtain ⟨F, hF⟩ := hx n
    refine ⟨F.map e.toEmbedding, fun G hG => ?_⟩
    obtain ⟨y, hy⟩ := hF (G.map e.symm.toEmbedding) fun z hz => Finset.mem_map.2
      ⟨e z, hG (Finset.mem_map.2 ⟨z, hz, rfl⟩), e.symm_apply_apply z⟩
    refine ⟨y, ?_⟩
    rw [Finset.sum_map] at hy
    simpa only [Equiv.coe_toEmbedding, Function.comp_apply, ← he, Equiv.apply_symm_apply] using hy
  · rintro ⟨a, ha, hx⟩
    refine ⟨a ∘ e, fun n => (ha n).preimage e.injective.injOn, fun n => ?_⟩
    obtain ⟨F, hF⟩ := hx n
    refine ⟨F.map e.symm.toEmbedding, fun G hG => ?_⟩
    obtain ⟨y, hy⟩ := hF (G.map e.toEmbedding) fun z hz => Finset.mem_map.2
      ⟨e.symm z, hG (Finset.mem_map.2 ⟨z, hz, rfl⟩), e.apply_symm_apply z⟩
    refine ⟨y, ?_⟩
    rw [Finset.sum_map] at hy
    simpa only [Equiv.coe_toEmbedding, Function.comp_apply, he] using hy

/-- For orthogonal simple roots the monomials `e_h(n)` along `[i, j]` and `[j, i]` are the same
up to exchanging the two entries of `n₁` and of `n₃`. -/
theorem pbwElement_pair_swap (t : k⟦X⟧) {i j : I} (hij : i ≠ j) (h : C.cartan i j = 0)
    (a c : Fin 2 → ℕ) (p : I →₀ ℕ) :
    pbwElement k C t [i, j] (a, p, c) = pbwElement k C t [j, i] (![a 1, a 0], p, ![c 1, c 0]) := by
  have h' : C.cartan j i = 0 := by
    have hs := C.symm i j
    rw [h, mul_zero, eq_comm, mul_eq_zero] at hs
    exact hs.resolve_left (by exact_mod_cast (C.d_pos j).ne')
  have hserre : C.serreExp i j = 1 := by rw [CartanDatum.serreExp, h]; rfl
  have hE : Commute (E k C t i) (E k C t j) := by
    have h1 := qSerre_E k C t hij
    rw [hserre] at h1
    refine sub_eq_zero.1 ?_
    simpa [qSerre, Finset.sum_range_succ, qBinomial_zero_right, qBinomial_self, sub_eq_add_neg]
      using h1
  have hF : Commute (F k C t i) (F k C t j) := by
    have h1 := qSerre_F k C t hij
    rw [hserre] at h1
    refine sub_eq_zero.1 ?_
    simpa [qSerre, Finset.sum_range_succ, qBinomial_zero_right, qBinomial_self, sub_eq_add_neg]
      using h1
  have hroot : ∀ {i' j' : I}, C.cartan i' j' = 0 → ∀ r : Fin [i', j'].length,
      C.wordRoot [i', j'] r = Finsupp.single ([i', j'].get r) 1 := by
    intro i' j' h0 r
    fin_cases r <;> simp [CartanDatum.wordRoot, CartanDatum.wordProd,
      CartanDatum.rootLatticeReflection, h0]
  have hK : (∑ r : Fin [i, j].length, a r • C.wordRoot [i, j] r) =
      ∑ r : Fin [j, i].length, (![a 1, a 0] : Fin 2 → ℕ) r • C.wordRoot [j, i] r := by
    simp only [hroot h, hroot h']
    show ∑ r : Fin 2, _ = ∑ r : Fin 2, _
    simp [Fin.sum_univ_two, add_comm]
  simp only [pbwElement, hK]
  rw [pbwDividedE_pair, pbwDividedE_pair, pbwDividedF_pair, pbwDividedF_pair,
    rootVectorE_pair_of_cartan_eq_zero _ _ _ _ _ hij.symm h,
    rootVectorE_pair_of_cartan_eq_zero _ _ _ _ _ hij h',
    rootVectorF_pair_of_cartan_eq_zero _ _ _ _ _ hij.symm h,
    rootVectorF_pair_of_cartan_eq_zero _ _ _ _ _ hij h']
  simp only [dividedPowerB, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [((((hE.pow_pow (c 0) (c 1)).smul_left _).smul_right _).eq).symm,
    ((((hF.pow_pow (a 0) (a 1)).smul_left _).smul_right _).eq).symm]

/-- Exchanging the two orthogonal letters of the word `[i, j]` leaves the module `X_h` the same:
for the datum of type `A₁ × A₁` these are the two longest reduced words. -/
theorem coreSubmodule_pair_comm {i j : I} (hij : i ≠ j) (h : C.cartan i j = 0) :
    UhSqrt.coreSubmodule k C [i, j] = UhSqrt.coreSubmodule k C [j, i] := by
  let e : ((Fin 2 → ℕ) × (I →₀ ℕ) × (Fin 2 → ℕ)) ≃ ((Fin 2 → ℕ) × (I →₀ ℕ) × (Fin 2 → ℕ)) :=
    ((Equiv.swap (0 : Fin 2) 1).arrowCongr (Equiv.refl ℕ)).prodCongr
      ((Equiv.refl _).prodCongr ((Equiv.swap (0 : Fin 2) 1).arrowCongr (Equiv.refl ℕ)))
  refine (convergentSpan_comp_equiv k e ?_).symm
  rintro ⟨a, p, c⟩
  have hs : ∀ a : Fin 2 → ℕ,
      (Equiv.swap (0 : Fin 2) 1).arrowCongr (Equiv.refl ℕ) a = ![a 1, a 0] := by
    intro a
    funext r
    fin_cases r <;> rfl
  simp only [e, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, hs]
  rw [pbwElement_pair_swap k C _ hij h]
  have h2 : ∀ a : Fin 2 → ℕ, ![a 0, a 1] = a := fun a => by funext r; fin_cases r <;> rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2]
  congr 2
  show (∑ r : Fin 2, _) + _ + ∑ r : Fin 2, _ = (∑ r : Fin 2, _) + _ + ∑ r : Fin 2, _
  simp [Fin.sum_univ_two, add_comm]

omit [DecidableEq I] [Algebra ℚ k] in
/-- A linear form whose values on a family have no constant term has values without constant
term on the convergent span of the family. -/
theorem constantCoeff_eq_zero_of_mem_convergentSpan {V ι : Type*} [AddCommGroup V]
    [Module k⟦X⟧ V] (b : ι → V) (φ : V →ₗ[k⟦X⟧] k⟦X⟧)
    (hb : ∀ i, constantCoeff (φ (b i)) = 0) {x : V} (hx : x ∈ Hadic.convergentSpan k b) :
    constantCoeff (φ x) = 0 := by
  obtain ⟨a, -, ha⟩ := hx
  obtain ⟨F, hF⟩ := ha 1
  obtain ⟨y, hy⟩ := hF F subset_rfl
  have e : φ x = ∑ i ∈ F, a i * φ (b i) + X * φ y := by
    rw [sub_eq_iff_eq_add'.1 hy, map_add, map_sum]
    simp
  rw [e, map_add, map_sum]
  simp [hb]

variable [Subsingleton I]

/-- In the vector representation of rank one, the elements of `X_h` are scalar matrices modulo
`X`: a linear form on the matrices whose value on the identity matrix has no constant term has
values without constant term on the image of `X_h`. -/
theorem constantCoeff_rankOneRep_eq_zero (w : List I)
    (φ : Matrix (Fin 2) (Fin 2) k⟦X⟧ →ₗ[k⟦X⟧] k⟦X⟧) (hφ : constantCoeff (φ 1) = 0)
    {x : UhSqrt k C} (hx : x ∈ UhSqrt.coreSubmodule k C w) :
    constantCoeff (φ (rankOneRep k C _ x)) = 0 := by
  refine constantCoeff_eq_zero_of_mem_convergentSpan k _
    (φ ∘ₗ (rankOneRep k C (UhSqrt.parameter k)).toLinearMap) (fun n => ?_) hx
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_smul, map_smul, smul_eq_mul]
  rcases Nat.eq_zero_or_pos (∑ r, n.1 r + (n.2.1.sum fun _ m => m) + ∑ r, n.2.2 r) with h0 | h0
  · have h1 : n.1 = 0 := by
      funext r
      have := (Finset.sum_eq_zero_iff (s := Finset.univ) (f := n.1)).1 (by omega) r
        (Finset.mem_univ r)
      simpa using this
    have h3 : n.2.2 = 0 := by
      funext r
      have := (Finset.sum_eq_zero_iff (s := Finset.univ) (f := n.2.2)).1 (by omega) r
        (Finset.mem_univ r)
      simpa using this
    have h2 : n.2.1 = 0 := by
      ext j
      by_contra hj
      have hmem : j ∈ n.2.1.support := Finsupp.mem_support_iff.2 hj
      have hp : (n.2.1.sum fun _ m => m) = 0 := by omega
      have h4 : ∑ j ∈ n.2.1.support, n.2.1 j = 0 := hp
      exact hj ((Finset.sum_eq_zero_iff (s := n.2.1.support) (f := fun j => n.2.1 j)).1 h4 j hmem)
    have hn : n = (0, 0, 0) := Prod.ext h1 (Prod.ext h2 h3)
    rw [hn, pbwElement_zero, map_one]
    simp [hφ]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 h0)
    rw [hm, pow_succ', mul_assoc]
    simp

/-- In rank one the generator `E` does not lie in `X_h`, for any word. -/
theorem E_notMem [Nontrivial k] (w : List I) (i : I) :
    (E k C _ i : UhSqrt k C) ∉ UhSqrt.coreSubmodule k C w := by
  intro h
  have h1 := constantCoeff_rankOneRep_eq_zero k C w
    (Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ (0 : Fin 2) (1 : Fin 2)) (by simp) h
  rw [rankOneRep_E] at h1
  simp at h1

/-- In rank one the Cartan generator `H` does not lie in `X_h`, for any word. -/
theorem H_notMem [Nontrivial k] (w : List I) (i : I) :
    (H k C _ i : UhSqrt k C) ∉ UhSqrt.coreSubmodule k C w := by
  intro h
  have h1 := constantCoeff_rankOneRep_eq_zero k C w
    (Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ (0 : Fin 2) (0 : Fin 2) -
      Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ (1 : Fin 2) (1 : Fin 2)) (by simp) h
  rw [rankOneRep_H] at h1
  have h2 : (1 : k) + 1 = 0 := by simpa using h1
  have h3 : (algebraMap ℚ k 2) * algebraMap ℚ k 2⁻¹ = 1 := by
    rw [← map_mul]
    norm_num
  have h4 : algebraMap ℚ k 2 = 0 := by
    rw [← h2, ← one_add_one_eq_two, map_add, map_one]
  rw [h4, zero_mul] at h3
  exact zero_ne_one h3

end Core

section WordIndependence

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)

/-- `K_(n γ) = K_γ ^ n`. -/
theorem rootK_nsmul (t : k⟦X⟧) (γ : I →₀ ℤ) (n : ℕ) : rootK k C t (n • γ) = rootK k C t γ ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, UhCartanSanity.rootK_zero]
  | succ n ih => rw [succ_nsmul, UhCartanSanity.rootK_add, ih, pow_succ]

/-- The roots of the word `[i, j, i]` for `a_ij = a_ji = -1`. -/
theorem wordRoot_triple {i j : I} (h : C.cartan i j = -1) (h' : C.cartan j i = -1) :
    C.wordRoot [i, j, i] (0 : Fin 3) = Finsupp.single i 1 ∧
      C.wordRoot [i, j, i] (1 : Fin 3) = Finsupp.single i 1 + Finsupp.single j 1 ∧
      C.wordRoot [i, j, i] (2 : Fin 3) = Finsupp.single j 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [CartanDatum.wordRoot, CartanDatum.wordProd]
  · simp [CartanDatum.wordRoot, CartanDatum.wordProd, CartanDatum.rootLatticeReflection, h,
      add_comm]
  · have h2 : (Finsupp.single i 2 : I →₀ ℤ) = Finsupp.single i 1 + Finsupp.single i 1 := by
      rw [← Finsupp.single_add]
      rfl
    simp [CartanDatum.wordRoot, CartanDatum.wordProd, CartanDatum.rootLatticeReflection, h, h',
      C.cartan_diag, h2]

/-- The quantum Serre relation of two elements for the exponent `2`, written out. -/
theorem qSerre_two {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (v : Rˣ) (x y : A) :
    qSerre R v 2 x y =
      x * x * y - ((v : R) + ((v⁻¹ : Rˣ) : R)) • (x * y * x) + y * x * x := by
  simp [qSerre, Finset.sum_range_succ, qBinomial_zero_right, qBinomial_self, qBinomial_one_right,
    sub_eq_add_neg, pow_two, mul_assoc]
  rw [qInt_two]

variable [DecidableEq I] {C}

/-- For `a_ij = a_ji = -1` the factors `E^(n)` of the monomials of the word `[i, j, i]` are, up to
units, the ordered monomials in the scaled root vectors. -/
theorem exists_smul_pbwDividedE {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) (t : k⟦X⟧) (n : Fin 3 → ℕ) :
    ∃ u : k⟦X⟧ˣ, (X ^ (∑ r, n r) : k⟦X⟧) • pbwDividedE (UhB.q k t) C (UhB.E k C t) (UhB.F k C t)
        (fun i => (UhB.K k C t i : UhB k C t)) (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ))
        [i, j, i] n =
      (u : k⟦X⟧) • (((X : k⟦X⟧) • E k C t j) ^ n 2 *
        (((X : k⟦X⟧) • (E k C t i * E k C t j - (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) •
          (E k C t j * E k C t i))) ^ n 1 * ((X : k⟦X⟧) • E k C t i) ^ n 0)) := by
  obtain ⟨u₀, h₀⟩ := isUnit_qFactorial_q_pow k t (C.d i) (n 0)
  obtain ⟨u₁, h₁⟩ := isUnit_qFactorial_q_pow k t (C.d j) (n 1)
  obtain ⟨u₂, h₂⟩ := isUnit_qFactorial_q_pow k t (C.d i) (n 2)
  refine ⟨u₂⁻¹ * u₁⁻¹ * u₀⁻¹, ?_⟩
  rw [pbwDividedE_triple, rootVectorE_triple_K k C t hij h h',
    rootVectorE_triple_one_of_cartan_eq_neg_one _ _ _ _ _ hij h, dividedPowerB, dividedPowerB,
    dividedPowerB, ← h₀, ← h₁, ← h₂, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
    Fin.sum_univ_three]
  simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, Units.val_mul, pow_add]
  congr 1
  ring

/-- For `a_ij = a_ji = -1` the factors `F^(n) K_(n)` of the monomials of the word `[i, j, i]` are,
up to units, the ordered monomials in `F_j K_j`, `x y - q_i⁻¹ y x` and `F_i K_i`, where `x` is
`F_i K_i` and `y` is `F_j K_j`. -/
theorem exists_smul_pbwDividedF {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) (t : k⟦X⟧) (n : Fin 3 → ℕ) {x y : UhB k C t}
    (hx : x = F k C t i * (K k C t i : UhB k C t)) (hy : y = F k C t j * (K k C t j : UhB k C t)) :
    ∃ u : k⟦X⟧ˣ, (X ^ (∑ r, n r) : k⟦X⟧) •
        (pbwDividedF (UhB.q k t) C (UhB.E k C t) (UhB.F k C t)
          (fun i => (UhB.K k C t i : UhB k C t)) (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ))
          [i, j, i] n * (rootK k C t (∑ r : Fin 3, n r • C.wordRoot [i, j, i] r) : UhB k C t)) =
      (u : k⟦X⟧) • (((X : k⟦X⟧) • y) ^ n 2 *
        (((X : k⟦X⟧) • (x * y - (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) • (y * x))) ^ n 1 *
          ((X : k⟦X⟧) • x) ^ n 0)) := by
  obtain ⟨u₀, h₀⟩ := isUnit_qFactorial_q_pow k t (C.d i) (n 0)
  obtain ⟨u₁, h₁⟩ := isUnit_qFactorial_q_pow k t (C.d j) (n 1)
  obtain ⟨u₂, h₂⟩ := isUnit_qFactorial_q_pow k t (C.d i) (n 2)
  have hd : C.d j = C.d i := by
    have := C.symm i j
    rw [h, h'] at this
    omega
  have hKK : (K k C t j : UhB k C t) * (K k C t i : UhB k C t) =
      (K k C t i : UhB k C t) * (K k C t j : UhB k C t) := by
    have := UhCartanSanity.rootK_commute k C t (Finsupp.single j (1 : ℤ)) (Finsupp.single i 1)
    rw [UhCartanSanity.rootK_single, UhCartanSanity.rootK_single] at this
    rw [← Units.val_mul, this.eq, Units.val_mul]
  set q' : (k⟦X⟧)ˣ := q k t ^ C.d i with hq'
  set G : UhB k C t := (K k C t i : UhB k C t) * (K k C t j : UhB k C t) with hG
  set f : UhB k C t := F k C t j * F k C t i - (q' : k⟦X⟧) • (F k C t i * F k C t j) with hf
  have hij' : (K k C t i : UhB k C t) * F k C t j =
      (q' : k⟦X⟧) • (F k C t j * (K k C t i : UhB k C t)) := by
    rw [K_mul_F, h, neg_neg, zpow_one]
  have hji' : (K k C t j : UhB k C t) * F k C t i =
      (q' : k⟦X⟧) • (F k C t i * (K k C t j : UhB k C t)) := by
    rw [K_mul_F, h', neg_neg, zpow_one, hd]
  have hz : x * y - ((q'⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) • (y * x) = -(f * G) := by
    have e1 : x * y = (q' : k⟦X⟧) • (F k C t i * F k C t j * G) := by
      rw [hx, hy, mul_assoc, ← mul_assoc (K k C t i : UhB k C t), hij', smul_mul_assoc,
        mul_smul_comm, mul_assoc (F k C t j), ← mul_assoc (F k C t i)]
    have e2 : y * x = (q' : k⟦X⟧) • (F k C t j * F k C t i * G) := by
      rw [hx, hy, mul_assoc, ← mul_assoc (K k C t j : UhB k C t), hji', smul_mul_assoc,
        mul_smul_comm, mul_assoc (F k C t i), ← mul_assoc (F k C t j), hKK]
    rw [e1, e2, smul_smul, Units.inv_mul, one_smul, hf, sub_mul, smul_mul_assoc, neg_sub]
  have hf' : ∀ {H : UhB k C t}, (∃ u : k⟦X⟧ˣ, H * F k C t i = (u : k⟦X⟧) • (F k C t i * H)) →
      (∃ u : k⟦X⟧ˣ, H * F k C t j = (u : k⟦X⟧) • (F k C t j * H)) →
      ∃ u : k⟦X⟧ˣ, H * f = (u : k⟦X⟧) • (f * H) := by
    rintro H ⟨u, hu⟩ ⟨w, hw⟩
    refine ⟨u * w, ?_⟩
    have e1 : H * (F k C t j * F k C t i) =
        ((u * w : k⟦X⟧ˣ) : k⟦X⟧) • (F k C t j * F k C t i * H) := by
      rw [← mul_assoc, hw, smul_mul_assoc, mul_assoc, hu, mul_smul_comm, smul_smul, mul_assoc,
        mul_comm u, Units.val_mul]
    have e2 : H * (F k C t i * F k C t j) =
        ((u * w : k⟦X⟧ˣ) : k⟦X⟧) • (F k C t i * F k C t j * H) := by
      rw [← mul_assoc, hu, smul_mul_assoc, mul_assoc, hw, mul_smul_comm, smul_smul, mul_assoc,
        Units.val_mul]
    rw [hf, mul_sub, mul_smul_comm, e1, e2, sub_mul, smul_sub, smul_mul_assoc, smul_comm]
  have hKF : ∀ a b : I, ∃ u : k⟦X⟧ˣ, (K k C t a : UhB k C t) * F k C t b =
      (u : k⟦X⟧) • (F k C t b * (K k C t a : UhB k C t)) := fun a b => ⟨_, K_mul_F k C t a b⟩
  have hGF : ∀ b : I, ∃ u : k⟦X⟧ˣ, G * F k C t b = (u : k⟦X⟧) • (F k C t b * G) := fun b => by
    obtain ⟨u, hu⟩ := hKF i b
    obtain ⟨w, hw⟩ := hKF j b
    exact ⟨w * u, by rw [hG, mul_assoc, hw, mul_smul_comm, ← mul_assoc, hu, smul_mul_assoc,
      smul_smul, mul_assoc, Units.val_mul]⟩
  have hroot : (rootK k C t (∑ r : Fin 3, n r • C.wordRoot [i, j, i] r) : UhB k C t) =
      (K k C t j : UhB k C t) ^ n 2 * (G ^ n 1 * (K k C t i : UhB k C t) ^ n 0) := by
    obtain ⟨w0, w1, w2⟩ := wordRoot_triple C h h'
    have e : (∑ r : Fin 3, n r • C.wordRoot [i, j, i] r) =
        n 2 • Finsupp.single j 1 + (n 1 • (Finsupp.single i 1 + Finsupp.single j 1) +
          n 0 • Finsupp.single i 1) := by
      rw [Fin.sum_univ_three, w0, w1, w2]
      abel
    rw [e]
    simp only [UhCartanSanity.rootK_add, rootK_nsmul, UhCartanSanity.rootK_single, Units.val_mul,
      Units.val_pow_eq_pow_val]
    rfl
  have hprod : ∃ u : k⟦X⟧ˣ, (K k C t j : UhB k C t) ^ n 2 * (f ^ n 1 * F k C t i ^ n 0) =
      (u : k⟦X⟧) • (f ^ n 1 * F k C t i ^ n 0 * (K k C t j : UhB k C t) ^ n 2) := by
    obtain ⟨u, hu⟩ := exists_pow_mul_pow_eq_smul (hf' (hKF j i) (hKF j j)) (n 2) (n 1)
    obtain ⟨w, hw⟩ := exists_pow_mul_pow_eq_smul (hKF j i) (n 2) (n 0)
    exact ⟨u * w, by rw [← mul_assoc, hu, smul_mul_assoc, mul_assoc, hw, mul_smul_comm, smul_smul,
      mul_assoc, Units.val_mul]⟩
  obtain ⟨a₂, e₂⟩ := exists_mul_pow_eq_units_smul (hKF j j) (n 2)
  obtain ⟨a₁, e₁⟩ := exists_mul_pow_eq_units_smul (hf' (hGF i) (hGF j)) (n 1)
  obtain ⟨a₀, e₀⟩ := exists_mul_pow_eq_units_smul (hKF i i) (n 0)
  obtain ⟨b₁, c₁⟩ := exists_mul_mul_eq_smul (exists_pow_mul_pow_eq_smul (hGF i) (n 1) (n 0))
    (f ^ n 1) ((K k C t i : UhB k C t) ^ n 0)
  obtain ⟨b₂, c₂⟩ := exists_mul_mul_eq_smul hprod (F k C t j ^ n 2)
    (G ^ n 1 * (K k C t i : UhB k C t) ^ n 0)
  refine ⟨u₂⁻¹ * u₁⁻¹ * u₀⁻¹ * (a₂ * a₁ * a₀ * b₁ * b₂)⁻¹ * (-1) ^ n 1, ?_⟩
  have hR : ((X : k⟦X⟧) • y) ^ n 2 * (((X : k⟦X⟧) • (-(f * G))) ^ n 1 * ((X : k⟦X⟧) • x) ^ n 0) =
      (X ^ n 0 * X ^ n 1 * X ^ n 2 * (((-1) ^ n 1 * (a₂ * a₁ * a₀ * b₁ * b₂) : k⟦X⟧ˣ) : k⟦X⟧)) •
        (F k C t j ^ n 2 * (f ^ n 1 * F k C t i ^ n 0) *
          ((K k C t j : UhB k C t) ^ n 2 * (G ^ n 1 * (K k C t i : UhB k C t) ^ n 0))) := by
    have hneg : -(f * G) = ((-1 : k⟦X⟧ˣ) : k⟦X⟧) • (f * G) := by
      rw [Units.val_neg, Units.val_one, neg_one_smul]
    rw [hneg, hy, hx, smul_pow, smul_pow, smul_pow, smul_pow, e₂, e₁, e₀]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [c₁, mul_smul_comm, smul_smul, c₂, smul_smul]
    congr 1
    push_cast
    ring
  rw [hz, hR, hroot, pbwDividedF_triple, rootVectorF_triple_K k C t hij h h',
    rootVectorF_triple_one_of_cartan_eq_neg_one _ _ _ _ _ hij h, dividedPowerB, dividedPowerB,
    dividedPowerB, ← h₀, ← h₁, ← h₂, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
    Fin.sum_univ_three]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, pow_add]
  congr 1
  have hu : u₂⁻¹ * u₁⁻¹ * u₀⁻¹ * (a₂ * a₁ * a₀ * b₁ * b₂)⁻¹ * (-1) ^ n 1 *
      ((-1) ^ n 1 * (a₂ * a₁ * a₀ * b₁ * b₂)) = u₂⁻¹ * u₁⁻¹ * u₀⁻¹ := by
    rw [mul_assoc _ ((-1 : k⟦X⟧ˣ) ^ n 1), ← mul_assoc ((-1 : k⟦X⟧ˣ) ^ n 1), ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_mul, inv_mul_cancel_right]
  calc _ = (X ^ n 0 * X ^ n 1 * X ^ n 2) * ((u₂⁻¹ * u₁⁻¹ * u₀⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
        push_cast
        ring
    _ = _ := by
        have hu' := congrArg Units.val hu
        rw [Units.val_mul] at hu'
        rw [← hu', mul_left_comm]

omit [Algebra ℚ k] in
/-- In a complete module the convergent span of a family depends only on its span. -/
theorem convergentSpan_eq_of_span_eq {V ι ι' : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V] {b : ι → V} {b' : ι' → V}
    (h : Submodule.span k⟦X⟧ (Set.range b) = Submodule.span k⟦X⟧ (Set.range b')) :
    Hadic.convergentSpan k b = Hadic.convergentSpan k b' := by
  rw [Hadic.convergentSpan_eq_range_moduleCompletionLift k b _ h,
    Hadic.convergentSpan_eq_range_moduleCompletionLift k b' _ rfl]

/-- The span of the scaled monomials of the word `[i, j, i]` as the product of the spans of their
factors, for `a_ij = a_ji = -1`. -/
theorem span_pbwElement_triple {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) (t : k⟦X⟧) {x y : UhB k C t}
    (hx : x = F k C t i * (K k C t i : UhB k C t)) (hy : y = F k C t j * (K k C t j : UhB k C t))
    {p : k⟦X⟧} (hp : p = (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) :
    Submodule.span k⟦X⟧ (Set.range fun n : (Fin 3 → ℕ) × (I →₀ ℕ) × (Fin 3 → ℕ) =>
        (X ^ (∑ r, n.1 r + (n.2.1.sum fun _ m => m) + ∑ r, n.2.2 r) : k⟦X⟧) •
          UhB.pbwElement k C t [i, j, i] n) =
      Submodule.span k⟦X⟧ (Set.range fun n : Fin 3 → ℕ => ((X : k⟦X⟧) • y) ^ n 2 *
          (((X : k⟦X⟧) • (x * y - p • (y * x))) ^ n 1 * ((X : k⟦X⟧) • x) ^ n 0)) *
        Submodule.span k⟦X⟧ (Set.range fun n : I →₀ ℕ =>
          (X ^ (n.sum fun _ m => m) : k⟦X⟧) • cartanMonomial k C t n) *
        Submodule.span k⟦X⟧ (Set.range fun n : Fin 3 → ℕ => ((X : k⟦X⟧) • E k C t j) ^ n 2 *
          (((X : k⟦X⟧) • (E k C t i * E k C t j - p • (E k C t j * E k C t i))) ^ n 1 *
            ((X : k⟦X⟧) • E k C t i) ^ n 0)) := by
  subst hp
  rw [← span_range_eq_of_units_smul fun n => exists_smul_pbwDividedF k hij h h' t n hx hy,
    ← span_range_eq_of_units_smul fun n => exists_smul_pbwDividedE k hij h h' t n,
    ← span_range_mul_mul]
  congr 2
  funext n
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
  congr 2
  ring

omit [DecidableEq I] in
/-- The Serre relations of `E_i`, `E_j` and of `F_i K_i`, `F_j K_j` for `a_ij = a_ji = -1`. -/
theorem serre_E_and_FK {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1) (h' : C.cartan j i = -1)
    (t : k⟦X⟧) {x y : UhB k C t} (hx : x = F k C t i * (K k C t i : UhB k C t))
    (hy : y = F k C t j * (K k C t j : UhB k C t)) :
    E k C t i * E k C t i * E k C t j - (((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) +
        (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) • (E k C t i * E k C t j * E k C t i) +
          E k C t j * E k C t i * E k C t i = 0 ∧
      x * x * y - (((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) +
        (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) • (x * y * x) + y * x * x = 0 := by
  have hd : C.d j = C.d i := by
    have := C.symm i j
    rw [h, h'] at this
    omega
  have hs : C.serreExp i j = 2 := by rw [CartanDatum.serreExp, h]; rfl
  have hE := qSerre_E k C t hij
  have hF := qSerre_F k C t hij
  rw [hs, qSerre_two] at hE hF
  refine ⟨hE, ?_⟩
  subst hx hy
  refine serre_mul_right (Units.mul_inv _) ?_ ?_ ?_ ?_ hF
  · rw [K_mul_F, C.cartan_diag, zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
  · rw [K_mul_F, h, neg_neg, zpow_one]
  · rw [K_mul_F, h', neg_neg, zpow_one, hd]
  · have := UhCartanSanity.rootK_commute k C t (Finsupp.single j (1 : ℤ)) (Finsupp.single i 1)
    rw [UhCartanSanity.rootK_single, UhCartanSanity.rootK_single] at this
    rw [← Units.val_mul, this.eq, Units.val_mul]

/-- **`X_h` does not depend on the word in type `A₂`.**  For two indices with `a_ij = a_ji = -1`
the words `[i, j, i]` and `[j, i, j]` have different root vectors at the root `α_i + α_j`, and the
same module `X_h`.  The two root vectors differ, up to a unit, by `(1 - q_i⁻²) E_j E_i`, and
`1 - q_i⁻²` is divisible by `h`. -/
theorem coreSubmodule_triple_comm {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) :
    UhSqrt.coreSubmodule k C [i, j, i] = UhSqrt.coreSubmodule k C [j, i, j] := by
  have hd : C.d j = C.d i := by
    have := C.symm i j
    rw [h, h'] at this
    omega
  set t := UhSqrt.parameter k
  refine convergentSpan_eq_of_span_eq k ?_
  refine (span_pbwElement_triple k hij.symm h h' t rfl rfl rfl).trans (Eq.trans ?_
    (span_pbwElement_triple k hij h' h t rfl rfl (by rw [hd])).symm)
  obtain ⟨r, hr⟩ : (X : k⟦X⟧) ∣ 1 - (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) ^ 2 := by
    have h0 : Units.map ((constantCoeff : k⟦X⟧ →+* k) : k⟦X⟧ →* k) (q k t) = 1 := by
      ext
      rw [Units.coe_map, Units.val_one]
      exact (coeff_zero_eq_constantCoeff_apply _).symm.trans (q_coeff_zero k t)
    rw [X_dvd_iff, map_sub, map_one, map_pow]
    have h1 := congrArg Units.val (congrArg (fun u => (u ^ C.d i)⁻¹) h0)
    rw [← map_pow, ← map_inv, Units.coe_map] at h1
    rw [show constantCoeff (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) = 1 from h1.trans (by simp),
      one_pow, sub_self]
  obtain ⟨e1, f1⟩ := serre_E_and_FK k hij h h' t rfl rfl
  obtain ⟨e2, f2⟩ := serre_E_and_FK k hij.symm h' h t rfl rfl
  rw [hd] at e2 f2
  rw [span_ordered_triple_eq (Units.mul_inv _) hr e1 e2,
    span_ordered_triple_eq (Units.mul_inv _) hr f1 f2]

/-- In type `A₂` all longest reduced words give the same module `X_h`. -/
theorem typeA2_coreSubmodule_eq {w w' : List (Fin 2)} (hw : (CartanDatum.typeA 2).IsLongestWord w)
    (hw' : (CartanDatum.typeA 2).IsLongestWord w') :
    UhSqrt.coreSubmodule k (CartanDatum.typeA 2) w =
      UhSqrt.coreSubmodule k (CartanDatum.typeA 2) w' := by
  have h : UhSqrt.coreSubmodule k (CartanDatum.typeA 2) [0, 1, 0] =
      UhSqrt.coreSubmodule k (CartanDatum.typeA 2) [1, 0, 1] :=
    coreSubmodule_triple_comm k (by decide) (by decide) (by decide)
  rcases (CartanDatum.isLongestWord_typeA_two_iff w).1 hw with rfl | rfl <;>
    rcases (CartanDatum.isLongestWord_typeA_two_iff w').1 hw' with rfl | rfl
  exacts [rfl, h, h.symm, rfl]

end WordIndependence

/-! ### The diagonal part of the R-matrix -/

section Diagonal

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)

omit [DecidableEq I] in
/-- The tensors `a ⊗̂ b` of two scaled Cartan monomials span a submodule that is closed under
powers. -/
theorem pow_mem_span_tmul_cartanMonomial (t : k⟦X⟧)
    {z : Hadic.completedTensor k (UhB k C t) (UhB k C t)}
    (hz : z ∈ Submodule.span k⟦X⟧ (Set.range fun p : (I →₀ ℕ) × (I →₀ ℕ) => Hadic.tmul k
      ((X : k⟦X⟧) ^ (p.1.sum fun _ m => m) • cartanMonomial k C t p.1)
      ((X : k⟦X⟧) ^ (p.2.sum fun _ m => m) • cartanMonomial k C t p.2))) (m : ℕ) :
    z ^ m ∈ Submodule.span k⟦X⟧ (Set.range fun p : (I →₀ ℕ) × (I →₀ ℕ) => Hadic.tmul k
      ((X : k⟦X⟧) ^ (p.1.sum fun _ m => m) • cartanMonomial k C t p.1)
      ((X : k⟦X⟧) ^ (p.2.sum fun _ m => m) • cartanMonomial k C t p.2)) := by
  induction m with
  | zero =>
    refine Submodule.subset_span ⟨0, ?_⟩
    simp [UhCartanSanity.cartanMonomial_zero, Hadic.tmul_one_one]
  | succ m ih =>
    rw [pow_succ]
    have h := Submodule.mul_mem_mul ih hz
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨p + q, ?_⟩
    simp only [Hadic.tmul_mul_tmul, smul_mul_smul_comm, ← pow_add,
      ← UhCartanSanity.cartanMonomial_add, Prod.fst_add, Prod.snd_add]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]

/-- The exponential of a combination of the `√h H_α ⊗̂ √h H_β` lies in the closure of
`X_h ⊗ X_h`. -/
theorem exp_mem_closure_tmul [Fintype I] (w : List I) (a : I → I → k) :
    Hadic.exp k (∑ i, ∑ j, (PowerSeries.C (a i j) : k⟦X⟧) •
        Hadic.tmul k ((X : k⟦X⟧) • simpleRootH k C (UhSqrt.parameter k) i)
          ((X : k⟦X⟧) • simpleRootH k C (UhSqrt.parameter k) j)) ∈
      Hadic.closure k (Submodule.span k⟦X⟧ (Set.image2 (Hadic.tmul k)
        (UhSqrt.coreSubmodule k C w : Set (UhB k C (UhSqrt.parameter k)))
        (UhSqrt.coreSubmodule k C w : Set (UhB k C (UhSqrt.parameter k))))) := by
  set z := ∑ i, ∑ j, (PowerSeries.C (a i j) : k⟦X⟧) •
    Hadic.tmul k ((X : k⟦X⟧) • simpleRootH k C (UhSqrt.parameter k) i)
      ((X : k⟦X⟧) • simpleRootH k C (UhSqrt.parameter k) j) with hz
  have hX : ∃ y, z = (X : k⟦X⟧) • y := by
    refine ⟨∑ i, ∑ j, (PowerSeries.C (a i j) : k⟦X⟧) •
      Hadic.tmul k (simpleRootH k C (UhSqrt.parameter k) i)
        ((X : k⟦X⟧) • simpleRootH k C (UhSqrt.parameter k) j), ?_⟩
    simp only [hz, Finset.smul_sum, Hadic.smul_tmul, smul_comm (X : k⟦X⟧) (PowerSeries.C _)]
  have hmem : z ∈ Submodule.span k⟦X⟧ (Set.range fun p : (I →₀ ℕ) × (I →₀ ℕ) => Hadic.tmul k
      ((X : k⟦X⟧) ^ (p.1.sum fun _ m => m) • cartanMonomial k C (UhSqrt.parameter k) p.1)
      ((X : k⟦X⟧) ^ (p.2.sum fun _ m => m) • cartanMonomial k C (UhSqrt.parameter k) p.2)) :=
    Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(Finsupp.single i 1, Finsupp.single j 1), by
        simp [UhCartanSanity.cartanMonomial_single, simpleRootH]⟩)
  intro n
  obtain ⟨F, hF⟩ := (Hadic.isZeroConvergent_smul_pow k
    (fun m => PowerSeries.C (algebraMap ℚ k (m.factorial : ℚ)⁻¹)) hX).hasSum_tsum k n
  obtain ⟨y, hy⟩ := hF F subset_rfl
  refine ⟨_, Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.span_le.2 ?_
    (pow_mem_span_tmul_cartanMonomial k C _ hmem m)), y, hy⟩
  rintro _ ⟨p, rfl⟩
  have h : ∀ q : I →₀ ℕ, (X : k⟦X⟧) ^ (q.sum fun _ m => m) •
      cartanMonomial k C (UhSqrt.parameter k) q ∈ UhSqrt.coreSubmodule k C w := fun q =>
    Hadic.ConvergentSanity.span_le_convergentSpan k _ (smul_cartanMonomial_mem k C w q)
  exact Submodule.subset_span ⟨_, h p.1, _, h p.2, rfl⟩

/-- **The diagonal part of the R-matrix.**  The diagonal part `D = exp (h/2 ∑ H_α ⊗̂ H̆_α / d_α)` of
the universal R-matrix of `U_√h` and its inverse lie in the closure of `X_h ⊗ X_h`. -/
theorem diagonalPart_mem_closure [Fintype I] (hC : C.IsFiniteType) (w : List I) :
    (diagonalPart k C (UhSqrt.parameter k) hC : Hadic.completedTensor k _ _) ∈
        Hadic.closure k (Submodule.span k⟦X⟧ (Set.image2 (Hadic.tmul k)
          (UhSqrt.coreSubmodule k C w : Set (UhB k C (UhSqrt.parameter k)))
          (UhSqrt.coreSubmodule k C w : Set (UhB k C (UhSqrt.parameter k))))) ∧
      ((diagonalPart k C (UhSqrt.parameter k) hC)⁻¹ : (Hadic.completedTensor k _ _)ˣ).1 ∈
        Hadic.closure k (Submodule.span k⟦X⟧ (Set.image2 (Hadic.tmul k)
          (UhSqrt.coreSubmodule k C w : Set (UhB k C (UhSqrt.parameter k)))
          (UhSqrt.coreSubmodule k C w : Set (UhB k C (UhSqrt.parameter k))))) := by
  have hexp : ∀ b : ℚ, Hadic.exp k ((X * (b • X) : k⟦X⟧) • ∑ i, ∑ j,
      (PowerSeries.C (algebraMap ℚ k (C.d i * rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
        Hadic.tmul k (H k C (UhSqrt.parameter k) i) (H k C (UhSqrt.parameter k) j)) ∈
      Hadic.closure k (Submodule.span k⟦X⟧ (Set.image2 (Hadic.tmul k)
        (UhSqrt.coreSubmodule k C w : Set (UhB k C (UhSqrt.parameter k)))
        (UhSqrt.coreSubmodule k C w : Set (UhB k C (UhSqrt.parameter k))))) := fun b => by
    have h := exp_mem_closure_tmul k C w fun i j => algebraMap ℚ k (b * rMatrix.invPairing C i j)
    convert h using 2
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [simpleRootH, simpleRootH, ← Nat.cast_smul_eq_nsmul k⟦X⟧, ← Nat.cast_smul_eq_nsmul k⟦X⟧,
      Hadic.smul_tmul, Hadic.smul_tmul, Hadic.tmul_smul, Hadic.tmul_smul]
    simp only [smul_smul]
    congr 1
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply]
    simp only [map_mul, map_natCast]
    ring
  refine ⟨hexp 2⁻¹, ?_⟩
  have h := hexp (-2⁻¹)
  rw [neg_smul] at h
  exact h

end Diagonal

/-! ### Longest reduced words -/

section LongestWord

/-- Let `e` be a topological basis and `j` a sequence of different indices with `p (j m) = m`.
The series `∑ X ^ m • e (j m)` has a sum, which lies in the closure of the convergent span of the
`X ^ p i • e i` and not in that span. -/
theorem exists_hasSum_notMem_convergentSpan {k : Type*} [CommRing k] [Nontrivial k] {V ι : Type*}
    [AddCommGroup V] [Module k⟦X⟧ V] {e : ι → V} (he : Hadic.IsTopologicalBasis k e) {p : ι → ℕ}
    {j : ℕ → ι} (hj : Function.Injective j) (hp : ∀ m, p (j m) = m) :
    ∃ x : V, Hadic.HasSum k (fun m => (X ^ m : k⟦X⟧) • e (j m)) x ∧
      x ∈ Hadic.closure k (Hadic.convergentSpan k fun i => (X ^ p i : k⟦X⟧) • e i) ∧
      x ∉ Hadic.convergentSpan k fun i => (X ^ p i : k⟦X⟧) • e i := by
  classical
  have := he.isAdicComplete
  have hs := Hadic.hasSum_hsum (k := k) fun m => e (j m)
  refine ⟨_, hs, fun n => ?_, ?_⟩
  · obtain ⟨F, hF⟩ := hs n
    refine ⟨_, Submodule.sum_mem _ fun m _ => ?_, hF F subset_rfl⟩
    have h := Hadic.mem_convergentSpan_self (k := k) (fun i => (X ^ p i : k⟦X⟧) • e i) (j m)
    simpa only [hp] using h
  · rintro ⟨a, ha, hx⟩
    have key : ∀ m, j m ∈ {i | ¬ ∃ y : k⟦X⟧, a i = (X ^ 1 : k⟦X⟧) • y} := by
      rintro m ⟨y, hy⟩
      have h1 := congrFun (he.coord_eq (a := fun i => X ^ p i * a i)
        (ha.smul_left k fun i => (X ^ p i : k⟦X⟧))
        (by simpa only [smul_smul, mul_comm] using hx)) (j m)
      obtain ⟨u, hu⟩ := Hadic.hsum_spec (X : k⟦X⟧) (fun m => e (j m)) (m + 1)
      have h2 := congrFun (congrArg he.coord (eq_add_of_sub_eq hu)) (j m)
      have h3 : ∀ i ∈ Finset.range m, (X ^ i : k⟦X⟧) • (Pi.single (j i) 1 : ι → k⟦X⟧) (j m) = 0 :=
        fun i hi => by
          rw [Pi.single_eq_of_ne (hj.ne (Finset.mem_range.1 hi).ne'), smul_zero]
      rw [h1, hp, hy, map_add, map_smul, map_sum, Pi.add_apply, Finset.sum_apply,
        Finset.sum_range_succ] at h2
      simp only [map_smul, he.coord_basis, Pi.smul_apply] at h2
      rw [Finset.sum_eq_zero h3, Pi.single_eq_same] at h2
      have h4 := congrArg (coeff m) h2
      simp [pow_succ, mul_assoc, coeff_X_pow_mul'] at h4
    exact Set.infinite_of_injective_forall_mem hj key (ha 1)

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k] (C : CartanDatum I)

/-- **`X_h` does not depend on the longest reduced word.**  In every finite type, over a field of
characteristic zero, two reduced words of the longest element of the Weyl group give the same
submodule `X_h` of `U_√h`. -/
theorem coreSubmodule_eq_of_isLongestWord {w w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w') : UhSqrt.coreSubmodule k C w = UhSqrt.coreSubmodule k C w' :=
  convergentSpan_eq_of_span_eq k (UhSqrt.span_pbwElement_eq_of_isLongestWord k C hw hw')

/-- The monomials `e_h(n)` of a longest reduced word are a topological basis of `U_√h`. -/
theorem isTopologicalBasis_pbwElement {w : List I} (hw : C.IsLongestWord w) :
    Hadic.IsTopologicalBasis k (UhB.pbwElement k C (UhSqrt.parameter k) w) :=
  (Checks.SqrtBasis.isTopologicalBasis_uhSqrt k C hw).comp_equiv k
    ((Equiv.refl _).prodCongr (Equiv.prodComm (I →₀ ℕ) (Fin w.length → ℕ)))

/-- **The topological basis of `X_h`.**  For a longest reduced word the scaled monomials
`h^(‖n‖/2) e_h(n)` are a topological basis of the module `X_h`, in its own `√h`-adic topology. -/
theorem isTopologicalBasis_coreSubmodule {w : List I} (hw : C.IsLongestWord w) :
    Hadic.IsTopologicalBasis k (V := UhSqrt.coreSubmodule k C w)
      fun n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ) =>
        ⟨(X ^ (∑ r, n.1 r + (n.2.1.sum fun _ m => m) + ∑ r, n.2.2 r) : k⟦X⟧) •
          UhB.pbwElement k C (UhSqrt.parameter k) w n, smul_pbwElement_mem k C w n⟩ :=
  (isTopologicalBasis_pbwElement k C hw).convergentSpan_X_pow_smul _

/-- **`X_h` is not closed in `U_√h`.**  For a longest reduced word and a simple root `α`, the
series `∑ (√h H_α)^m`, whose coefficients along the basis of `X_h` do not tend to `0`, has a sum
in `U_√h`.  The sum lies in the closure of `X_h` and not in `X_h`. -/
theorem exists_hasSum_notMem_coreSubmodule {w : List I} (hw : C.IsLongestWord w) (i : I) :
    ∃ x : UhSqrt k C,
      Hadic.HasSum k (fun m : ℕ => (X ^ m : k⟦X⟧) • (C.d i • H k C _ i : UhSqrt k C) ^ m) x ∧
        x ∈ Hadic.closure k (UhSqrt.coreSubmodule k C w) ∧ x ∉ UhSqrt.coreSubmodule k C w := by
  obtain ⟨x, hx, h⟩ := exists_hasSum_notMem_convergentSpan (isTopologicalBasis_pbwElement k C hw)
    (p := fun n => ∑ r, n.1 r + (n.2.1.sum fun _ m => m) + ∑ r, n.2.2 r)
    (j := fun m => (0, Finsupp.single i m, 0))
    (fun m m' h => Finsupp.single_injective i (congrArg (fun n => n.2.1) h)) fun m => by simp
  refine ⟨x, ?_, h⟩
  simpa only [pbwElement_cartan, UhCartanSanity.cartanMonomial_single] using hx

/-- **The stability principle for `U_h`, `X_h` and `V_h`.**  For a longest reduced word, let `f` be
a linear endomorphism of `U_√h` that carries every `h^(‖n‖) e_h(n)` into the closure of the span of
these elements, the module `V_h`.  Then `f` carries `X_h` into itself. -/
theorem map_mem_coreSubmodule {w : List I} (hw : C.IsLongestWord w)
    (f : UhSqrt k C →ₗ[k⟦X⟧] UhSqrt k C)
    (hf : ∀ n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ),
      f ((X ^ (2 * (∑ r, n.1 r + (n.2.1.sum fun _ m => m) + ∑ r, n.2.2 r)) : k⟦X⟧) •
          UhB.pbwElement k C (UhSqrt.parameter k) w n) ∈
        Hadic.closure k (Submodule.span k⟦X⟧ (Set.range
          fun n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ) =>
            (X ^ (2 * (∑ r, n.1 r + (n.2.1.sum fun _ m => m) + ∑ r, n.2.2 r)) : k⟦X⟧) •
              (UhB.pbwElement k C (UhSqrt.parameter k) w n : UhSqrt k C))))
    {x : UhSqrt k C} (hx : x ∈ UhSqrt.coreSubmodule k C w) : f x ∈ UhSqrt.coreSubmodule k C w :=
  (isTopologicalBasis_pbwElement k C hw).map_mem_convergentSpan_of_map_mem_closure f hf hx

end LongestWord

end UhCoreSanity

end QuantumGroup
