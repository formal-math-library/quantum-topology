/-
Tests of the generators of Poincaré–Birkhoff–Witt type of the h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.PBW.DividedBasis
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiCartan
import Canon.Lemmas.QuantumGroup.SimpleRootVector.Uh
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Published3.QuantumGroup.PBWGenerator
import Canon.QuantumGroup.UhCore

/-!
# The generators `F_γ`, `H_i`, `E_γ` and their products by `h`, tested

* For a single letter `i` they are `F_i`, the `H_j` and `E_i` (`pbwGenerator_singleton`).
* Their weights are `-γ`, `0` and `γ` (`pbwGenerator_weight`).
* The elements of the topological basis of `U_h(𝔤)` are the ordered monomials in them, up to units
  (`pbwElement_eq`), and for a longest reduced word they generate `U_h(𝔤)` (`hom_ext_pbwGenerator`).
* The monomials in the products by `h` are the multiples `h^‖n‖ e_h(n)` (`X_pow_smul_pbwElement`),
  and in rank one the algebra that they generate contains neither `E` nor `H` (`notMem_adjoin`).
-/

noncomputable section

namespace Published3.DrinfeldJimbo.PBWGeneratorSanity

open PowerSeries QuantumGroup

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} [DecidableEq I] (C : CartanDatum I)
  (t : k⟦X⟧)

/-! ### Values -/

/-- Example: the generators of the word with the single letter `i` are `F_i`, the `H_j` and
`E_i`. -/
theorem pbwGenerator_singleton (i : I) :
    pbwGenerator k C t [i] (.inl 0) = UhB.F k C t i ∧
      (∀ j, pbwGenerator k C t [i] (.inr (.inl j)) = UhB.H k C t j) ∧
      pbwGenerator k C t [i] (.inr (.inr 0)) = UhB.E k C t i := by
  refine ⟨?_, fun j => rfl, ?_⟩
  · simp [pbwGenerator, UhB.negRootVector, rootVectorF]
  · simp [pbwGenerator, UhB.posRootVector, rootVectorE]

/-- Property: for the root `γ` of a position of the word, the generators `F_γ`, `H_j` and `E_γ` have
the weights `-γ`, `0` and `γ` under the Cartan generators. -/
theorem pbwGenerator_weight (w : List I) (i : I) :
    (∀ r, UhB.H k C t i * pbwGenerator k C t w (.inl r) -
        pbwGenerator k C t w (.inl r) * UhB.H k C t i =
      -(((C.wordRoot w r).sum fun j n => n * C.cartan i j) • pbwGenerator k C t w (.inl r))) ∧
    (∀ j, Commute (UhB.H k C t i) (pbwGenerator k C t w (.inr (.inl j)))) ∧
    ∀ r, UhB.H k C t i * pbwGenerator k C t w (.inr (.inr r)) -
        pbwGenerator k C t w (.inr (.inr r)) * UhB.H k C t i =
      ((C.wordRoot w r).sum fun j n => n * C.cartan i j) •
        pbwGenerator k C t w (.inr (.inr r)) := by
  have hK : ∀ i j, Commute (UhB.H k C t i) (UhB.K k C t j : UhB k C t) :=
    fun i j => (UhB.K_commute_H k C t j i).symm
  have hK' : ∀ i j, Commute (UhB.H k C t i) ((UhB.K k C t j)⁻¹ : (UhB k C t)ˣ) :=
    fun i j => (hK i j).units_inv_right
  exact ⟨fun r => UhB.H_mul_rootVectorF_sub k C t _ _ _ hK hK' w r i,
    fun j => UhB.H_mul_H k C t i j,
    fun r => UhB.H_mul_rootVectorE_sub k C t _ _ _ hK hK' w r i⟩

/-! ### The topological basis -/

omit [DecidableEq I] in
/-- The Cartan generators commute. -/
theorem commute_H (i j : I) : Commute (UhB.H k C t i) (UhB.H k C t j) :=
  UhB.H_mul_H k C t i j

/-- A product of multiples of commuting elements. -/
theorem noncommProd_smul {k A ι : Type*} [CommRing k] [Ring A] [Algebra k⟦X⟧ A]
    [DecidableEq ι] (s : Finset ι) (a : ι → k⟦X⟧) (x : ι → A) (h h') :
    s.noncommProd (fun j => a j • x j) h = (∏ j ∈ s, a j) • s.noncommProd x h' := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj,
      Finset.noncommProd_insert_of_notMem _ _ _ _ hj, ih, Finset.prod_insert hj,
      smul_mul_smul_comm]

/-- The monomial `∏ x_(F_r) ^ m_r · K_m · ∏ x_(H_j) ^ l_j · ∏ x_(E_r) ^ n_r` in a family `x` with
the indices of the generators, for an exponent `(m, l, n)`; the first and the last product are in
the decreasing order of the positions of the word. -/
def orderedMonomial (w : List I) (x : Fin w.length ⊕ I ⊕ Fin w.length → UhB k C t)
    (hx : ∀ i j, Commute (x (.inr (.inl i))) (x (.inr (.inl j))))
    (n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ)) : UhB k C t :=
  (List.ofFn fun r => x (.inl r) ^ n.1 r).reverse.prod *
    (UhB.rootK k C t (∑ r, n.1 r • C.wordRoot w r) : UhB k C t) *
    n.2.1.support.noncommProd (fun j => x (.inr (.inl j)) ^ n.2.1 j)
      (fun i _ j _ _ => (hx i j).pow_pow _ _) *
    (List.ofFn fun r => x (.inr (.inr r)) ^ n.2.2 r).reverse.prod

/-- The scalar `∏ d_j ^ l_j / ∏ [m_r]! [n_r]!` of an exponent `(m, l, n)`. -/
def scalar (w : List I) (n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ)) : k⟦X⟧ :=
  (∏ r, Ring.inverse (qFactorial (UhB.q k t ^ C.d (w.get r)) (n.1 r))) *
    (∏ j ∈ n.2.1.support, (C.d j : k⟦X⟧) ^ n.2.1 j) *
    ∏ r, Ring.inverse (qFactorial (UhB.q k t ^ C.d (w.get r)) (n.2.2 r))

/-- The sum `‖n‖` of the entries of an exponent. -/
def size {w : List I} (n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ)) : ℕ :=
  ∑ r, n.1 r + (n.2.1.sum fun _ m => m) + ∑ r, n.2.2 r

/-- Property: the element `e_h(n)` of the topological basis is a multiple of the monomial of
exponent `n` in the generators. -/
theorem pbwElement_eq (w : List I) (n) :
    UhB.pbwElement k C t w n = scalar k C t w n •
      orderedMonomial k C t w (pbwGenerator k C t w) (commute_H k C t) n := by
  have hH : UhB.cartanMonomial k C t n.2.1 = (∏ j ∈ n.2.1.support, (C.d j : k⟦X⟧) ^ n.2.1 j) •
      n.2.1.support.noncommProd (fun j => UhB.H k C t j ^ n.2.1 j)
        (fun i _ j _ _ => (commute_H k C t i j).pow_pow _ _) := by
    refine (Finset.noncommProd_congr rfl (fun j _ => ?_) _).trans
      (noncommProd_smul n.2.1.support (fun j => (C.d j : k⟦X⟧) ^ n.2.1 j)
        (fun j => UhB.H k C t j ^ n.2.1 j)
        (fun i _ j _ _ => (((commute_H k C t i j).pow_pow _ _).smul_left _).smul_right _) _)
    rw [UhB.simpleRootH, ← smul_pow, Nat.cast_smul_eq_nsmul]
  have h1 := pbwDividedF_eq_smul (UhB.q k t) C (UhB.E k C t) (UhB.F k C t)
    (fun i => (UhB.K k C t i : UhB k C t)) (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w n.1
  have h2 := pbwDividedE_eq_smul (UhB.q k t) C (UhB.E k C t) (UhB.F k C t)
    (fun i => (UhB.K k C t i : UhB k C t)) (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w n.2.2
  unfold UhB.pbwElement orderedMonomial scalar
  rw [h1, h2, hH]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  exact congrArg₂ (· • ·) (by ring) rfl

/-- Property: the monomials in the generators multiplied by `h` are, up to the same scalars, the
multiples `h^‖n‖ e_h(n)` of the elements of the topological basis. -/
theorem X_pow_smul_pbwElement (w : List I) (n) :
    (X ^ size n : k⟦X⟧) • UhB.pbwElement k C t w n = scalar k C t w n •
      orderedMonomial k C t w (rescaledGenerator k C t w)
        (fun i j => ((commute_H k C t i j).smul_left _).smul_right _) n := by
  have h1 := prod_reverse_ofFn_smul (fun r => (X : k⟦X⟧) ^ n.1 r)
    fun r => pbwGenerator k C t w (.inl r) ^ n.1 r
  have h2 := noncommProd_smul n.2.1.support (fun j => (X : k⟦X⟧) ^ n.2.1 j)
    (fun j => pbwGenerator k C t w (.inr (.inl j)) ^ n.2.1 j)
    (fun i _ j _ _ => (((commute_H k C t i j).pow_pow _ _).smul_left _).smul_right _)
    (fun i _ j _ _ => (commute_H k C t i j).pow_pow _ _)
  have h3 := prod_reverse_ofFn_smul (fun r => (X : k⟦X⟧) ^ n.2.2 r)
    fun r => pbwGenerator k C t w (.inr (.inr r)) ^ n.2.2 r
  rw [pbwElement_eq, smul_comm]
  unfold orderedMonomial
  simp only [rescaledGenerator, smul_pow]
  rw [h1, h2, h3, size, Finsupp.sum, pow_add, pow_add, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  exact congrArg₂ (· • ·) (by ring) rfl

/-- Property: for a longest reduced word the generators generate `U_h(𝔤)` as a topological algebra:
two algebra maps to a separated algebra that agree on them are equal. -/
theorem hom_ext_pbwGenerator {k I : Type*} [Field k] [Algebra ℚ k] [Fintype I] [DecidableEq I]
    {C : CartanDatum I} {t : k⟦X⟧} (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {w : List I}
    (hw : C.IsLongestWord w) {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B] {φ ψ : UhB k C t →ₐ[k⟦X⟧] B}
    (h : ∀ x, φ (pbwGenerator k C t w x) = ψ (pbwGenerator k C t w x)) : φ = ψ := by
  refine UhB.hom_ext (fun i => ?_) (fun i => ?_) fun i => h (.inr (.inl i))
  · obtain ⟨r, hr⟩ := hw.exists_wordRoot_eq_single C i
    rw [← UhB.posRootVector_eq_E hC ht hw.1 r hr]
    exact h (.inr (.inr r))
  · obtain ⟨r, hr⟩ := hw.exists_wordRoot_eq_single C i
    rw [← UhB.negRootVector_eq_F hC ht hw.1 r hr]
    exact h (.inl r)

/-- Non-example: in rank one neither `E` nor `H` is congruent modulo `h` to an element of the
algebra generated by the products by `h`, so they do not lie in the closure of this algebra. -/
theorem notMem_adjoin [Nontrivial k] (C : CartanDatum (Fin 1)) (w : List (Fin 1)) {y : UhB k C t}
    (hy : y ∈ Algebra.adjoin k⟦X⟧ (Set.range (rescaledGenerator k C t w))) (z : UhB k C t) :
    UhB.E k C t 0 ≠ y + (X : k⟦X⟧) • z ∧ UhB.H k C t 0 ≠ y + (X : k⟦X⟧) • z := by
  have h : ∃ (c : k⟦X⟧) (u : UhB k C t), y = algebraMap k⟦X⟧ _ c + (X : k⟦X⟧) • u := by
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      exact ⟨0, pbwGenerator k C t w x, by rw [map_zero, zero_add, rescaledGenerator]⟩
    | algebraMap c => exact ⟨c, 0, by rw [smul_zero, add_zero]⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, u, rfl⟩ := ha
      obtain ⟨d, v, rfl⟩ := hb
      exact ⟨c + d, u + v, by rw [map_add, smul_add, add_add_add_comm]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨c, u, rfl⟩ := ha
      obtain ⟨d, v, rfl⟩ := hb
      refine ⟨c * d, c • v + d • u + (X : k⟦X⟧) • (u * v), ?_⟩
      rw [map_mul, add_mul, mul_add, mul_add, smul_add, smul_add]
      simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        smul_smul]
      rw [mul_comm d X]
      abel
  obtain ⟨c, u, rfl⟩ := h
  constructor <;> intro h
  · have h1 := congrArg (fun a => constantCoeff (UhB.rankOneRep k C t a 0 1)) h
    simp [UhB.rankOneRep_E, Algebra.algebraMap_eq_smul_one] at h1
  · have h1 := congrArg (fun a => constantCoeff (UhB.rankOneRep k C t a 0 0)) h
    have h2 := congrArg (fun a => constantCoeff (UhB.rankOneRep k C t a 1 1)) h
    simp only [UhB.rankOneRep_H, Algebra.algebraMap_eq_smul_one, map_add, map_smul, map_one,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, map_mul,
      constantCoeff_X, zero_mul, add_zero, mul_one] at h1 h2
    have h3 : (1 : k) = -1 := by
      trans constantCoeff c
      · simpa using h1
      · simpa using h2.symm
    have h4 : algebraMap ℚ k 2 = 0 := by
      rw [map_ofNat, ← one_add_one_eq_two]
      nth_rw 2 [h3]
      exact add_neg_cancel 1
    exact two_ne_zero ((algebraMap ℚ k).injective (h4.trans (map_zero _).symm))

end Published3.DrinfeldJimbo.PBWGeneratorSanity

end
