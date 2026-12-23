/-
Tests for the expansion algorithm for q-characters.
-/
import Canon.Lemmas.QuantumAffine.AlgorithmStages
import Canon.Lemmas.QuantumAffine.AlgorithmUnique
import Canon.Lemmas.QuantumAffine.Expansion
import Canon.Lemmas.QuantumAffine.StringCharacter
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.QuantumGroup.QuantumAffineAlgorithm
import Canon.QuantumGroup.QuantumAffineQCharacter.Sanity
import Canon.QuantumGroup.QuantumAffineRepGroup.Sanity

/-!
# Tests for the algorithm

* The order of monomials: in rank one it is that of the total exponents with steps of two, so it
  relates monomials that no product of the `A` relates, and none of equal weight.
* Orders of the weights exist in finite type, and their opposites are none.
* The expansions of a variable and of the string `Y_{j,b} Y_{j,b q_j²}` at the node `j`, which have
  two and three terms; the update adds `t (s - s_i)` to the colour and takes the larger of the old
  coefficient and the new colour; the nodes may be taken in any order, and finished runs do not
  depend on the order of the weights.
* A complete run for quantum affine `sl(2)` from `Y_a`, which ends after two steps with
  `Y_a + Y_{a q²}⁻¹` and does not fail at the second monomial, which is not dominant; and the runs
  from `Y_b Y_{b q²}`, which expand its three monomials from the top down.
-/

namespace QuantumGroup

namespace QuantumAffineAlgorithmSanity

open QuantumGroup.QuantumAffine
open _root_.QuantumAffine (monomialWeight monomialWeight_single)
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- A product with `A⁻¹` is lower, and no monomial is below itself. -/
theorem monomialBelow_aExponent (hC : C.IsFiniteType) (i : I) (a : ℂˣ) (m : I × ℂˣ →₀ ℤ) :
    MonomialBelow C (m - aExponent C q i a) m ∧ ¬ MonomialBelow C m m :=
  ⟨monomialBelow_of_aProduct (q := q) hC (β := Finsupp.single (i, a) 1) (by simp)
      (by simp [aProduct]),
    fun h => h.1 rfl⟩

/-- In rank one a monomial is below another exactly when the total exponent is lower by a positive
even number. -/
theorem monomialBelow_slTwo_iff (n m : Fin 1 × ℂˣ →₀ ℤ) :
    MonomialBelow (CartanDatum.typeA 1) n m ↔
      ∃ k : ℕ, 0 < k ∧ monomialWeight m 0 - monomialWeight n 0 = 2 * k := by
  have hmul : ∀ v : Fin 1 → ℤ, ((CartanDatum.typeA 1).cartan *ᵥ v) 0 = 2 * v 0 := fun v => by
    simp [Matrix.mulVec, dotProduct, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]
  constructor
  · rintro ⟨hne, v, hv⟩
    refine ⟨v 0, Nat.pos_of_ne_zero fun h0 => hne ?_, (congrFun hv 0).trans (hmul _)⟩
    funext i
    obtain rfl := Fin.eq_zero i
    have := (congrFun hv 0).trans (hmul _)
    simp only [Pi.sub_apply, h0] at this
    omega
  · rintro ⟨k, hk, h⟩
    refine ⟨fun he => by rw [he] at h; omega, fun _ => k, funext fun i => ?_⟩
    obtain rfl := Fin.eq_zero i
    rw [hmul]
    exact h

/-- The weights decide: `Y_b⁻¹` is below `Y_a` whatever `a` and `b` are, also where no product of
the `A` relates the two, and `Y_a` is never below `Y_b`, nor `m A` below `m`. -/
theorem monomialBelow_examples (q' a b c : ℂˣ) (m : Fin 1 × ℂˣ →₀ ℤ) :
    MonomialBelow (CartanDatum.typeA 1) (Finsupp.single (0, b) (-1)) (Finsupp.single (0, a) 1) ∧
      ¬ MonomialBelow (CartanDatum.typeA 1) (Finsupp.single (0, a) 1) (Finsupp.single (0, b) 1) ∧
      ¬ MonomialBelow (CartanDatum.typeA 1) (m + aExponent (CartanDatum.typeA 1) q' 0 c) m := by
  refine ⟨(monomialBelow_slTwo_iff _ _).2 ⟨1, one_pos, by simp [monomialWeight_single]⟩,
    fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk, hd⟩ := (monomialBelow_slTwo_iff _ _).1 h
    simp [monomialWeight_single] at hd
    omega
  · obtain ⟨k, hk, hd⟩ := (monomialBelow_slTwo_iff _ _).1 h
    rw [map_add, monomialWeight_aExponent] at hd
    simp [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A] at hd
    omega

/-- For a Cartan matrix of finite type being below is transitive. -/
theorem monomialBelow_trans (hC : C.IsFiniteType) {l n m : I × ℂˣ →₀ ℤ}
    (h : MonomialBelow C l n) (h' : MonomialBelow C n m) : MonomialBelow C l m :=
  h.trans hC h'

/-- In finite type the algorithm has an order of the weights to go through. -/
theorem exists_weightOrder (hC : C.IsFiniteType) :
    ∃ r : (I → ℤ) → (I → ℤ) → Prop, IsWeightOrder C r :=
  exists_isWeightOrder hC

/-- The order is compatible with the partial order, so its opposite is no order to use, and
neither is a relation that relates nothing. -/
theorem not_isWeightOrder_examples {r : (Fin 1 → ℤ) → (Fin 1 → ℤ) → Prop}
    (hr : IsWeightOrder (CartanDatum.typeA 1) r) :
    ¬ IsWeightOrder (CartanDatum.typeA 1) (fun μ ν => r ν μ) ∧
      ¬ IsWeightOrder (CartanDatum.typeA 1) (fun _ _ => False) := by
  have : IsStrictTotalOrder (Fin 1 → ℤ) r := hr.1
  have hlow := (monomialBelow_examples 1 1 1 1 0).1
  exact ⟨fun h => irrefl (r := r) _ (_root_.trans (r := r) (hr.2 _ _ hlow) (h.2 _ _ hlow)),
    fun h => h.2 _ _ hlow⟩

/-- The order is total: in rank one the partial order of the weights, the steps up by positive
multiples of `2`, is a strict order compatible with itself that leaves `0` and `1` incomparable,
so it is no order to use. -/
theorem not_isWeightOrder_dominance :
    ¬ IsWeightOrder (CartanDatum.typeA 1)
      (fun μ ν => ∃ k : ℕ, 0 < k ∧ ν 0 = μ 0 + 2 * (k : ℤ)) := fun h => by
  obtain ⟨k, hk, e⟩ | e | ⟨k, hk, e⟩ :=
    @trichotomous _ _ h.1.toTrichotomous (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ))
  · have : (1 : ℤ) = 0 + 2 * (k : ℤ) := e
    omega
  · exact absurd (congrFun e 0) (by decide)
  · have : (0 : ℤ) = 1 + 2 * (k : ℤ) := e
    omega

omit [Fintype I] in
/-- The part at a node keeps that node's exponents and its polynomial has the points as roots. -/
theorem nodePart_single (i j : I) (a : ℂˣ) :
    nodePart j (Finsupp.single (i, a) (1 : ℤ)) =
      if i = j then Finsupp.single (0, a) 1 else 0 := by
  refine Finsupp.ext fun ⟨z, b⟩ => ?_
  obtain rfl := Fin.eq_zero z
  change (Finsupp.single (i, a) (1 : ℤ)) (j, b) = _
  split_ifs with h
  · subst h
    simp [Finsupp.single_apply]
  · rw [Finsupp.single_eq_of_ne (fun e => h (congrArg Prod.fst e).symm)]
    rfl

/-- Example. The expansion of a variable `Y_{j,b}` at its node has the two terms `Y_{j,b}` and
`Y_{j,b} A_{j,b q_j}⁻¹`. -/
theorem isSl2Expansion_single (j : I) (b : ℂˣ) (hq : ¬ IsOfFinOrder (qPow C q j)) :
    IsSl2Expansion C q j (Finsupp.single (j, b) 1)
      (Finsupp.single (Finsupp.single (j, b) 1) 1 +
        Finsupp.single (Finsupp.single (j, b) 1 - aExponent C q j (b * qPow C q j)) 1) := by
  classical
  set r := qPow C q j with hr
  have hr0 : qPow CartanDatum.slTwo r 0 = r := by
    simp [qPow, CartanDatum.slTwo, CartanDatum.typeA, CartanDatum.ofSymm]
  have hv : (qPow (CartanDatum.typeA 1) r 0 : ℂ) -
      ((qPow (CartanDatum.typeA 1) r 0)⁻¹ : ℂˣ) ≠ 0 := by
    rw [show qPow (CartanDatum.typeA 1) r 0 = r from hr0, sub_ne_zero]
    intro e
    exact hq (isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, by
      rw [pow_two]; nth_rewrite 2 [Units.ext e]; rw [mul_inv_cancel]⟩)
  refine ⟨fun c => by rw [Finsupp.single_apply]; split <;> simp,
    QuantumAffineRepGroupSanity.evalModule r (b * r) hv, ?_, ?_, ?_⟩
  · exact (QuantumAffineModuleSanity.eval_isKirillovReshetikhin _ r (b * r) hv).2.2.1
  · refine ⟨RepModule.of (evalEnd (CartanDatum.typeA 1) r (b * r) hv) ![1, 0], ?_⟩
    have hP : (fun z : Fin 1 => if z = 0 then
        krPolynomial (CartanDatum.typeA 1) r 0 1
          (b * r * (qPow (CartanDatum.typeA 1) r 0)⁻¹) else 1) =
        fun _ => nodePolynomial (nodePart j (Finsupp.single (j, b) 1)) := funext fun z => by
      rw [nodePart_single, if_pos rfl, if_pos (Fin.eq_zero z),
        show qPow (CartanDatum.typeA 1) r 0 = r from hr0, mul_inv_cancel_right]
      simp [nodePolynomial, krPolynomial]
    exact hP ▸ QuantumAffineModuleSanity.eval_isHighestLWeightVector _ r (b * r) hv 0
  · refine ⟨Finsupp.single 0 1 + Finsupp.single (Finsupp.single (b * r) 1) 1, ?_, ?_⟩
    · change qCharacter (CartanDatum.typeA 1) r
        (RepModule (evalEnd (CartanDatum.typeA 1) r (b * r) hv)) = _
      rw [QuantumAffineQCharacterSanity.eval_qCharacter _ r (b * r) hv
        (by rwa [show qPow (CartanDatum.typeA 1) r 0 = r from hr0])]
      rw [Finsupp.sum_add_index' (fun β => by simp) (fun β t₁ t₂ => by simp),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        Finsupp.sum_zero_index, sub_zero, Finsupp.sum_single_index (by simp), one_smul,
        nodePart_single, if_pos rfl]
      rw [show qPow (CartanDatum.typeA 1) r 0 = r from hr0, mul_inv_cancel_right]
      congr 2
      rw [show CartanDatum.slTwo = CartanDatum.typeA 1 from rfl,
        QuantumAffineQCharacterSanity.aExponent_slTwo]
      rw [mul_inv_cancel_right, Finsupp.single_neg]
      abel
    · rw [Finsupp.sum_add_index' (fun β => by simp) (fun β t₁ t₂ => by simp),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp

/-- Value. The expansion of `Y_{j,b} Y_{j,b r²}` at `j`, with `r = q_j`, has three terms, one less
than the product of the expansions of the two variables: the module at the node is the simple one,
not the tensor product of two. -/
theorem isSl2Expansion_string (j : I) (b r : ℂˣ) (hr : qPow C q j = r) (hq : ¬ IsOfFinOrder r)
    (m : I × ℂˣ →₀ ℤ) (hm : m = Finsupp.single (j, b) 1 + Finsupp.single (j, b * r ^ 2) 1) :
    IsSl2Expansion C q j m
      (Finsupp.single m 1 + Finsupp.single (m - aExponent C q j (b * r ^ 3)) 1 +
        Finsupp.single (m - (aExponent C q j (b * r ^ 3) + aExponent C q j (b * r))) 1) := by
  classical
  subst hr
  have hne : b ≠ b * qPow C q j ^ 2 := fun h => hq (isOfFinOrder_iff_pow_eq_one.2
    ⟨2, two_pos, mul_eq_left.1 h.symm⟩)
  have hpart : nodePart j m =
      Finsupp.single (0, b) 1 + Finsupp.single (0, b * qPow C q j ^ 2) 1 := by
    have hadd : ∀ x y : I × ℂˣ →₀ ℤ, nodePart j (x + y) = nodePart j x + nodePart j y :=
      fun _ _ => Finsupp.ext fun _ => rfl
    rw [hm, hadd, nodePart_single, nodePart_single, if_pos rfl, if_pos rfl]
  have hpoly : nodePolynomial (nodePart j m) = (1 - Polynomial.C (b : ℂ) * Polynomial.X) *
      (1 - Polynomial.C ((b * qPow C q j ^ 2 : ℂˣ) : ℂ) * Polynomial.X) := by
    rw [hpart, nodePolynomial, Finsupp.prod_add_index_of_disjoint]
    · simp
    · simp [hne]
  obtain ⟨W, hW, ⟨v, hv⟩, hχ⟩ := exists_slTwo_string_two hq b
  refine ⟨fun c => ?_, W, hW, ⟨v, by simpa only [hpoly] using hv⟩,
    Finsupp.single 0 1 + Finsupp.single (Finsupp.single (b * qPow C q j ^ 3) 1) 1 +
      Finsupp.single (Finsupp.single (b * qPow C q j ^ 3) 1 +
        Finsupp.single (b * qPow C q j) 1) 1, ?_, ?_⟩
  · simp only [hm, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> simp
  · rw [hχ, hpart]
    simp [Finsupp.sum_add_index', add_smul]
  · simp [Finsupp.sum_add_index', add_smul]

/-- Example. For `sl(2)`, whatever order of the weights is chosen, a run from `Y_a` does two steps
and ends with `Y_a + Y_{a q²}⁻¹`. -/
theorem algorithm_slTwo (a : ℂˣ) (hq : ¬ IsOfFinOrder q)
    {ρ : (Fin 1 → ℤ) → (Fin 1 → ℤ) → Prop} (hρ : IsWeightOrder (CartanDatum.typeA 1) ρ) :
    ∃ S, AlgorithmReaches (CartanDatum.typeA 1) q ρ (Finsupp.single (0, a) 1) S 2 ∧
      S.IsFinished ∧
      S.s (Finsupp.single (0, a) 1) = 1 ∧ S.s (Finsupp.single (0, a * q ^ 2) (-1)) = 1 := by
  classical
  have hr : qPow (CartanDatum.typeA 1) q 0 = q := by
    simp [qPow, CartanDatum.typeA, CartanDatum.ofSymm]
  set top : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, a) 1 with htop
  set low : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, a * q ^ 2) (-1) with hlow
  have hlt : top - aExponent (CartanDatum.typeA 1) q 0 (a * q) = low := by
    rw [QuantumAffineQCharacterSanity.aExponent_slTwo, htop, hlow, mul_inv_cancel_right, mul_assoc,
      ← pow_two, Finsupp.single_neg]
    abel
  have hne : low ≠ top := fun h => by
    have := DFunLike.congr_fun h (0, a)
    simp [htop, hlow, Finsupp.single_apply] at this
    split at this <;> simp at this
  have hexp : IsSl2Expansion (CartanDatum.typeA 1) q 0 top
      (Finsupp.single top 1 + Finsupp.single low 1) := by
    have := isSl2Expansion_single (CartanDatum.typeA 1) q 0 a (by rwa [hr])
    rwa [hr, hlt] at this
  have hbelow : MonomialBelow (CartanDatum.typeA 1) low top :=
    (monomialBelow_examples q a (a * q ^ 2) 1 0).1
  have : IsStrictTotalOrder (Fin 1 → ℤ) ρ := hρ.1
  let L : Fin 1 → (Fin 1 × ℂˣ →₀ ℤ) →₀ ℕ := fun _ => Finsupp.single top 1 + Finsupp.single low 1
  set S₀ : _root_.QuantumAffine.Algorithm.State (Fin 1) :=
    _root_.QuantumAffine.Algorithm.start top with hS₀
  have ht : S₀.s top ≠ 0 := by simp [hS₀, _root_.QuantumAffine.Algorithm.start]
  have hL : ∀ j, S₀.c j top < S₀.s top → IsSl2Expansion (CartanDatum.typeA 1) q j top (L j) :=
    fun j _ => by rw [Fin.eq_zero j]; exact hexp
  set S₁ := S₀.process (CartanDatum.typeA 1) q L top ht hL with hS₁
  have h1 : ∀ n, S₁.s n = (if n = top then 1 else 0) + if n = low then 1 else 0 := by
    intro n
    rcases eq_or_ne n top with rfl | hn
    · simp [hS₁, hS₀, _root_.QuantumAffine.Algorithm.State.process,
        _root_.QuantumAffine.Algorithm.start, hne.symm]
    · simp [hS₁, hS₀, L, _root_.QuantumAffine.Algorithm.State.process,
        _root_.QuantumAffine.Algorithm.State.newColour, _root_.QuantumAffine.Algorithm.start, hn,
        Finsupp.single_apply, eq_comm]
  have hc1 : ∀ n, S₁.c 0 n = S₁.s n := by
    intro n
    rw [h1]
    rcases eq_or_ne n top with rfl | hn
    · simp [hS₁, hS₀, _root_.QuantumAffine.Algorithm.State.process,
        _root_.QuantumAffine.Algorithm.State.newColour, _root_.QuantumAffine.Algorithm.start,
        hne.symm]
    · simp [hS₁, hS₀, L, _root_.QuantumAffine.Algorithm.State.process,
        _root_.QuantumAffine.Algorithm.State.newColour, _root_.QuantumAffine.Algorithm.start, hn,
        Finsupp.single_apply, eq_comm]
  have hsupp : ∀ n, S₁.s n ≠ 0 → n = top ∨ n = low := fun n hn => by
    by_contra h
    push Not at h
    simp [h1, h.1, h.2] at hn
  have hd₁ : S₁.done = {top} := by
    simp [hS₁, hS₀, _root_.QuantumAffine.Algorithm.State.process,
      _root_.QuantumAffine.Algorithm.start]
  have r1 : AlgorithmReaches (CartanDatum.typeA 1) q ρ top S₁ 1 := by
    refine AlgorithmReaches.start.step (m := top)
      ⟨hρ, Finset.notMem_empty _, ht, fun n hn hn' => ?_⟩ ⟨fun j _ b => ?_, ht, L, hL, rfl⟩
    · by_cases he : n = top
      · subst he
        exact absurd hn (irrefl (r := ρ) _)
      · exact absurd (Finsupp.single_eq_of_ne he) hn'
    · rw [htop, Finsupp.single_apply]; split <;> simp
  let L' : Fin 1 → (Fin 1 × ℂˣ →₀ ℤ) →₀ ℕ := fun _ => 0
  have hl : S₁.s low ≠ 0 := by simp [h1]
  have hfull : ∀ j, ¬ S₁.c j low < S₁.s low := fun j => by rw [Fin.eq_zero j, hc1]; omega
  set S₂ := S₁.process (CartanDatum.typeA 1) q L' low hl fun j hj => absurd hj (hfull j) with hS₂
  have hfinal : ∀ n, S₂.s n = S₁.s n := by
    intro n
    simp [hS₂, L', _root_.QuantumAffine.Algorithm.State.process,
      _root_.QuantumAffine.Algorithm.State.newColour, hc1]
    by_cases hn : n = low <;> simp [hn]
  refine ⟨S₂, r1.step (m := low) ⟨hρ, by simp [hd₁, hne], hl, fun n hn hn' => ?_⟩
    ⟨fun j hj => absurd hj (hfull j), hl, L', fun j hj => absurd hj (hfull j), rfl⟩,
    fun n hn => ?_, ?_, ?_⟩
  · rcases hsupp n hn' with rfl | rfl
    · simp [hd₁]
    · exact absurd hn (irrefl (r := ρ) _)
  · rw [hfinal] at hn
    rcases hsupp n hn with rfl | rfl <;>
      simp [hS₂, hd₁, _root_.QuantumAffine.Algorithm.State.process]
  · rw [hfinal, h1]; simp [hne.symm]
  · rw [hfinal, h1]; simp [hne]

/-- At the start exactly the first monomial may be expanded. -/
theorem canExpand_start {r : (I → ℤ) → (I → ℤ) → Prop} (hr : IsWeightOrder C r)
    (top m : I × ℂˣ →₀ ℤ) :
    CanExpand C r (_root_.QuantumAffine.Algorithm.start top) m ↔ m = top := by
  have : IsStrictTotalOrder (I → ℤ) r := hr.1
  constructor
  · intro h
    by_contra hne
    exact h.2.2.1 (Finsupp.single_eq_of_ne hne)
  · rintro rfl
    refine ⟨hr, Finset.notMem_empty _, by simp [_root_.QuantumAffine.Algorithm.start],
      fun n hn hn' => ?_⟩
    by_cases he : n = m
    · subst he
      exact absurd hn (irrefl (r := r) _)
    · exact absurd (Finsupp.single_eq_of_ne he) hn'

/-- A monomial waits for the monomials of higher weight that are present and not processed, also
for those that it is no quotient of by factors `A`. -/
theorem not_canExpand_of_higher {r : (I → ℤ) → (I → ℤ) → Prop} (hr : IsWeightOrder C r)
    (S : _root_.QuantumAffine.Algorithm.State I)
    (m m' : I × ℂˣ →₀ ℤ) (h : MonomialBelow C m m') (hs : S.s m' ≠ 0) (hd : m' ∉ S.done) :
    ¬ CanExpand C r S m :=
  fun hc => hd (hc.2.2.2 m' (hr.2 _ _ h) hs)

/-- In every state that is reached, a monomial with nonzero coefficient or colour is the first one
times a product of `A⁻¹`. -/
theorem algorithm_support (top : I × ℂˣ →₀ ℤ)
    {S : _root_.QuantumAffine.Algorithm.State I} {k : ℕ}
    {r : (I → ℤ) → (I → ℤ) → Prop} (h : AlgorithmReaches C q r top S k) (n : I × ℂˣ →₀ ℤ) :
    (S.s n ≠ 0 ∨ ∃ j, S.c j n ≠ 0) → ∃ β, n + aProduct C q β = top := by
  classical
  induction h generalizing n with
  | start =>
    rintro (h | ⟨j, h⟩)
    · refine ⟨0, ?_⟩
      by_contra hne
      have e : n ≠ top := fun e => hne (by simp [e, aProduct])
      exact h (by simp [_root_.QuantumAffine.Algorithm.start, e.symm])
    · exact absurd rfl h
  | @step S S' k m hr hm hE ih =>
    obtain ⟨-, -, L, hL, rfl⟩ := hE
    have hcol : ∀ j n, S.newColour L m j n ≠ 0 →
        ∃ β, n + aProduct C q β = top := by
      intro j n hn
      by_cases hnm : n = m
      · exact hnm ▸ ih m (Or.inl hm.2.2.1)
      · simp only [_root_.QuantumAffine.Algorithm.State.newColour, if_neg hnm] at hn
        by_cases hc : S.c j n = 0
        · rw [hc, zero_add] at hn
          obtain ⟨-, W, -, -, T, -, hT⟩ := hL j (by have := left_ne_zero_of_mul hn; omega)
          have hn' := right_ne_zero_of_mul hn
          simp only [hT, Finsupp.sum, Finsupp.finsetSum_apply] at hn'
          obtain ⟨γ, -, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn'
          rw [Finsupp.single_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hγ
          obtain ⟨β, hβ⟩ := ih m (Or.inl hm.2.2.1)
          refine ⟨β + γ.mapDomain (fun b => (j, b)), ?_⟩
          have hadd : ∀ β β', aProduct C q (β + β') = aProduct C q β + aProduct C q β' :=
            fun β β' => Finsupp.sum_add_index' (fun _ => zero_smul _ _)
              fun _ b₁ b₂ => add_smul b₁ b₂ _
          have hmap : aProduct C q (γ.mapDomain fun b => (j, b)) =
              γ.sum fun b k => k • aExponent C q j b :=
            Finsupp.sum_mapDomain_index (fun _ => zero_smul _ _) fun _ b₁ b₂ => add_smul b₁ b₂ _
          rw [hadd, hmap, ← hγ.1, ← hβ]
          simp only [Finsupp.sum]
          abel
        · exact ih n (Or.inr ⟨j, hc⟩)
    rintro (h | ⟨j, h⟩)
    · by_cases hnm : n = m
      · exact hnm ▸ ih m (Or.inl hm.2.2.1)
      · simp only [_root_.QuantumAffine.Algorithm.State.process, Finsupp.onFinset_apply,
          if_neg hnm] at h
        by_cases hs : S.s n = 0
        · obtain ⟨j, -, hj⟩ : ∃ j ∈ (Finset.univ : Finset I),
              S.newColour L m j n ≠ 0 := by
            by_contra hall
            push Not at hall
            exact h (by rw [hs, Nat.max_eq_right (Nat.zero_le _)]
                        exact Nat.eq_zero_of_le_zero (Finset.sup_le fun j hj => (hall j hj).le))
          exact hcol j n hj
        · exact ih n (Or.inl hs)
    · exact hcol j n h

/-- After `k` steps `k` monomials are processed, and each of them has nonzero coefficient. -/
theorem algorithm_done (top : I × ℂˣ →₀ ℤ)
    {S : _root_.QuantumAffine.Algorithm.State I} {k : ℕ}
    {r : (I → ℤ) → (I → ℤ) → Prop} (h : AlgorithmReaches C q r top S k) :
    S.done.card = k ∧ ∀ n ∈ S.done, S.s n ≠ 0 := by
  classical
  induction h with
  | start => simp [_root_.QuantumAffine.Algorithm.start]
  | @step S S' k m _ hm hE ih =>
    obtain ⟨-, -, L, -, rfl⟩ := hE
    refine ⟨?_, fun n hn => ?_⟩
    · simp [_root_.QuantumAffine.Algorithm.State.process, Finset.card_insert_of_notMem hm.2.1, ih.1]
    · rcases Finset.mem_insert.1 hn with rfl | hn
      · simpa [_root_.QuantumAffine.Algorithm.State.process] using hm.2.2.1
      · have hne : n ≠ m := fun e => hm.2.1 (e ▸ hn)
        have := ih.2 n hn
        simp only [_root_.QuantumAffine.Algorithm.State.process, Finsupp.onFinset_apply,
          if_neg hne, ne_eq]
        exact fun e => this (Nat.max_eq_zero_iff.1 e).1

/-- At the start the algorithm fails exactly when the first monomial is not dominant. -/
theorem failsAt_start_iff {r : (I → ℤ) → (I → ℤ) → Prop} (hr : IsWeightOrder C r)
    (top : I × ℂˣ →₀ ℤ) :
    (_root_.QuantumAffine.Algorithm.start top).FailsAt C r top ↔
      ¬ ∀ j, IsDominantAt j top := by
  refine ⟨fun h hd => h.2 fun j _ => hd j, fun h => ⟨(canExpand_start C hr top top).2 rfl,
    fun hA => h fun j => hA j (by simp [_root_.QuantumAffine.Algorithm.start])⟩⟩

/-- From the start at `Y⁻¹` the algorithm makes no step. -/
theorem no_step_from_inv (a : ℂˣ) (q : ℂˣ) {r : (Fin 1 → ℤ) → (Fin 1 → ℤ) → Prop}
    (hr : IsWeightOrder (CartanDatum.typeA 1) r)
    (S : _root_.QuantumAffine.Algorithm.State (Fin 1)) (k : ℕ)
    (h : AlgorithmReaches (CartanDatum.typeA 1) q r (Finsupp.single (0, a) (-1)) S k) :
    k = 0 := by
  induction h with
  | start => rfl
  | @step S₀ S' k' m hr₀ hm hE ih =>
    exfalso
    subst ih
    cases hr₀
    obtain rfl := (canExpand_start _ hr _ _).1 hm
    have hd := hE.1 0 (by simp [_root_.QuantumAffine.Algorithm.start]) a
    rw [Finsupp.single_eq_same] at hd
    omega

/-- The start at a variable expands to the two terms of the fundamental module, each of coefficient
one, and counts the variable as expanded; the start at an inverse variable has no expansion. -/
theorem isExpansion_start (a : ℂˣ) (hq : ¬ IsOfFinOrder q)
    (S' : _root_.QuantumAffine.Algorithm.State (Fin 1)) :
    (IsExpansion (CartanDatum.typeA 1) q
        (_root_.QuantumAffine.Algorithm.start (Finsupp.single (0, a) 1))
        (Finsupp.single (0, a) 1) S' →
      S'.s (Finsupp.single (0, a * q ^ 2) (-1)) = 1 ∧ S'.done = {Finsupp.single (0, a) 1}) ∧
    ¬ IsExpansion (CartanDatum.typeA 1) q
      (_root_.QuantumAffine.Algorithm.start (Finsupp.single (0, a) (-1)))
      (Finsupp.single (0, a) (-1)) S' := by
  classical
  have hr : qPow (CartanDatum.typeA 1) q 0 = q := by
    simp [qPow, CartanDatum.typeA, CartanDatum.ofSymm]
  set top : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, a) 1 with htop
  set low : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, a * q ^ 2) (-1) with hlow
  have hlt : top - aExponent (CartanDatum.typeA 1) q 0 (a * q) = low := by
    rw [QuantumAffineQCharacterSanity.aExponent_slTwo, htop, hlow, mul_inv_cancel_right, mul_assoc,
      ← pow_two, Finsupp.single_neg]
    abel
  have hne : low ≠ top := fun h => by
    have := DFunLike.congr_fun h (0, a)
    simp [htop, hlow, Finsupp.single_apply] at this
    split at this <;> simp at this
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨-, -, L, hL, rfl⟩
    have hexp : IsSl2Expansion (CartanDatum.typeA 1) q 0 top
        (Finsupp.single top 1 + Finsupp.single low 1) := by
      have := isSl2Expansion_single (CartanDatum.typeA 1) q 0 a (by rwa [hr])
      rwa [hr, hlt] at this
    have hL0 : L 0 = Finsupp.single top 1 + Finsupp.single low 1 :=
      (hL 0 (by simp [_root_.QuantumAffine.Algorithm.start])).eq hq hexp
    constructor
    · simp [_root_.QuantumAffine.Algorithm.State.process,
        _root_.QuantumAffine.Algorithm.State.newColour, _root_.QuantumAffine.Algorithm.start,
        hne, hne.symm, hL0]
    · simp [_root_.QuantumAffine.Algorithm.State.process, _root_.QuantumAffine.Algorithm.start]
  · have := h.1 0 (by simp [_root_.QuantumAffine.Algorithm.start]) a
    simp at this

/-- With `Y_a` and `Y_b⁻¹` present the one of higher weight is expanded first, and the other only
after it, whatever `b` is. -/
theorem canExpand_pair (a b : ℂˣ) {r : (Fin 1 → ℤ) → (Fin 1 → ℤ) → Prop}
    (hr : IsWeightOrder (CartanDatum.typeA 1) r) (S : _root_.QuantumAffine.Algorithm.State (Fin 1))
    (hs : ∀ n, S.s n ≠ 0 ↔ n = Finsupp.single (0, a) 1 ∨ n = Finsupp.single (0, b) (-1)) :
    (S.done = ∅ → CanExpand (CartanDatum.typeA 1) r S (Finsupp.single (0, a) 1) ∧
      ¬ CanExpand (CartanDatum.typeA 1) r S (Finsupp.single (0, b) (-1))) ∧
    (S.done = {Finsupp.single (0, a) 1} →
      CanExpand (CartanDatum.typeA 1) r S (Finsupp.single (0, b) (-1))) := by
  classical
  have : IsStrictTotalOrder (Fin 1 → ℤ) r := hr.1
  set top : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, a) 1
  set low : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, b) (-1)
  have hbelow : MonomialBelow (CartanDatum.typeA 1) low top :=
    (monomialBelow_examples 1 a b 1 0).1
  have hne : low ≠ top := fun e => hbelow.1 (congrArg monomialWeight e)
  refine ⟨fun hd => ⟨⟨hr, by simp [hd], (hs _).2 (Or.inl rfl), fun n hn hn' => ?_⟩,
    fun h => by simpa [hd] using h.2.2.2 top (hr.2 _ _ hbelow) ((hs _).2 (Or.inl rfl))⟩,
    fun hd => ⟨hr, by simp [hd, hne], (hs _).2 (Or.inr rfl), fun n hn hn' => ?_⟩⟩
  · rcases (hs n).1 hn' with rfl | rfl
    · exact absurd hn (irrefl (r := r) _)
    · exact absurd hn fun hn => irrefl (r := r) _ (_root_.trans (r := r) hn (hr.2 _ _ hbelow))
  · rcases (hs n).1 hn' with rfl | rfl
    · simp [hd]
    · exact absurd hn (irrefl (r := r) _)

/-- `Y_a` and `Y_b⁻¹` present once, uncoloured and not expanded. -/
noncomputable def waiting (a b : ℂˣ) : _root_.QuantumAffine.Algorithm.State (Fin 1) where
  s := Finsupp.single (Finsupp.single (0, a) 1) 1 +
    Finsupp.single (Finsupp.single (0, b) (-1)) 1
  c _ _ := 0
  c_le _ _ := Nat.zero_le _
  done := ∅
  done_occurs _ h := absurd h (Finset.notMem_empty _)

/-- A monomial that is not admissible but waits for one of higher weight is no failure yet, and
the state is not finished. -/
theorem not_failsAt_waiting (a b : ℂˣ) {r : (Fin 1 → ℤ) → (Fin 1 → ℤ) → Prop}
    (hr : IsWeightOrder (CartanDatum.typeA 1) r) :
    ¬ (waiting a b).FailsAt (CartanDatum.typeA 1) r (Finsupp.single (0, b) (-1)) ∧
      ¬ (waiting a b).IsAdmissibleAt (Finsupp.single (0, b) (-1)) ∧
      ¬ (waiting a b).IsFinished := by
  classical
  refine ⟨fun h => ((canExpand_pair a b hr (waiting a b) fun n => ?_).1 rfl).2 h.1, fun h => ?_,
    fun h => by simpa [waiting] using h (Finsupp.single (0, b) (-1)) (by simp [waiting])⟩
  · simp [waiting, Finsupp.single_apply]
    tauto
  · have := h 0 (by simp [waiting]) b
    simp at this

/-- `Y_a` of coefficient `s` and colour `c`, and `Y_{a q²}⁻¹` of coefficient `r` and colour `d`. -/
noncomputable def pairState (a q : ℂˣ) (s c r d : ℕ) (hc : c ≤ s) (hd : d ≤ r) :
    _root_.QuantumAffine.Algorithm.State (Fin 1) where
  s := Finsupp.single (Finsupp.single (0, a) 1) s +
    Finsupp.single (Finsupp.single (0, a * q ^ 2) (-1)) r
  c _ n := (Finsupp.single (Finsupp.single (0, a) 1) c +
    Finsupp.single (Finsupp.single (0, a * q ^ 2) (-1)) d : (Fin 1 × ℂˣ →₀ ℤ) →₀ ℕ) n
  c_le _ n := by
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  done := ∅
  done_occurs _ h := absurd h (Finset.notMem_empty _)

/-- The expansion adds `s - c` to the colour of `Y_{a q²}⁻¹` and then takes the larger of its
coefficient and its colour: `(r, d) = (1, 1)` becomes `(3, 3)` and `(5, 0)` becomes `(5, 2)` when
`(s, c) = (3, 1)`. -/
theorem process_values (a : ℂˣ) (hq : ¬ IsOfFinOrder q)
    (L : Fin 1 → (Fin 1 × ℂˣ →₀ ℤ) →₀ ℕ) (r d : ℕ) (hd : d ≤ r)
    (hm : (pairState a q 3 1 r d (by omega) hd).s (Finsupp.single (0, a) 1) ≠ 0)
    (hL : ∀ i, (pairState a q 3 1 r d (by omega) hd).c i (Finsupp.single (0, a) 1) <
        (pairState a q 3 1 r d (by omega) hd).s (Finsupp.single (0, a) 1) →
      IsSl2Expansion (CartanDatum.typeA 1) q i (Finsupp.single (0, a) 1) (L i)) :
    ((pairState a q 3 1 r d (by omega) hd).process (CartanDatum.typeA 1) q L
        (Finsupp.single (0, a) 1) hm hL).c 0 (Finsupp.single (0, a * q ^ 2) (-1)) = d + 2 ∧
      ((pairState a q 3 1 r d (by omega) hd).process (CartanDatum.typeA 1) q L
        (Finsupp.single (0, a) 1) hm hL).s (Finsupp.single (0, a * q ^ 2) (-1)) = max r (d + 2) ∧
      ((pairState a q 3 1 r d (by omega) hd).process (CartanDatum.typeA 1) q L
        (Finsupp.single (0, a) 1) hm hL).c 0 (Finsupp.single (0, a) 1) = 3 := by
  classical
  have hr : qPow (CartanDatum.typeA 1) q 0 = q := by
    simp [qPow, CartanDatum.typeA, CartanDatum.ofSymm]
  set top : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, a) 1 with htop
  set low : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, a * q ^ 2) (-1) with hlow
  have hne : low ≠ top := fun e =>
    (monomialBelow_examples q a (a * q ^ 2) 1 0).1.1 (congrArg monomialWeight e)
  have hexp : IsSl2Expansion (CartanDatum.typeA 1) q 0 top
      (Finsupp.single top 1 + Finsupp.single low 1) := by
    have := isSl2Expansion_single (CartanDatum.typeA 1) q 0 a (by rwa [hr])
    rwa [hr, QuantumAffineQCharacterSanity.aExponent_slTwo, show top -
      (Finsupp.single (0, a * q * q⁻¹) 1 + Finsupp.single (0, a * q * q) 1) = low by
      rw [htop, hlow, mul_inv_cancel_right, mul_assoc, ← pow_two, Finsupp.single_neg]
      abel] at this
  have hL0 : L 0 = Finsupp.single top 1 + Finsupp.single low 1 :=
    (hL 0 (by simp [pairState, hne.symm, ← htop, ← hlow])).eq hq hexp
  simp [_root_.QuantumAffine.Algorithm.State.process,
    _root_.QuantumAffine.Algorithm.State.newColour, pairState, hne, hne.symm, hL0, ← htop, ← hlow]

/-- For `sl(3)`, the state with `Y_{0,a}` coloured at the node `1` only and the monomial `low`
coloured at the node `1` only, once each. -/
noncomputable def twoNodeState (top low : Fin 2 × ℂˣ →₀ ℤ) :
    _root_.QuantumAffine.Algorithm.State (Fin 2) where
  s := Finsupp.single top 1 + Finsupp.single low 1
  c i n := if i = 1 then (Finsupp.single top 1 + Finsupp.single low 1 :
    (Fin 2 × ℂˣ →₀ ℤ) →₀ ℕ) n else 0
  c_le i n := by split_ifs <;> simp
  done := ∅
  done_occurs _ h := absurd h (Finset.notMem_empty _)

/-- A monomial that arrives from one direction and is there from another is identified: for
`sl(3)` its coefficient stays `1` when the node `0` gives it the colour `1`. -/
theorem process_identifies (a : ℂˣ) (hq : ¬ IsOfFinOrder q) (top low : Fin 2 × ℂˣ →₀ ℤ)
    (htop : top = Finsupp.single (0, a) 1)
    (hlow : low = top - aExponent (CartanDatum.typeA 2) q 0
      (a * qPow (CartanDatum.typeA 2) q 0))
    (L : Fin 2 → (Fin 2 × ℂˣ →₀ ℤ) →₀ ℕ) (hm : (twoNodeState top low).s top ≠ 0)
    (hL : ∀ i, (twoNodeState top low).c i top < (twoNodeState top low).s top →
      IsSl2Expansion (CartanDatum.typeA 2) q i top (L i)) :
    ((twoNodeState top low).process (CartanDatum.typeA 2) q L top hm hL).c 0 low = 1 ∧
      ((twoNodeState top low).process (CartanDatum.typeA 2) q L top hm hL).s low = 1 := by
  classical
  have hne : low ≠ top := fun e => (monomialBelow_aExponent (CartanDatum.typeA 2) q
    (CartanDatum.isFiniteType_typeA 2) 0 (a * qPow (CartanDatum.typeA 2) q 0) top).1.1
      (by rw [← hlow, e])
  have hexp := isSl2Expansion_single (CartanDatum.typeA 2) q 0 a
    (fun h => hq (h.of_pow (n := (CartanDatum.typeA 2).d 0) ((CartanDatum.typeA 2).d_pos 0).ne'))
  rw [← htop, ← hlow] at hexp
  have hL0 : L 0 = Finsupp.single top 1 + Finsupp.single low 1 :=
    (hL 0 (by simp [twoNodeState, hne])).eq hq hexp
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [_root_.QuantumAffine.Algorithm.State.process, hu,
    _root_.QuantumAffine.Algorithm.State.newColour, twoNodeState, hne, hne.symm, hL0]

/-- The step of one node `i`: only the colour at `i` moves, and the coefficient follows it. -/
noncomputable def nodeStep (L : I → (I × ℂˣ →₀ ℤ) →₀ ℕ) (m : I × ℂˣ →₀ ℤ)
    (P : ((I × ℂˣ →₀ ℤ) → ℕ) × (I → (I × ℂˣ →₀ ℤ) → ℕ)) (i : I) :
    ((I × ℂˣ →₀ ℤ) → ℕ) × (I → (I × ℂˣ →₀ ℤ) → ℕ) :=
  (fun n => if n = m then P.1 m else max (P.1 n) (P.2 i n + (P.1 m - P.2 i m) * L i n),
    Function.update P.2 i fun n =>
      if n = m then P.1 m else P.2 i n + (P.1 m - P.2 i m) * L i n)

/-- The expansions at different nodes commute: expanding node by node, in any order, gives the
expansion in all directions. -/
theorem process_eq_foldl (S : _root_.QuantumAffine.Algorithm.State I)
    (L : I → (I × ℂˣ →₀ ℤ) →₀ ℕ) (m : I × ℂˣ →₀ ℤ) (hm : S.s m ≠ 0)
    (hL : ∀ i, S.c i m < S.s m → IsSl2Expansion C q i m (L i))
    (l : List I) (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    l.foldl (nodeStep L m) (⇑S.s, S.c) =
      (⇑(S.process C q L m hm hL).s, (S.process C q L m hm hL).c) := by
  classical
  have key : ∀ l : List I, l.Nodup → l.foldl (nodeStep L m) (⇑S.s, S.c) =
      (fun n => if n = m then S.s m else max (S.s n) (l.toFinset.sup fun i => S.newColour L m i n),
        fun i n => if i ∈ l then S.newColour L m i n else S.c i n) := by
    intro l hl
    induction l using List.reverseRecOn with
    | nil =>
      refine Prod.ext (funext fun n => ?_) (funext fun i => funext fun n => by simp)
      by_cases hn : n = m <;> simp [hn]
    | append_singleton l i ih =>
      obtain ⟨hl', -, hd⟩ := List.nodup_append.1 hl
      have hi : i ∉ l := fun h => hd i h i (List.mem_singleton_self i) rfl
      rw [List.foldl_append, ih hl']
      refine Prod.ext (funext fun n => ?_) (funext fun j => funext fun n => ?_)
      · by_cases hn : n = m
        · simp [nodeStep, hn]
        · simp [nodeStep, hn, hi, _root_.QuantumAffine.Algorithm.State.newColour,
            Finset.sup_insert, max_left_comm, max_comm]
      · by_cases hj : j = i
        · subst hj
          simp [nodeStep, hi, _root_.QuantumAffine.Algorithm.State.newColour]
        · simp [nodeStep, hj]
  rw [key l hl]
  refine Prod.ext (funext fun n => ?_) (funext fun i => funext fun n => by
    simp [hall i, _root_.QuantumAffine.Algorithm.State.process])
  rw [show l.toFinset = Finset.univ by ext i; simp [hall i]]
  simp [_root_.QuantumAffine.Algorithm.State.process]

/-- The result does not depend on the order of the weights, nor on the choices within a weight. -/
theorem result_independent_of_order (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {r r' : (I → ℤ) → (I → ℤ) → Prop} (hr : IsWeightOrder C r) (hr' : IsWeightOrder C r')
    {top : I × ℂˣ →₀ ℤ} {S S' : _root_.QuantumAffine.Algorithm.State I} {k k' : ℕ}
    (h : AlgorithmReaches C q r top S k) (h' : AlgorithmReaches C q r' top S' k')
    (hf : S.IsFinished) (hf' : S'.IsFinished) : S.s = S'.s ∧ S.c = S'.c :=
  finished_runs_eq hC hq hr hr' h h' hf hf'

/-- Off the roots of unity a dominant monomial at a node has exactly one expansion there. -/
theorem existsUnique_isSl2Expansion (hq : ¬ IsOfFinOrder q) (j : I)
    (m : I × ℂˣ →₀ ℤ) (hm : IsDominantAt j m) : ∃! L, IsSl2Expansion C q j m L := by
  obtain ⟨L, hL⟩ := exists_isSl2Expansion (C := C) hq hm
  exact ⟨L, hL, fun L' hL' => hL'.eq hq hL⟩

/-- A monomial that is not dominant at the node has no expansion there. -/
theorem not_isSl2Expansion_inv (a : ℂˣ) (L : (Fin 1 × ℂˣ →₀ ℤ) →₀ ℕ) :
    ¬ IsSl2Expansion (CartanDatum.typeA 1) q 0 (Finsupp.single (0, a) (-1)) L := fun h => by
  have := h.1 a
  simp at this

/-- The polynomial of a power of a variable has that power as its degree: the part at a node
remembers how often the variable occurs. -/
theorem natDegree_nodePolynomial_single (a : ℂˣ) (n : ℕ) :
    (nodePolynomial (Finsupp.single ((0 : Fin 1), a) (n : ℤ))).natDegree = n := by
  have linear : (1 - Polynomial.C (a : ℂ) * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt] <;>
      simp [a.ne_zero]
  simp [nodePolynomial, linear]

/-- The expansion has the coefficient one at the monomial it starts from: a simple module has one
highest vector up to a scalar. -/
theorem isSl2Expansion_apply_self (q : ℂˣ) (hq : ¬ IsOfFinOrder q)
    (L : (Fin 1 × ℂˣ →₀ ℤ) →₀ ℕ) (hL : IsSl2Expansion (CartanDatum.typeA 1) q 0 0 L) :
    L 0 = 1 :=
  (hL.spec hq).1

/-- A monomial with all colours full is expanded whether it is dominant or not, and then only
counts as expanded: the polynomial and all its colours stay. -/
theorem isExpansion_of_full (S : _root_.QuantumAffine.Algorithm.State I) (m : I × ℂˣ →₀ ℤ)
    (hm : S.s m ≠ 0) (hfull : ∀ j, S.c j m = S.s m) :
    (∃ S', IsExpansion C q S m S') ∧ ∀ S', IsExpansion C q S m S' →
      (∀ n, S'.s n = S.s n) ∧ (∀ j n, S'.c j n = S.c j n) ∧ S'.done = insert m S.done := by
  classical
  refine ⟨⟨_, fun j hj => absurd hj (by simp [hfull j]), hm, fun _ => 0,
    fun j hj => absurd hj (by simp [hfull j]), rfl⟩, ?_⟩
  intro S' h
  obtain ⟨h₁, h₂, h₃⟩ := h.eq_of_full hfull
  exact ⟨fun n => by rw [h₁], fun j n => by rw [h₂], h₃⟩

/-- The stages identify in the maximal possible way: in every state reached, the coefficient of a
monomial other than the first is the largest of its colours.  So a state in which such a monomial
is uncoloured is no stage. -/
theorem algorithmReaches_max_colour (top : I × ℂˣ →₀ ℤ)
    {S : _root_.QuantumAffine.Algorithm.State I} {k : ℕ}
    {r : (I → ℤ) → (I → ℤ) → Prop} (h : AlgorithmReaches C q r top S k) (n : I × ℂˣ →₀ ℤ)
    (hn : n ≠ top) : S.s n = Finset.univ.sup fun i => S.c i n :=
  h.eq_sup_colour hn

/-- The stages go down the weights: an expanded monomial has full colours, and none that is left is
higher. -/
theorem algorithmReaches_downwards (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {top : I × ℂˣ →₀ ℤ} {S : _root_.QuantumAffine.Algorithm.State I} {k : ℕ}
    {r : (I → ℤ) → (I → ℤ) → Prop} (hr : IsWeightOrder C r) (h : AlgorithmReaches C q r top S k)
    (n : I × ℂˣ →₀ ℤ) (hn : n ∈ S.done) :
    (∀ i, S.c i n = S.s n) ∧
      ∀ m ∉ S.done, S.s m ≠ 0 → ¬ r (monomialWeight n) (monomialWeight m) :=
  h.colour_eq_and_downwards hC hq hr hn

/-- `waiting a b` is a state and no stage from `Y_a`: its monomial `Y_b⁻¹` came from nowhere. -/
theorem not_algorithmReaches_waiting (a b : ℂˣ) (k : ℕ)
    (r : (Fin 1 → ℤ) → (Fin 1 → ℤ) → Prop) :
    ¬ AlgorithmReaches (CartanDatum.typeA 1) q r (Finsupp.single (0, a) 1) (waiting a b) k :=
  fun h => by
  have hne : (Finsupp.single (0, b) (-1) : Fin 1 × ℂˣ →₀ ℤ) ≠ Finsupp.single (0, a) 1 := fun e =>
    (monomialBelow_examples q a b 1 0).1.1 (congrArg monomialWeight e)
  have := algorithmReaches_max_colour _ q _ h _ hne
  simp [waiting] at this

/-- For `sl(2)` the stages from `Y_a` are three: the start, `Y_a + Y_{a q²}⁻¹` with the first
expanded and the second coloured, and the same with both expanded. -/
theorem algorithmReaches_slTwo_stages (a : ℂˣ) (hq : ¬ IsOfFinOrder q)
    {r : (Fin 1 → ℤ) → (Fin 1 → ℤ) → Prop} {S : _root_.QuantumAffine.Algorithm.State (Fin 1)}
    {k : ℕ} (h : AlgorithmReaches (CartanDatum.typeA 1) q r (Finsupp.single (0, a) 1) S k) :
    k = 0 ∧ S.done = ∅ ∧ S.s = Finsupp.single (Finsupp.single (0, a) 1) 1 ∧ (∀ j n, S.c j n = 0) ∨
    (k = 1 ∧ S.done = {Finsupp.single (0, a) 1} ∨
      k = 2 ∧ S.done = {Finsupp.single (0, a) 1, Finsupp.single (0, a * q ^ 2) (-1)}) ∧
      S.s = Finsupp.single (Finsupp.single (0, a) 1) 1 +
        Finsupp.single (Finsupp.single (0, a * q ^ 2) (-1)) 1 ∧ ∀ j n, S.c j n = S.s n := by
  classical
  set top : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, a) 1 with htop
  set low : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, a * q ^ 2) (-1) with hlow
  have hne : low ≠ top := fun e =>
    (monomialBelow_examples q a (a * q ^ 2) 1 0).1.1 (congrArg monomialWeight e)
  induction h with
  | start => exact Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | @step S S' k m _ hm hE ih =>
    right
    rcases ih with ⟨rfl, hd, hs, hc⟩ | ⟨hk, hs, hc⟩
    · obtain rfl : m = top := by
        by_contra hne'
        exact hm.2.2.1 (by rw [hs, Finsupp.single_eq_of_ne hne'])
      obtain ⟨-, hms, L, hL, rfl⟩ := hE
      have hL0 : L 0 = Finsupp.single top 1 + Finsupp.single low 1 := by
        have hr : qPow (CartanDatum.typeA 1) q 0 = q := by
          simp [qPow, CartanDatum.typeA, CartanDatum.ofSymm]
        have hexp := isSl2Expansion_single (CartanDatum.typeA 1) q 0 a (by rwa [hr])
        rw [hr, QuantumAffineQCharacterSanity.aExponent_slTwo, show top -
          (Finsupp.single (0, a * q * q⁻¹) 1 + Finsupp.single (0, a * q * q) 1) = low by
          rw [htop, hlow, mul_inv_cancel_right, mul_assoc, ← pow_two, Finsupp.single_neg]
          abel] at hexp
        exact (hL 0 (by simp [hs, hc])).eq hq hexp
      refine ⟨Or.inl ⟨rfl, by simp [_root_.QuantumAffine.Algorithm.State.process, hd]⟩, ?_, ?_⟩
      · refine Finsupp.ext fun n => ?_
        rcases eq_or_ne n top with rfl | hn
        · simp [_root_.QuantumAffine.Algorithm.State.process, hs, hne.symm]
        · simp [_root_.QuantumAffine.Algorithm.State.process,
            _root_.QuantumAffine.Algorithm.State.newColour, hs, hc, hn, hL0,
            Finsupp.single_eq_of_ne hn]
      · intro j n
        rw [Fin.eq_zero j]
        rcases eq_or_ne n top with rfl | hn
        · simp [_root_.QuantumAffine.Algorithm.State.process,
            _root_.QuantumAffine.Algorithm.State.newColour]
        · simp [_root_.QuantumAffine.Algorithm.State.process,
            _root_.QuantumAffine.Algorithm.State.newColour, hs, hc, hn, hL0,
            Finsupp.single_eq_of_ne hn]
    · obtain ⟨h₁, h₂, h₃⟩ := (isExpansion_of_full (CartanDatum.typeA 1) q S m hm.2.2.1
        fun j => hc j m).2 _ hE
      have hmem : m = top ∨ m = low := by
        by_contra h'
        push Not at h'
        exact hm.2.2.1 (by simp [hs, h'.1, h'.2])
      rcases hk with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
      · obtain rfl : m = low := hmem.resolve_left fun e => hm.2.1 (by simp [hd, e])
        exact ⟨Or.inr ⟨rfl, by rw [h₃, hd, Finset.pair_comm]⟩,
          (Finsupp.ext h₁).trans hs, fun j n => by rw [h₂, h₁, hc]⟩
      · exact absurd (by rcases hmem with rfl | rfl <;> simp [hd]) hm.2.1

/-- A monomial need not be dominant to be admissible: after the first step from `Y_a` the monomial
`Y_{a q²}⁻¹` is next, all its colours are full, and the algorithm does not fail there. -/
theorem exists_not_failsAt_inv (a : ℂˣ) (hq : ¬ IsOfFinOrder q)
    {r : (Fin 1 → ℤ) → (Fin 1 → ℤ) → Prop} (hr : IsWeightOrder (CartanDatum.typeA 1) r) :
    ∃ S, AlgorithmReaches (CartanDatum.typeA 1) q r (Finsupp.single (0, a) 1) S 1 ∧
      CanExpand (CartanDatum.typeA 1) r S (Finsupp.single (0, a * q ^ 2) (-1)) ∧
      ¬ S.FailsAt (CartanDatum.typeA 1) r (Finsupp.single (0, a * q ^ 2) (-1)) := by
  obtain ⟨_, h, -⟩ := algorithm_slTwo q a hq hr
  cases h with
  | @step S _ _ m hS hm hE =>
    obtain ⟨h, -⟩ | ⟨⟨-, hd⟩ | ⟨h, -⟩, hs, -⟩ := algorithmReaches_slTwo_stages q a hq hS
    · exact absurd h one_ne_zero
    · obtain rfl : m = Finsupp.single (0, a * q ^ 2) (-1) := by
        by_contra hne
        have hne' : m ≠ Finsupp.single (0, a) 1 := fun e => hm.2.1 (by simp [hd, e])
        exact hm.2.2.1 (by
          rw [hs, Finsupp.add_apply, Finsupp.single_eq_of_ne hne', Finsupp.single_eq_of_ne hne,
            add_zero])
      exact ⟨S, hS, hm, fun hf => hf.2 hE.1⟩
    · exact absurd h (by norm_num)

/-- For `sl(2)` a run from `Y_b Y_{b q²}` has at most three steps. After the first all three
monomials occur, each with full colours, and they are expanded one after the other from the top
down. -/
theorem algorithmReaches_string (b : ℂˣ) (hq : ¬ IsOfFinOrder q) (top mid low : Fin 1 × ℂˣ →₀ ℤ)
    (htop : top = Finsupp.single (0, b) 1 + Finsupp.single (0, b * q ^ 2) 1)
    (hmid : mid = Finsupp.single (0, b) 1 - Finsupp.single (0, b * q ^ 4) 1)
    (hlow : low = -Finsupp.single (0, b * q ^ 2) 1 - Finsupp.single (0, b * q ^ 4) 1)
    {r : (Fin 1 → ℤ) → (Fin 1 → ℤ) → Prop} {S : _root_.QuantumAffine.Algorithm.State (Fin 1)}
    {k : ℕ} (h : AlgorithmReaches (CartanDatum.typeA 1) q r top S k) :
    k = 0 ∧ S.done = ∅ ∧ S.s = Finsupp.single top 1 ∧ (∀ j n, S.c j n = 0) ∨
    (k = 1 ∧ S.done = {top} ∨ k = 2 ∧ S.done = {top, mid} ∨ k = 3 ∧ S.done = {top, mid, low}) ∧
      S.s = Finsupp.single top 1 + Finsupp.single mid 1 + Finsupp.single low 1 ∧
        ∀ j n, S.c j n = S.s n := by
  classical
  have hr : qPow (CartanDatum.typeA 1) q 0 = q := by
    simp [qPow, CartanDatum.typeA, CartanDatum.ofSymm]
  have wtop : monomialWeight top 0 = 2 := by simp [htop, monomialWeight_single]
  have wmid : monomialWeight mid 0 = 0 := by simp [hmid, monomialWeight_single]
  have wlow : monomialWeight low 0 = -2 := by simp [hlow, monomialWeight_single]
  have hmt : mid ≠ top := fun e => by rw [e] at wmid; omega
  have hlt : low ≠ top := fun e => by rw [e] at wlow; omega
  have hlm : low ≠ mid := fun e => by rw [e] at wlow; omega
  have hbelow : MonomialBelow (CartanDatum.typeA 1) low mid :=
    (monomialBelow_slTwo_iff _ _).2 ⟨1, one_pos, by rw [wmid, wlow]; norm_num⟩
  have hA : ∀ c : ℂˣ, aExponent (CartanDatum.typeA 1) q 0 (c * q) =
      Finsupp.single (0, c) 1 + Finsupp.single (0, c * q ^ 2) 1 := fun c => by
    rw [QuantumAffineQCharacterSanity.aExponent_slTwo, mul_inv_cancel_right, mul_assoc, ← pow_two]
  have hexp : IsSl2Expansion (CartanDatum.typeA 1) q 0 top
      (Finsupp.single top 1 + Finsupp.single mid 1 + Finsupp.single low 1) := by
    have := isSl2Expansion_string (CartanDatum.typeA 1) q 0 b q hr hq top htop
    rwa [show b * q ^ 3 = b * q ^ 2 * q by rw [mul_assoc, ← pow_succ], hA, hA, mul_assoc, ← pow_add,
      show top - (Finsupp.single (0, b * q ^ 2) 1 + Finsupp.single (0, b * q ^ (2 + 2)) 1) = mid by
        rw [htop, hmid]; abel,
      show top - (Finsupp.single (0, b * q ^ 2) 1 + Finsupp.single (0, b * q ^ (2 + 2)) 1 +
        (Finsupp.single (0, b) 1 + Finsupp.single (0, b * q ^ 2) 1)) = low by
        rw [htop, hlow]; abel] at this
  induction h with
  | start => exact Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | @step S S' k m _ hm hE ih =>
    right
    rcases ih with ⟨rfl, hd, hs, hc⟩ | ⟨hk, hs, hc⟩
    · obtain rfl : m = top := by
        by_contra hne'
        exact hm.2.2.1 (by rw [hs, Finsupp.single_eq_of_ne hne'])
      obtain ⟨-, hms, L, hL, rfl⟩ := hE
      have hL0 := (hL 0 (by simp [hs, hc])).eq hq hexp
      refine ⟨Or.inl ⟨rfl, by simp [_root_.QuantumAffine.Algorithm.State.process, hd]⟩, ?_, ?_⟩
      · refine Finsupp.ext fun n => ?_
        rcases eq_or_ne n m with rfl | hn
        · simp [_root_.QuantumAffine.Algorithm.State.process, hs, hmt.symm, hlt.symm]
        · simp [_root_.QuantumAffine.Algorithm.State.process,
            _root_.QuantumAffine.Algorithm.State.newColour, hs, hc, hn, hL0,
            Finsupp.single_eq_of_ne hn]
      · intro j n
        rw [Fin.eq_zero j]
        rcases eq_or_ne n m with rfl | hn
        · simp [_root_.QuantumAffine.Algorithm.State.process,
            _root_.QuantumAffine.Algorithm.State.newColour]
        · simp [_root_.QuantumAffine.Algorithm.State.process,
            _root_.QuantumAffine.Algorithm.State.newColour, hs, hc, hn, hL0,
            Finsupp.single_eq_of_ne hn]
    · obtain ⟨h₁, h₂, h₃⟩ := (isExpansion_of_full (CartanDatum.typeA 1) q S m hm.2.2.1
        fun j => hc j m).2 _ hE
      refine ⟨?_, (Finsupp.ext h₁).trans hs, fun j n => by rw [h₂, h₁, hc]⟩
      have hmem : m = top ∨ m = mid ∨ m = low := by
        by_contra h'
        push Not at h'
        exact hm.2.2.1 (by simp [hs, h'.1, h'.2.1, h'.2.2])
      have hsm : S.s mid ≠ 0 := by simp [hs]
      rcases hk with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩
      · have hml : m ≠ low := fun e => by
          have := hm.2.2.2 mid (e ▸ hm.1.2 _ _ hbelow) hsm
          simp [hd, hmt] at this
        have hmt' : m ≠ top := fun e => hm.2.1 (by simp [hd, e])
        obtain rfl : m = mid := by tauto
        exact Or.inr (Or.inl ⟨rfl, by rw [h₃, hd, Finset.pair_comm]⟩)
      · have hm' : m ≠ top ∧ m ≠ mid := by
          constructor <;> exact fun e => hm.2.1 (by simp [hd, e])
        obtain rfl : m = low := by tauto
        refine Or.inr (Or.inr ⟨rfl, ?_⟩)
        rw [h₃, hd]
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      · exact absurd (by rcases hmem with rfl | rfl | rfl <;> simp [hd]) hm.2.1

end QuantumAffineAlgorithmSanity

end QuantumGroup
