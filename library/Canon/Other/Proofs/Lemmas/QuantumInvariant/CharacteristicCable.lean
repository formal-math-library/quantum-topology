import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.DoubledDeletion
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.Characteristic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyFourVanishing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PairMirror

/-!
# Cables of characteristic and other sublinks at a primitive sixteenth root

The cable with one parallel of the components in a set and two of the others is evenly linked
exactly when the set is characteristic. Its bracket at a primitive sixteenth root of unity then is
`2 ^ d` times that of the diagram with the `d` doubled components deleted, and otherwise zero.

## Main results

* `Canon.LinkDiagram.bracketEval_cable_mixedCopies`
* `Canon.LinkDiagram.bracketEval_cable_mixedCopies_eq_zero`
-/

noncomputable section

open Finset Matrix
open scoped ComplexConjugate

namespace Canon

/-- Over the field with two elements a symmetric matrix pairs a vector with itself as its
diagonal does. -/
theorem dotProduct_mulVec_self_eq_dotProduct_diag {n : Type*} [Fintype n]
    {B : Matrix n n (ZMod 2)} (hB : B.IsSymm) (x : n → ZMod 2) :
    x ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ B.diag := by
  classical
  suffices h : ∀ s : Finset n, ∑ i ∈ s, ∑ k ∈ s, x i * B i k * x k = ∑ i ∈ s, x i * B i i by
    simpa [dotProduct, mulVec, mul_sum, mul_assoc] using h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hswap : ∑ i ∈ s, x i * B i a * x a = ∑ k ∈ s, x a * B a k * x k :=
      sum_congr rfl fun i _ => by rw [hB.apply a i]; ring
    have hsq : x a * B a a * x a = x a * B a a := by
      rw [mul_right_comm, (by decide : ∀ u : ZMod 2, u * u = u) (x a)]
    simp only [sum_insert ha, sum_add_distrib, ih, hswap, hsq]
    rw [add_assoc, ← add_assoc (∑ k ∈ s, x a * B a k * x k), CharTwo.add_self_eq_zero, zero_add]

namespace LinkDiagram

variable {D : LinkDiagram} {a : ℂˣ}

/-- A cable of a planar diagram represents a link with as many components as it has parallels. -/
theorem exists_represents_cable (hD : D.IsPlanar) (j : D.Component → ℕ) :
    ∃ N : Link, (D.cable j).Represents N ∧ N.numComponents = ∑ i, j i := by
  obtain ⟨L, M, -, hM⟩ := IsPlanar.exists_represents hD
  have hF : D.RepresentsFramed (M.blackboard hM.1.immersed) :=
    ⟨M, hM, SpatialFramedLink.isIsotopic_refl _⟩
  obtain ⟨κ, -, hκ⟩ := hF.exists_cable_represents
  obtain ⟨ε, hcable, N, hN⟩ := ((hκ (j ∘ κ.symm)).and
    (SpatialFramedLink.eventually_exists_isParallelLink _ _)).exists
  have h := hcable N hN
  rw [Function.comp_assoc, κ.symm_comp_self, Function.comp_id] at h
  obtain ⟨e, -⟩ := hN
  refine ⟨N, h, ?_⟩
  rw [← Fintype.card_fin N.numComponents, ← Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin, Function.comp_apply]
  exact κ.symm.sum_comp j

/-- Any cable of a planar diagram is planar, also where components are deleted. -/
theorem isPlanar_cable_of_isPlanar (hD : D.IsPlanar) (j : D.Component → ℕ) :
    (D.cable j).IsPlanar :=
  let ⟨_, hN, _⟩ := exists_represents_cable hD j
  hN.isPlanar

theorem numComponents_cable_eq_sum (hD : D.IsPlanar) (j : D.Component → ℕ) :
    (D.cable j).numComponents = ∑ i, j i := by
  obtain ⟨N, hN, hn⟩ := exists_represents_cable hD j
  rw [hN.numComponents_eq, hn]

/-- If every component links the parallels of a cable with the parity of its self-writhe, the
cable is evenly linked. -/
theorem isEvenlyLinked_cable (hD : D.IsPlanar) {j : D.Component → ℕ} (hj : ∀ x, 0 < j x)
    (hev : ∀ i, Even ((D.underMatrix *ᵥ fun x => (j x : ℤ)) i - D.underMatrix i i)) :
    (D.cable j).IsEvenlyLinked := by
  classical
  intro f hf
  let y : Fin (D.cable j).numCrossings × Bool → Bool :=
    fun w => f (w.1, (D.cable j).inSlot w.1 w.2)
  have hopp : ∀ x, f ((D.cable j).opposite x) = f x := hf.1
  have hfy : ∀ x, f x = y ((D.cable j).visitOfSlot x) := fun x => by
    obtain ⟨c, s⟩ := x
    have h0 := hopp (c, 0)
    have h1 := hopp (c, 1)
    simp only [UnorientedDiagram.opposite, show (0 : Fin 4) + 2 = 2 from rfl,
      show (1 : Fin 4) + 2 = 3 from rfl] at h0 h1
    cases hp : (D.cable j).isPositive c <;> fin_cases s <;>
      simp [y, visitOfSlot, inSlot, hp, h0, h1]
  have hy : ∀ w, y ((D.cable j).nextVisit w) = y w := fun w => by
    have h : ((D.cable j).edge (w.1, (D.cable j).outSlot w.1 w.2)) = (((D.cable j).nextVisit w).1,
      (D.cable j).inSlot ((D.cable j).nextVisit w).1 ((D.cable j).nextVisit w).2) :=
      (D.cable j).edge_outSlot w.1 w.2
    simp only [y]
    rw [← h, hf.2, hfy, (D.cable j).visitOfSlot_outSlot]
  rw [show f = fun x => y ((D.cable j).visitOfSlot x) from funext hfy,
    flipSum_visitOfSlot (isPlanar_cable hD hj) hy]
  suffices hT : ((∑ c, (D.cable j).sign c *
      (((y (c, false)).toNat : ℤ) * (1 - ((y (c, true)).toNat : ℤ))) : ℤ) : ZMod 2) = 0 by
    obtain ⟨k, hk⟩ := ZMod.intCast_eq_zero_iff_even.1 hT
    exact ⟨k, by rw [hk]; ring⟩
  -- the marking depends on the component and the parallel only
  let z : D.CableVisit j → ZMod 2 := fun b =>
    ((y ((D.cableNumbering j ((D.cableVisitEquiv j).symm b).1),
      ((D.cableVisitEquiv j).symm b).2)).toNat : ℕ)
  have hz : ∀ w, z (D.cableVisitAt j w) = ((y w).toNat : ℕ) := fun w => by
    simp only [z, cableVisitAt, Equiv.symm_apply_apply]
    erw [(D.cableNumbering j).apply_symm_apply]
  have hsurj : Function.Surjective (D.cableVisitAt j) := D.cableVisitAt_surjective j
  have hzinv : ∀ b, z (D.cableSuccessor j b) = z b := fun b => by
    obtain ⟨w, rfl⟩ := hsurj b
    rw [← cableVisitAt_nextVisit, hz, hz, hy]
  let Z : (Σ i, Fin (j i)) → ZMod 2 := (blockTupleEquiv j hj).symm (⟨z, hzinv⟩, 0)
  have hZ : ∀ b : D.CableVisit j, z b = Z ⟨D.componentAt b.1, b.2.1⟩ := fun b =>
    (congrFun (congrArg (fun p => p.1.1) ((blockTupleEquiv j hj).apply_symm_apply
      (⟨z, hzinv⟩, 0))) b).symm
  let W : D.Component → ZMod 2 := fun i => ∑ k, Z ⟨i, k⟩
  let J : D.Component → ZMod 2 := fun i => (j i : ZMod 2)
  let M : Matrix D.Component D.Component (ZMod 2) :=
    D.underMatrix.map (Int.castRingHom (ZMod 2))
  have hpair : ∀ X Y : D.Component → ZMod 2,
      ∑ c, X (D.componentAt (c, false)) * Y (D.componentAt (c, true)) = X ⬝ᵥ (M *ᵥ Y) := by
    intro X Y
    have hsign : ∀ c, (D.sign c : ZMod 2) = 1 := fun c => by unfold sign; split_ifs <;> rfl
    simp only [dotProduct, mulVec, mul_sum, M, Matrix.map_apply, underMatrix, eq_intCast,
      Int.cast_sum, sum_mul]
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_eq_single (D.componentAt (c, false)) fun i hi => sum_eq_zero fun k _ => by
        simp [Ne.symm hi],
      Fintype.sum_eq_single (D.componentAt (c, true)) fun k hk => by simp [Ne.symm hk]]
    simp [hsign]
  have hT : ((∑ c, (D.cable j).sign c *
      (((y (c, false)).toNat : ℤ) * (1 - ((y (c, true)).toNat : ℤ))) : ℤ) : ZMod 2) =
      W ⬝ᵥ (M *ᵥ J) + W ⬝ᵥ (M *ᵥ W) := by
    rw [← hpair, ← hpair, ← sum_add_distrib, Int.cast_sum]
    refine ((Equiv.sum_comp (D.cableNumbering j) _).symm.trans (Fintype.sum_sigma _)).trans ?_
    refine sum_congr rfl fun c _ => ?_
    have hsign : (D.sign c : ZMod 2) = 1 := by unfold sign; split_ifs <;> rfl
    have hval : ∀ k l, ((y (D.cableNumbering j ⟨c, k, l⟩, false)).toNat : ZMod 2) =
        Z ⟨D.componentAt (c, false), k⟩ ∧
        ((y (D.cableNumbering j ⟨c, k, l⟩, true)).toNat : ZMod 2) =
          Z ⟨D.componentAt (c, true), l⟩ := fun k l => by
      obtain ⟨h0, h1⟩ := cableVisitAt_cableNumbering (j := j) c k l
      rw [← hz, ← hz, hZ, hZ, h0, h1]
      exact ⟨rfl, rfl⟩
    rw [Fintype.sum_prod_type]
    simp only [sign_cable, Int.cast_mul, Int.cast_sub, Int.cast_natCast, hsign,
      one_mul,
      (hval _ _).1, (hval _ _).2, mul_sub, mul_one, CharTwo.sub_eq_add, sum_add_distrib,
      sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul]
    simp only [W, J]
    rw [mul_comm]
    rfl
  have hdiag : M *ᵥ J = M.diag := funext fun i => by
    have h := ZMod.intCast_eq_zero_iff_even.2 (hev i)
    rw [Int.cast_sub, sub_eq_zero] at h
    simp only [M, J, mulVec, dotProduct, Matrix.map_apply, Matrix.diag_apply, eq_intCast] at h ⊢
    rw [← h, Int.cast_sum]
    simp
  rw [hT, hdiag, dotProduct_mulVec_self_eq_dotProduct_diag ((underMatrix_isSymm hD).map _),
    CharTwo.add_self_eq_zero]

/-- The bracket of an evenly linked planar diagram with `n` components has squared modulus `2 ^ n`
at every primitive sixteenth root of unity. -/
theorem bracketEval_mul_inv_eq_two_pow (hD : D.IsPlanar) (h : D.IsEvenlyLinked)
    (ha : IsPrimitiveRoot (a : ℂ) 16) :
    bracketEval a D.kauffmanBracket * bracketEval a⁻¹ D.kauffmanBracket = 2 ^ D.numComponents := by
  set a₀ : ℂˣ := Units.mk0 (Complex.exp (-(Real.pi * Complex.I / 8))) (Complex.exp_ne_zero _)
  have ha₀ : IsPrimitiveRoot (a₀ : ℂ) 16 := by
    have h := (Complex.isPrimitiveRoot_exp 16 (by norm_num)).inv
    rw [← Complex.exp_neg] at h
    rwa [show (a₀ : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I / (16 : ℕ))) from
      congrArg Complex.exp (by push_cast; ring)]
  suffices key : bracketEval a₀ D.kauffmanBracket * bracketEval a₀⁻¹ D.kauffmanBracket =
      2 ^ D.numComponents by
    have h0 := bracketEval_eq_zero_of_isPrimitiveRoot (by norm_num) ha₀ ha
      (p := D.kauffmanBracket * LaurentPolynomial.invert D.kauffmanBracket - 2 ^ D.numComponents)
      (by rw [map_sub, map_mul, map_pow, map_ofNat, bracketEval_invert, key, sub_self])
    rwa [map_sub, map_mul, map_pow, map_ofNat, bracketEval_invert, sub_eq_zero] at h0
  rw [← conj_bracketEval ha₀ (by norm_num), Complex.mul_conj]
  by_cases hne : D.numCrossings ≠ 0 ∨ D.numFreeCircles ≠ 0
  · obtain ⟨M, L, -, hL⟩ := IsPlanar.exists_represents hD
    obtain ⟨r, hr, he⟩ := hL.exists_sign_eval_I h
    have hn : D.numComponents ≠ 0 := D.toUnorientedDiagram.numComponents_ne_zero_iff.2 hne
    have hnorm : ∀ k : ℤ, ‖((a₀ ^ k : ℂˣ) : ℂ)‖ = 1 := fun k => by
      rw [Units.val_zpow_eq_zpow_val, norm_zpow, ha₀.norm'_eq_one (by norm_num), _root_.one_zpow]
    have hsqrt : a₀ ^ (-2 : ℤ) = sqrtI := Units.ext <| by
      rw [Units.val_zpow_eq_zpow_val]
      show Complex.exp (-(Real.pi * Complex.I / 8)) ^ (-2 : ℤ) =
        Complex.exp (Real.pi * Complex.I / 4)
      rw [← Complex.exp_int_mul]
      push_cast
      ring_nf
    have hsub : ∀ p, LaurentPolynomial.eval₂ (Int.castRingHom ℂ) sqrtI p =
        bracketEval a₀ (jonesToBracketVariable p) := fun p => by
      induction p using LaurentPolynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq]
      | C_mul_T n m =>
        simp only [bracketEval, map_mul, jonesToBracketVariable_C, jonesToBracketVariable_T,
          LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, ← hsqrt, ← zpow_mul]
    rw [hsub, jonesToBracketVariable_jonesPolynomial, jonesPolynomialA, map_mul] at he
    have hcurl : ‖bracketEval a₀ (LaurentPolynomial.C (((-3 * D.writhe).negOnePow : ℤˣ) : ℤ) *
        LaurentPolynomial.T (-3 * D.writhe))‖ = 1 := by
      rw [bracketEval, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, norm_mul,
        hnorm, mul_one]
      rcases Int.units_eq_one_or (-3 * D.writhe).negOnePow with e | e <;> rw [e] <;> simp
    have hred : ‖bracketEval a₀ D.reducedKauffmanBracket‖ =
        Real.sqrt 2 ^ (D.numComponents - 1) := by
      have := congrArg (‖·‖) he
      simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_intCast,
        hcurl, one_mul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)] at this
      rw [this]
      rcases hr with rfl | rfl <;> simp
    have hcircle : ‖bracketEval a₀ circleValue‖ = Real.sqrt 2 := by
      have h2 := congrArg (‖·‖) (bracketEval_circleValue_sq_of_pow_eight (a := a₀)
        (IsPrimitiveRoot.eq_neg_one_of_two_right (ha₀.pow (by norm_num) (by norm_num))))
      simp only [norm_pow, Complex.norm_ofNat] at h2
      rw [← h2, Real.sqrt_sq (norm_nonneg _)]
    rw [← UnorientedDiagram.circleValue_mul_reducedKauffmanBracket hne, map_mul,
      Complex.normSq_eq_norm_sq, norm_mul, hcircle, hred, ← pow_succ',
      show D.numComponents - 1 + 1 = D.numComponents by omega, ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt (by norm_num)]
    norm_num
  · have h0 : D.numComponents = 0 := by
      by_contra hn
      exact hne (D.toUnorientedDiagram.numComponents_ne_zero_iff.1 hn)
    rw [not_or, not_not, not_not] at hne
    simp [h0, kauffmanBracket_of_numCrossings_eq_zero D hne.1, hne.2]

variable {S : Finset D.Component}

theorem isCharacteristicSet_iff_even (i : D.Component) :
    ∑ k ∈ S, (D.underMatrix i k : ZMod 2) = D.underMatrix i i ↔
      Even ((D.underMatrix *ᵥ fun x => (D.mixedCopies S x : ℤ)) i - D.underMatrix i i) := by
  classical
  rw [← ZMod.intCast_eq_zero_iff_even, Int.cast_sub, sub_eq_zero]
  refine Eq.congr_left ?_
  simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by
    simp [mixedCopies, hk, show (2 : ZMod 2) = 0 from rfl]]
  exact Finset.sum_congr rfl fun k hk => by simp [mixedCopies, hk]

/-- Where the set is not characteristic the bracket of the mixed cable vanishes. -/
theorem bracketEval_cable_mixedCopies_eq_zero (hD : D.IsPlanar)
    (hS : ¬ IsCharacteristicSet D.underMatrix S) (ha : IsPrimitiveRoot (a : ℂ) 16) :
    bracketEval a (D.cable (D.mixedCopies S)).kauffmanBracket = 0 := by
  simp only [IsCharacteristicSet, isCharacteristicSet_iff_even, not_forall,
    Int.not_even_iff_odd] at hS
  obtain ⟨i, hi⟩ := hS
  exact bracketEval_kauffmanBracket_eq_zero (isPlanar_cable hD mixedCopies_pos)
    (not_isEvenlyLinked_cable hD mixedCopies_pos hi) ha

/-- For a characteristic set each component outside doubles the bracket of the sublink. -/
theorem bracketEval_cable_mixedCopies (hD : D.IsPlanar)
    (hS : IsCharacteristicSet D.underMatrix S) (ha : IsPrimitiveRoot (a : ℂ) 16) :
    bracketEval a (D.cable (D.mixedCopies S)).kauffmanBracket =
      2 ^ Sᶜ.card * bracketEval a (D.cable (sublinkCopies S)).kauffmanBracket := by
  classical
  set a₁ : ℂˣ := Units.mk0 (Complex.exp (3 * Real.pi * Complex.I / 8)) (Complex.exp_ne_zero _)
  have ha₁ : IsPrimitiveRoot (a₁ : ℂ) 16 := by
    have h := (Complex.isPrimitiveRoot_exp 16 (by norm_num)).pow_of_coprime 3 (by norm_num)
    rwa [← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (16 : ℕ)) =
      3 * Real.pi * Complex.I / 8 by push_cast; ring] at h
  suffices key : bracketEval a₁ (D.cable (D.mixedCopies S)).kauffmanBracket =
      2 ^ Sᶜ.card * bracketEval a₁ (D.cable (sublinkCopies S)).kauffmanBracket by
    have h0 := bracketEval_eq_zero_of_isPrimitiveRoot (by norm_num) ha₁ ha
      (p := (D.cable (D.mixedCopies S)).kauffmanBracket -
        2 ^ Sᶜ.card * (D.cable (sublinkCopies S)).kauffmanBracket)
      (by rw [map_sub, map_mul, map_pow, map_ofNat, key, sub_self])
    rwa [map_sub, map_mul, map_pow, map_ofNat, sub_eq_zero] at h0
  have h8 : (a₁ : ℂ) ^ 8 = -1 :=
    IsPrimitiveRoot.eq_neg_one_of_two_right (ha₁.pow (by norm_num) (by norm_num))
  have hδ : bracketEval a₁ circleValue = (Real.sqrt 2 : ℝ) := by
    have he : ∀ θ : ℝ, -Complex.exp (θ * Complex.I) - Complex.exp (-θ * Complex.I) =
        ((-(2 * Real.cos θ) : ℝ) : ℂ) := fun θ => by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      push_cast
      ring
    rw [bracketEval_circleValue, Units.val_mk0, ← Complex.exp_int_mul, ← Complex.exp_int_mul]
    rw [show (((2 : ℤ) : ℂ)) * (3 * Real.pi * Complex.I / 8) =
        ((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show (((-2 : ℤ) : ℂ)) * (3 * Real.pi * Complex.I / 8) =
        -((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring, he]
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
    push_cast
    ring
  have hP := isPlanar_cable hD (mixedCopies_pos (S := S))
  have hmixed := bracketEval_mul_inv_eq_two_pow hP
    (isEvenlyLinked_cable hD mixedCopies_pos fun i => (isCharacteristicSet_iff_even i).1 (hS i)) ha₁
  have hne : bracketEval a₁ (D.cable (D.mixedCopies S)).kauffmanBracket ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hmixed
    exact pow_ne_zero _ two_ne_zero hmixed.symm
  have hP' := isPlanar_cable_of_isPlanar hD (sublinkCopies S)
  obtain ⟨r, hr, hrel⟩ := exists_bracketEval_cable_mixedCopies_eq h8 hδ hD hP' hne
  have hev : (D.cable (sublinkCopies S)).IsEvenlyLinked := by
    by_contra h
    exact hne (by rw [hrel, bracketEval_kauffmanBracket_eq_zero hP' h ha₁, mul_zero])
  have hsub := bracketEval_mul_inv_eq_two_pow hP' hev ha₁
  rw [← conj_bracketEval ha₁ (by norm_num), hrel, map_mul, Complex.conj_ofReal] at hmixed
  rw [← conj_bracketEval ha₁ (by norm_num)] at hsub
  rw [numComponents_cable_eq_sum hD] at hmixed hsub
  have hS1 : ∑ i, sublinkCopies S i = S.card := by simp [sublinkCopies]
  have hS2 : ∑ i, D.mixedCopies S i = S.card + 2 * Sᶜ.card := by
    rw [← Finset.sum_compl_add_sum S, add_comm, Finset.sum_congr rfl fun i hi => if_pos hi,
      Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_compl.1 hi)]
    simp [mul_comm]
  rw [hS1] at hsub
  rw [hS2, pow_add, ← hsub, mul_mul_mul_comm, mul_comm] at hmixed
  have hr2 : r = 2 ^ Sᶜ.card := by
    have hne' : bracketEval a₁ (D.cable (sublinkCopies S)).kauffmanBracket *
        conj (bracketEval a₁ (D.cable (sublinkCopies S)).kauffmanBracket) ≠ 0 := by
      rw [hsub]; exact pow_ne_zero _ two_ne_zero
    have hsq : (r : ℂ) * r = 2 ^ (2 * Sᶜ.card) := mul_left_cancel₀ hne' hmixed
    have hsq' : r ^ 2 = (2 ^ Sᶜ.card) ^ 2 := by
      rw [← pow_mul, mul_comm Sᶜ.card, sq]
      exact_mod_cast hsq
    exact (pow_left_inj₀ hr.le (by positivity) two_ne_zero).1 hsq'
  rw [hrel, hr2]
  push_cast
  rfl

end LinkDiagram

end Canon

end
