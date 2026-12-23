import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.IsingDoubleCable
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyFourVanishing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyJonesBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyMirror
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams
import Canon.Other.Proofs.Manifold.Rokhlin

/-!
# The Kirby colour at a primitive sixteenth root of unity

With three colours and `δ` the value of a circle at a primitive sixteenth root of unity `a`, so
`δ² = 2`, the Kirby colour puts `δ x + x²` on a component. For an even matrix of odd determinant
only the cable with two parallels of every component is left, and the two curls have the values
`-2 a³` and `-2 a⁻³`. That cable has the bracket `2 ^ n`, `n` the number of components, so
`θ` is `(-1) ^ k` for signature `8 k`, and so is `τ_ζ` at order four. Granted that a manifold has
one value of `τ_ζ`, a homology sphere with an even presentation has `(-1)` to its Rokhlin
invariant.

## Main results

* `Canon.LinkDiagram.bracketEval_kirbyBracket_three_eq_sum`
* `Canon.LinkDiagram.bracketEval_kirbyBracket_three_of_even`
* `Canon.LinkDiagram.thetaValue_eight_eq`
* `Canon.SpatialFramedLink.isWRTValue_four_iff_of_hasRokhlinValue`
* `Canon.ClosedOrientedManifold.isWRTInvariant_four_iff_of_singleValued`
-/

noncomputable section

open Finset

namespace Canon

namespace LinkDiagram

variable {D : LinkDiagram} {a : ℂˣ}

/-- A primitive sixteenth root has eighth power `-1`. -/
theorem pow_eight_eq_neg_one (ha : IsPrimitiveRoot (a : ℂ) 16) : (a : ℂ) ^ 8 = -1 :=
  (ha.pow (by norm_num) (show 16 = 8 * 2 by norm_num)).eq_neg_one_of_two_right

/-- The coefficient of `k + 1` parallels in the Kirby colour with three colours. -/
def threeColourCoeff (a : ℂˣ) (k : Fin 2) : ℂ := ![bracketEval a circleValue, 1] k

/-- At a primitive sixteenth root the Kirby colour with three colours is a combination of the
brackets of the cables with one or two parallels. -/
theorem bracketEval_kirbyBracket_three_eq_sum (ha : IsPrimitiveRoot (a : ℂ) 16) :
    bracketEval a (D.kirbyBracket 3) = ∑ k : D.Component → Fin 2,
      (∏ i, threeColourCoeff a (k i)) *
        bracketEval a (D.cable fun i => (k i : ℕ) + 1).kauffmanBracket := by
  classical
  let t : Fin 3 → ℕ → ℂ := fun c j => bracketEval a (unknotColourValue c) *
    ((Polynomial.Chebyshev.S ℤ ((c : ℕ) : ℤ)).coeff j : ℂ)
  have hS : ∀ c j : Fin 3, (Polynomial.Chebyshev.S ℤ ((c : ℕ) : ℤ)).coeff j =
      ![![1, 0, 0], ![0, 1, 0], ![-1, 0, 1]] c j := by
    intro c j
    fin_cases j <;> fin_cases c <;>
      simp [Polynomial.Chebyshev.S_two, Polynomial.coeff_X, Polynomial.coeff_one]
  have hS' : ∀ (c : Fin 3) (j : ℕ), 3 ≤ j →
      (Polynomial.Chebyshev.S ℤ ((c : ℕ) : ℤ)).coeff j = 0 := by
    intro c j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    fin_cases c <;>
      simp [Polynomial.Chebyshev.S_two, Polynomial.coeff_X, Polynomial.coeff_one]
  have hδ := bracketEval_circleValue_sq_of_pow_eight (pow_eight_eq_neg_one ha)
  have hsum : ∀ j : Fin 3, ∑ c, t c j = (Matrix.vecCons 0 (threeColourCoeff a)) j := by
    intro j
    simp only [t, hS, Fin.sum_univ_three, bracketEval_unknotColourValue,
      ← bracketEval_circleValue]
    fin_cases j <;> simp [threeColourCoeff, Polynomial.Chebyshev.S_two] <;>
      first | linear_combination hδ | linear_combination -hδ
  calc bracketEval a (D.kirbyBracket 3)
      = ∑ c : D.Component → Fin 3, ∑ j ∈ Fintype.piFinset (fun _ : D.Component => range 3),
          (∏ i, t (c i) (j i)) * bracketEval a (D.cable j).kauffmanBracket := by
        rw [kirbyBracket, map_sum]
        refine sum_congr rfl fun c _ => ?_
        simp only [coloredBracket, decoratedBracket, map_mul, map_sum, map_prod, mul_sum]
        refine Eq.trans (sum_congr rfl fun j _ => ?_)
          (sum_subset (f := fun j => (∏ i, t (c i) (j i)) *
              bracketEval a (D.cable j).kauffmanBracket)
            (Fintype.piFinset_subset _ _ fun i j hj => ?_) fun j _ hj => ?_)
        · simp only [t, prod_mul_distrib, bracketEval, eq_intCast, map_intCast]
          ring
        · rw [mem_range]
          by_contra hge
          exact Polynomial.mem_support_iff.1 hj (hS' _ j (not_lt.1 hge))
        · obtain ⟨i, hi⟩ := not_forall.1 (fun h => hj (Fintype.mem_piFinset.2 h))
          rw [prod_eq_zero (f := fun i => t (c i) (j i)) (mem_univ i)
            (by simp [t, Polynomial.notMem_support_iff.1 hi]), zero_mul]
    _ = ∑ j ∈ Fintype.piFinset (fun _ : D.Component => range 3),
          (∏ i, ∑ c, t c (j i)) * bracketEval a (D.cable j).kauffmanBracket := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [← sum_mul, ← Fintype.prod_sum fun i c => t c (j i)]
    _ = _ := by
        refine (sum_of_injOn (fun k i => (k i : ℕ) + 1) ?_ ?_ ?_ ?_).symm
        · intro k _ l _ h
          exact funext fun i => Fin.ext (Nat.succ_injective (congrFun h i))
        · intro k _
          simp only [Fintype.coe_piFinset, Set.mem_pi, coe_range, Set.mem_Iio]
          exact fun i _ => by omega
        · intro j hj hj'
          obtain ⟨i, hi⟩ : ∃ i, j i = 0 := by
            by_contra h
            push Not at h
            refine hj' ⟨fun i => ⟨j i - 1, ?_⟩, mem_univ _, funext fun i => ?_⟩
            · have := mem_range.1 (Fintype.mem_piFinset.1 hj i); omega
            · have := h i; simp; omega
          rw [prod_eq_zero (mem_univ i), zero_mul]
          simpa [hi] using hsum 0
        · intro k _
          congr 1
          refine prod_congr rfl fun i _ => ?_
          simpa [Fin.val_succ] using (hsum (k i).succ).symm

/-- For an even matrix of odd determinant the Kirby colour with three colours leaves the bracket
of the doubled diagram. -/
theorem bracketEval_kirbyBracket_three_of_even (ha : IsPrimitiveRoot (a : ℂ) 16)
    (hD : D.IsPlanar) (heven : ∀ i, Even (D.underMatrix i i)) (hdet : Odd D.underMatrix.det) :
    bracketEval a (D.kirbyBracket 3) = bracketEval a (D.cable fun _ => 2).kauffmanBracket := by
  classical
  rw [bracketEval_kirbyBracket_three_eq_sum ha, Fintype.sum_eq_single fun _ => 1]
  · simp [threeColourCoeff]
  · intro k hk
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
    rw [bracketEval_cable_eq_zero hD (fun x => Nat.succ_pos _) heven hdet ⟨i, ?_⟩ ha, mul_zero]
    rw [show k i = 0 by revert hi; generalize k i = b; fin_cases b <;> simp]
    simp

/-- The values of the two curls. -/
theorem bracketEval_kirbyBracket_three_curls (ha : IsPrimitiveRoot (a : ℂ) 16) :
    bracketEval a (curl.kirbyBracket 3) = -2 * (a : ℂ) ^ (3 : ℤ) ∧
      bracketEval a (curl.mirror.kirbyBracket 3) = -2 * (a : ℂ) ^ (-3 : ℤ) := by
  have key : ∀ b : ℂˣ, IsPrimitiveRoot (b : ℂ) 16 →
      bracketEval b (curl.kirbyBracket 3) = -2 * (b : ℂ) ^ (3 : ℤ) := fun b hb => by
    have hδ := bracketEval_circleValue_sq_of_pow_eight (pow_eight_eq_neg_one hb)
    have h8 := pow_eight_eq_neg_one hb
    rw [kirbyBracket_curl, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero,
      zero_add]
    simp only [map_add, map_mul, map_pow, bracketEval_T, bracketEval_unknotColourValue,
      ← bracketEval_circleValue]
    simp [bracketEval, zpow_ofNat, Polynomial.Chebyshev.S_two]
    simp only [bracketEval] at hδ
    linear_combination (-(b : ℂ) ^ 3 + (b : ℂ) ^ 8 * (LaurentPolynomial.eval₂
      (Int.castRingHom ℂ) b circleValue ^ 2)) * hδ + h8
  refine ⟨key a ha, ?_⟩
  rw [kirbyBracket_mirror, bracketEval_invert, key a⁻¹ (by simpa using ha.inv),
    Units.val_inv_eq_inv_val, inv_zpow, zpow_neg]

/-- For an even unimodular matrix of signature `8 k` the value `θ_8` is `(-1) ^ k`. -/
theorem thetaValue_eight_eq (ha : IsPrimitiveRoot (a : ℂ) 16) (hD : D.IsPlanar)
    (heven : ∀ i, Even (D.underMatrix i i)) (hdet : IsUnit D.underMatrix.det)
    {k : ℤ} (hk : (D.positiveIndex : ℤ) - D.negativeIndex = 8 * k) :
    D.thetaValue 8 a = (-1) ^ k := by
  classical
  have hidx : D.positiveIndex = sigPos (IntegralForm.realForm D.underMatrix) ∧
      D.negativeIndex = sigNeg (IntegralForm.realForm D.underMatrix) :=
    IntegralForm.indices_eq_of_apply_eq two_pos (Equiv.refl _) 1 fun x y => by
      simp [doubledLinkingMatrix_eq_two_smul hD]
  have hcard : D.positiveIndex + D.negativeIndex = Fintype.card D.Component := by
    rw [hidx.1, hidx.2]
    exact (IntegralForm.sign_det (underMatrix_isSymm hD) hdet.ne_zero).1
  have hodd : Odd D.underMatrix.det := by rcases Int.isUnit_iff.1 hdet with h | h <;> simp [h]
  have hn : ((-2 : ℂ)) ^ (D.positiveIndex + D.negativeIndex) =
      2 ^ (D.positiveIndex + D.negativeIndex) :=
    Even.neg_pow ⟨(D.negativeIndex + 4 * k).toNat, by omega⟩ _
  have hne : (2 : ℂ) ^ (D.positiveIndex + D.negativeIndex) ≠ 0 := pow_ne_zero _ two_ne_zero
  obtain ⟨hc, hc'⟩ := bracketEval_kirbyBracket_three_curls ha
  rw [thetaValue, show (8 - 1) / 2 = 3 from rfl,
    bracketEval_kirbyBracket_three_of_even ha hD heven hodd,
    bracketEval_cable_two (pow_eight_eq_neg_one ha) hD heven, ← hcard, hc, hc', mul_pow,
    mul_pow, mul_mul_mul_comm, ← pow_add, hn, ← zpow_natCast ((a : ℂ) ^ (3 : ℤ)),
    ← zpow_natCast ((a : ℂ) ^ (-3 : ℤ)), ← zpow_mul, ← zpow_mul, ← zpow_add₀ a.ne_zero,
    show (3 : ℤ) * D.positiveIndex + -3 * D.negativeIndex = (8 : ℕ) * (3 * k) by omega,
    zpow_mul, zpow_natCast, pow_eight_eq_neg_one ha, div_mul_cancel_left₀ hne, zpow_mul,
    ← inv_zpow]
  norm_num

end LinkDiagram

namespace SpatialFramedLink

/-- A framed link whose linking matrix has the Rokhlin value `μ` has at every primitive sixteenth
root the only value `(-1) ^ μ` of `τ_ζ`. -/
theorem isWRTValue_four_iff_of_hasRokhlinValue {F : SpatialFramedLink} {μ : ZMod 2}
    (hF : IntegralForm.HasRokhlinValue F.linkingMatrix μ) {z : ℂˣ}
    (hz : IsPrimitiveRoot (z : ℂ) 16) (x : ℂ) : F.IsWRTValue 4 z x ↔ x = (-1) ^ μ.val := by
  obtain ⟨⟨-, heven⟩, ⟨-, hdet⟩, k, hk, rfl⟩ := hF
  have hpow : (-1 : ℂ) ^ k = (-1) ^ (k : ZMod 2).val := by
    rcases Int.even_or_odd k with he | he
    · simp [he.neg_one_zpow, ZMod.intCast_eq_zero_iff_even.2 he]
    · simp [he.neg_one_zpow, ZMod.intCast_eq_one_iff_odd.2 he, ZMod.val_one]
  have key : ∀ D : LinkDiagram, D.RepresentsFramed F → D.wrtValue 4 z = (-1) ^ k := fun D hD => by
    have hU := hD.isUnit_det_underMatrix hdet
    obtain ⟨κ, hκ⟩ := hD.exists_componentEquiv
    obtain ⟨hp, hq⟩ := hD.indices_eq_inertia
    obtain ⟨K, hK, -⟩ := hD
    rw [hK.wrtValue_eq_thetaValue (by norm_num)]
    refine LinkDiagram.thetaValue_eight_eq ?_ hK.isPlanar (fun i => ?_) hU ?_
    · rw [Units.val_neg]
      rw [IsPrimitiveRoot.iff_orderOf]
      refine orderOf_eq_prime_pow (p := 2) (n := 3) ?_ ?_
      · rw [show 2 ^ 3 = 8 from rfl, (show Even 8 by decide).neg_pow,
          LinkDiagram.pow_eight_eq_neg_one hz]
        norm_num
      · rw [show 2 ^ (3 + 1) = 16 from rfl, (show Even 16 by decide).neg_pow, hz.pow_eq_one]
    · have h := hκ i i
      rw [LinkDiagram.doubledLinkingMatrix_eq_two_smul hK.isPlanar, Matrix.smul_apply,
        smul_eq_mul] at h
      rw [mul_left_cancel₀ two_ne_zero h]
      exact heven _
    · rw [hp, hq]
      exact hk
  rw [← hpow]
  constructor
  · rintro ⟨D, hD, rfl⟩
    exact key D hD
  · rintro rfl
    obtain ⟨D, hD⟩ := F.exists_representsFramed
    exact ⟨D, hD, (key D hD).symm⟩

end SpatialFramedLink

namespace ClosedOrientedManifold

/-- If a manifold has one value of `τ_ζ` at order four, then it has `(-1)` to any Rokhlin
invariant of it. -/
theorem isWRTInvariant_four_iff_of_singleValued {M : ClosedOrientedManifold 3} {μ : ZMod 2}
    (hμ : IsRokhlinInvariant M.orientation μ) {z : ℂˣ} (hz : (z : ℂ) ^ 4 = Complex.I)
    (huniq : ∀ x y, M.IsWRTInvariant 4 z x → M.IsWRTInvariant 4 z y → x = y) (x : ℂ) :
    M.IsWRTInvariant 4 z x ↔ x = (-1) ^ μ.val := by
  have hz' : IsPrimitiveRoot (z : ℂ) (4 * 4) := by
    rw [IsPrimitiveRoot.iff_orderOf]
    refine orderOf_eq_prime_pow (p := 2) (n := 3) ?_ ?_
    · rw [show 2 ^ 3 = 4 * 2 from rfl, pow_mul, hz, Complex.I_sq]; norm_num
    · rw [show 2 ^ (3 + 1) = 4 * 4 from rfl, pow_mul, hz, Complex.I_pow_four]
  obtain ⟨F, hF, hA⟩ := hμ
  have hval : M.IsWRTInvariant 4 z ((-1) ^ μ.val) :=
    ⟨⟨by norm_num, hz'⟩, F, ⟨M, ⟨F, SpatialFramedLink.isIsotopicUnoriented_refl F, hF⟩,
      AreOrientedHomeomorphic.refl _⟩, by
      rw [if_neg (by norm_num)]
      exact (F.isWRTValue_four_iff_of_hasRokhlinValue hA hz' _).2 rfl⟩
  exact ⟨fun h => huniq _ _ h hval, fun h => h ▸ hval⟩

end ClosedOrientedManifold

end Canon

end
