/-
Tests for the SO(3) invariant of a 3-manifold with a framed link and a chosen global dimension.
-/
import Canon.WRT.SkeinHermitianForm.SurgeryValue
import Canon.WRT.BHMVPair
import Canon.WRT.Pair.Sanity
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.SurgeryValue
import Canon.Lemmas.LinkPoly.BracketLoopOne
import Canon.Lemmas.LinkPoly.HopfCable
import Canon.Lemmas.FurtherTheorems.IntegralForm.SignValues
import Canon.Lemmas.WRT.AnomalyFactor
import Canon.Lemmas.WRT.ChebyshevSumOdd
import Canon.Lemmas.WRT.PairDiagramHopf
import Canon.Lemmas.WRT.SkeinHermitianFormLaws
import Canon.Lemmas.WRT.SO3PairTools

/-!
# Tests for `ComparisonTheorems.SkeinHermitianForm.IsSurgeryValue`

* The global dimension: the sum of the squares of the quantum dimensions; the positive number
  `√p / |A² - A⁻²|` and its negative; the anomaly constant.
* Values: the 3-sphere has the value `1 / D`, also through surgery on unknots with framing `±1`; a
  link in the 3-sphere has its bracket divided by `D`; `S² × S¹` has the value `1`, and `0` with a
  fibre; the connected sum of `n` copies of `S² × S¹` has the value `D ^ (n - 1)`.
* Properties: without a link the formula is that of Larsen and Wang; the two choices of `D` differ
  by a sign given by the first Betti number; the opposite orientation gives the complex conjugate;
  at `p = 3` there is one value, `D ^ (1 + b₁)`.
* The other invariants of the library: `WRT.IsPairValue` is the case `D = 1 / η`, and the formula of
  `WRT.IsBHMVPairValue` agrees on unlinks of signature zero and at `p = 3`.
* Non-examples: an even index, `p = 1`, a root of another order, another `D`, the empty manifold,
  `ℝ³`.
-/

namespace ComparisonTheorems.SkeinHermitianForm.SurgeryValueSanity

open scoped Manifold ContDiff
open Metric Diagram Polynomial WRT WRT.PairSanity

noncomputable section

variable {p : ℕ} {A : ℂˣ} {D : ℂ}

/-! ### The brackets of the colours -/

/-- The bracket of the `n`-th Jones–Wenzl element is the quantum integer `[n + 1]` up to sign. -/
theorem sub_mul_eval_S {x y : ℂ} (h : x * y = 1) (n : ℕ) :
    (x - y) * (Chebyshev.S ℂ (n : ℤ)).eval (-x - y) = (-1) ^ n * (x ^ (n + 1) - y ^ (n + 1)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more n ih₀ ih₁ =>
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, Chebyshev.S_add_two, eval_sub,
      eval_mul, eval_X, mul_sub, ih₀, mul_left_comm,
      show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, ih₁]
    linear_combination (-1 : ℂ) ^ n * (x ^ (n + 1) - y ^ (n + 1)) * h

/-- The brackets of the colours `i` and `p - 2 - i` agree, on an unknot and on a circle around a
strand. -/
theorem eval_S_reflect {x y : ℂ} (h : x * y = 1) (hne : x - y ≠ 0) {i j : ℕ} (hp : Odd (j + i + 2))
    (hx : x ^ (j + i + 2) = 1) :
    (Chebyshev.S ℂ (j : ℤ)).eval (-x - y) = (Chebyshev.S ℂ (i : ℤ)).eval (-x - y) := by
  have hxy (n : ℕ) : x ^ n * y ^ n = 1 := by rw [← mul_pow, h, one_pow]
  have h1 : x ^ (j + 1) = y ^ (i + 1) := by
    linear_combination y ^ (i + 1) * hx - x ^ (j + 1) * hxy (i + 1)
  have h2 : y ^ (j + 1) = x ^ (i + 1) := by
    have hy : y ^ (j + i + 2) = 1 := by
      have := hxy (j + i + 2)
      rwa [hx, one_mul] at this
    linear_combination x ^ (i + 1) * hy - y ^ (j + 1) * hxy (i + 1)
  have h3 : (-1 : ℂ) ^ j = -(-1) ^ i := by
    have h4 := hp.neg_one_pow (α := ℂ)
    have h5 : (-1 : ℂ) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; simp
    linear_combination (-1 : ℂ) ^ i * h4 - (-1 : ℂ) ^ j * h5
  refine mul_left_cancel₀ hne ?_
  rw [sub_mul_eval_S h, sub_mul_eval_S h, h1, h2, h3]
  ring

/-- A sum over the colours `0, 1, …, (p - 3) / 2` is the sum over `0, 2, …, p - 3` if the terms of
`i` and `p - 2 - i` agree. -/
theorem sum_half_eq (hp : Odd p) {w : ℕ → ℂ} (hw : ∀ i j, j + i + 2 = p → w j = w i) :
    ∑ i ∈ Finset.range ((p - 1) / 2), w i = ∑ i ∈ levelColours p, w i := by
  have h (i : ℕ) (hi : i < p - 1) : w (p - 2 - i) = w i := hw _ _ (by omega)
  rw [levelColours_of_odd hp]
  exact mul_left_cancel₀ two_ne_zero
    ((sum_range_eq_two_mul_sum_half hp w h).symm.trans (sum_range_eq_two_mul_sum_even hp w h))

/-- Property. The Kirby colour with the even colours `0, 2, …, p - 3` and that with the colours
`0, 1, …, (p - 3) / 2` have the same bracket on an unknot with any framing. -/
theorem colouredStabilizer_half (hp : Odd p) (h3 : 3 ≤ p) (hA : IsPrimitiveRoot A (2 * p)) (k : ℤ) :
    colouredStabilizer A (Finset.range ((p - 1) / 2)) k =
      colouredStabilizer A (levelColours p) k := by
  have hAp : A ^ p = -1 := by
    refine Units.ext ?_
    have h := (IsPrimitiveRoot.coe_units_iff.2 hA).pow (by omega) (mul_comm 2 p)
    simpa using h.eq_neg_one_of_two_right
  have hne : ((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ) ≠ 0 := by
    have h := sq_sub_inv_sq_ne_zero hA h3
    rwa [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  rw [colouredStabilizer_eq_sum, colouredStabilizer_eq_sum]
  refine sum_half_eq hp fun i j hj => ?_
  have hμ : twistFactor A j = twistFactor A i := by
    have h : ((j * (j + 2) : ℕ) : ℤ) = (p : ℤ) * ((j : ℤ) - i) + ((i * (i + 2) : ℕ) : ℤ) := by
      rw [← hj]
      push_cast
      ring
    rw [twistFactor, twistFactor, ← zpow_natCast A, h, zpow_add, zpow_mul, zpow_natCast, hAp,
      zpow_natCast, ← mul_assoc, ← zpow_natCast (-1 : ℂˣ) j, ← zpow_add, ← zpow_natCast (-1 : ℂˣ) i,
      show (j : ℤ) + (j - i) = i + 2 * (j - i) by ring, zpow_add, zpow_mul]
    simp
  rw [eval_S_reflect (Units.mul_inv _) hne (hj ▸ hp) (by
    rw [hj, ← Units.val_pow_eq_pow_val, ← pow_mul, hA.pow_eq_one, Units.val_one]), hμ]

/-! ### The global dimension and the anomaly constant -/

/-- Value. The sum of the squares of the quantum dimensions `[i + 1]` of the colours
`i = 0, 2, …, p - 3`, where `[n] = (A^(2n) - A^(-2n)) / (A² - A⁻²)`, is `-p / (A² - A⁻²)²`, and it
is the bracket of the unknot with framing `0` coloured by `ω`. -/
theorem sum_quantumDimension_sq (hp : Odd p) (h3 : 3 ≤ p) (hA : IsPrimitiveRoot A (2 * p)) :
    ∑ i ∈ (Finset.range (p - 2)).filter Even,
        (((A : ℂ) ^ (2 * (i + 1)) - ((A⁻¹ : ℂˣ) : ℂ) ^ (2 * (i + 1))) /
          ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ^ 2 =
      -(p : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 ∧
    colouredStabilizer A (levelColours p) 0 =
      -(p : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 := by
  have hne := sq_sub_inv_sq_ne_zero hA h3
  have hab : (A : ℂ) ^ 2 * ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have hcol : colouredStabilizer A (levelColours p) 0 =
      -(p : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 := by
    rw [← colouredStabilizer_half hp h3 hA, eq_div_iff (pow_ne_zero 2 hne), mul_comm,
      ← sq_mul_sum_eval_S_sq_of_odd (IsPrimitiveRoot.coe_units_iff.2 hA) hp h3 (Units.mul_inv A),
      colouredStabilizer_eq_sum]
    simp [← inv_pow]
  refine ⟨?_, hcol⟩
  rw [← hcol, colouredStabilizer_eq_sum, levelColours_of_odd hp,
    show (Finset.range (p - 1)).filter Even = (Finset.range (p - 2)).filter Even by
      obtain ⟨m, rfl⟩ := hp
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨h, k, hk⟩ => ⟨by omega, k, hk⟩, fun ⟨h, k, hk⟩ => ⟨by omega, k, hk⟩⟩]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := sub_mul_eval_S hab i
  rw [(Finset.mem_filter.1 hi).2.neg_one_pow, one_mul, ← pow_mul, ← pow_mul] at h
  rw [zpow_zero, Units.val_one, mul_one, ← h, mul_div_cancel_left₀ _ hne]
  simp

/-- Value. The bracket of the unknot with framing `0` coloured by `ω` is `D²`, and the inverse of
the anomaly constant `κ = D⁻¹ ⟨ω⟩_{U₊}` is `p₋ / D`, where `p₋ = ⟨ω⟩_{U₋}` is the sum of the
`θ_i⁻¹ d_i²`. -/
theorem anomaly_mul (hD : IsGlobalDimension p A D) :
    D ≠ 0 ∧ colouredStabilizer A (levelColours p) 0 = D ^ 2 ∧
      (D⁻¹ * colouredStabilizer A (levelColours p) 1) *
        (D⁻¹ * colouredStabilizer A (levelColours p) (-1)) = 1 := by
  refine ⟨hD.ne_zero, by rw [hD.2.2.2, (sum_quantumDimension_sq hD.1 hD.2.1 hD.2.2.1).2], ?_⟩
  rw [← eta_sq_mul_colouredStabilizer_one_mul_neg_one hD.1 hD.2.1 A
    (.inl (IsPrimitiveRoot.coe_units_iff.2 hD.2.2.1))]
  rcases (isGlobalDimension_iff.1 hD).2 with h | h <;> rw [h]
  · rw [inv_inv]
    ring
  · rw [inv_neg, inv_inv]
    ring

/-! ### The formula on diagrams -/

/-- Value. A pair presented by a diagram without surgery components, a framed link in the 3-sphere,
has the Kauffman bracket of the link divided by `D` as its value. The state sum of the diagram has
the writhes as framings, and each further full twist multiplies it by `-A³`. -/
theorem isSurgeryValue_of_forall_false (p : ℕ) (A : ℂˣ) (D : ℂ) (P : PD) (o : P.Orientation)
    (f : P.Component → ℤ) :
    surgeryNumber p A D P o f (fun _ => false) =
        D⁻¹ * ((∏ a, (((-A ^ 3) ^ (f a - P.linking o a a) : ℂˣ) : ℂ)) *
          LinkPoly.bracketAt A P) ∧
      (IsGlobalDimension p A D → ∀ (N : BordismB.ClosedOrientedManifold 3)
        (K : Skein.FramedLink (𝓡 3) N.carrier),
          IsPairDiagram P o f (fun _ => false) N.carrier N.orientation K →
            IsSurgeryValue p A D N.carrier N.orientation K
              (D⁻¹ * ((∏ a, (((-A ^ 3) ^ (f a - P.linking o a a) : ℂˣ) : ℂ)) *
                LinkPoly.bracketAt A P))) := by
  have h : surgeryNumber p A D P o f (fun _ => false) =
      D⁻¹ * ((∏ a, (((-A ^ 3) ^ (f a - P.linking o a a) : ℂˣ) : ℂ)) *
        LinkPoly.bracketAt A P) := by
    have hcard : Fintype.card {a : P.Component // (fun _ => false) a = true} = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun a => Bool.noConfusion a.2⟩
    have : IsEmpty {a : P.Component // (fun _ => false) a = true} := ⟨fun a => Bool.noConfusion a.2⟩
    have hsig : (((framedLinkingMatrix P o f).submatrix
        (Subtype.val : {a : P.Component // (fun _ => false) a = true} → _)
        Subtype.val).map (Int.cast : ℤ → ℝ)).signature = 0 := by
      unfold Matrix.signature Matrix.posInertia Matrix.negInertia
      rw [Matrix.charpoly, Matrix.det_isEmpty]
      simp
    have h1 : twistFactor A 1 = -A ^ 3 := by simp [twistFactor]
    rw [surgeryNumber, hcard, hsig, ← LinkPoly.multiBracketAt_C_mul_X, h1]
    simp
  exact ⟨h, fun hD N K hP => ⟨hD, P, o, f, _, hP, h.symm⟩⟩

/-- The formula on a diagram without crossings all of whose components are surgery components. -/
theorem surgeryNumber_of_numCrossings_eq_zero (p : ℕ) (A : ℂˣ) (D : ℂ) (P : PD)
    (h0 : P.numCrossings = 0) (o : P.Orientation) (f : P.Component → ℤ) :
    surgeryNumber p A D P o f (fun _ => true) =
      D ^ (-1 - (Fintype.card P.Component : ℤ)) *
        (D⁻¹ * colouredStabilizer A (levelColours p) 1) ^ (-∑ a, (SignType.sign (f a) : ℤ)) *
        ∏ a, colouredStabilizer A (levelColours p) (f a) := by
  have hcard (q : P.Component → Prop) [DecidablePred q] :
      (Fintype.card {a : {a : P.Component // (fun _ => true) a = true} // q a.1} : ℤ) =
        ∑ a, if q a then 1 else 0 := by
    rw [Finset.sum_boole, ← Fintype.card_subtype]
    exact congrArg _ (Fintype.card_congr
      ((Equiv.subtypeUnivEquiv fun a : P.Component => rfl).subtypeEquiv fun a => Iff.rfl))
  have hsig : (((framedLinkingMatrix P o f).submatrix
      (Subtype.val : {a // (fun _ : P.Component => true) a = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ)).signature = ∑ a, (SignType.sign (f a) : ℤ) := by
    rw [Matrix.signature, posInertia_submatrix_of_numCrossings_eq_zero _ _ _ _ h0,
      negInertia_submatrix_of_numCrossings_eq_zero _ _ _ _ h0, hcard fun a => 0 < f a,
      hcard fun a => f a < 0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases lt_trichotomy (f a) 0 with h | h | h
    · simp [h, not_lt.2 h.le, sign_neg h]
    · simp [h]
    · simp [h, not_lt.2 h.le, sign_pos h]
  have hc : Fintype.card {a : P.Component // (fun _ => true) a = true} =
      Fintype.card P.Component := Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => rfl)
  rw [surgeryNumber, hsig, hc, LinkPoly.multiBracketAt_of_numCrossings_eq_zero A P h0]
  simp only [P.linking_of_numCrossings_eq_zero o h0, sub_zero, if_true]
  rfl

/-- Value. Unlinked circles with framings `±1`, on which surgery gives the 3-sphere, have the number
`1 / D`: a blow-up does not change it. -/
theorem isSurgeryValue_blowUp (hD : IsGlobalDimension p A D) (P : PD) (h0 : P.numCrossings = 0)
    (o : P.Orientation) (f : P.Component → ℤ) (hf : ∀ a, f a = 1 ∨ f a = -1) :
    surgeryNumber p A D P o f (fun _ => true) = D⁻¹ ∧
      ∀ (N : BordismB.ClosedOrientedManifold 3) (K : Skein.FramedLink (𝓡 3) N.carrier),
        IsPairDiagram P o f (fun _ => true) N.carrier N.orientation K →
          IsSurgeryValue p A D N.carrier N.orientation K D⁻¹ := by
  have h : surgeryNumber p A D P o f (fun _ => true) = D⁻¹ := by
    classical
    obtain ⟨hD0, -, h1⟩ := anomaly_mul hD
    have hk := left_ne_zero_of_mul_eq_one h1
    rw [surgeryNumber_of_numCrossings_eq_zero p A D P h0]
    generalize hκ : D⁻¹ * colouredStabilizer A (levelColours p) 1 = κ at *
    have h2 (a : P.Component) :
        colouredStabilizer A (levelColours p) (f a) = D * κ ^ (SignType.sign (f a) : ℤ) := by
      rcases hf a with h | h <;> rw [h]
      · simp [← hκ, hD0]
      · rw [sign_neg (by norm_num), SignType.coe_neg_one, zpow_neg_one,
          inv_eq_of_mul_eq_one_right h1, mul_inv_cancel_left₀ hD0]
    have h3 (t : Finset P.Component) : ∏ a ∈ t, κ ^ (SignType.sign (f a) : ℤ) =
        κ ^ ∑ a ∈ t, (SignType.sign (f a) : ℤ) := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hk]
    rw [Finset.prod_congr rfl fun a _ => h2 a, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, h3, mul_mul_mul_comm, ← zpow_add₀ hk, neg_add_cancel, zpow_zero, mul_one,
      ← zpow_natCast D, ← zpow_add₀ hD0, sub_add_cancel, zpow_neg_one]
  exact ⟨h, fun N K hP => ⟨hD, P, o, f, _, hP, h.symm⟩⟩

/-- Value. The connected sum of `n` copies of `S² × S¹`, presented by `n` unlinked circles with
framing `0`, has the value `D ^ (n - 1)`: a connected sum multiplies the values and `D`. -/
theorem isSurgeryValue_unlink (hD : IsGlobalDimension p A D) (P : PD) (h0 : P.numCrossings = 0)
    (o : P.Orientation) :
    surgeryNumber p A D P o (fun _ => 0) (fun _ => true) =
        D ^ ((Fintype.card P.Component : ℤ) - 1) ∧
      ∀ (N : BordismB.ClosedOrientedManifold 3) (K : Skein.FramedLink (𝓡 3) N.carrier),
        IsPairDiagram P o (fun _ => 0) (fun _ => true) N.carrier N.orientation K →
          IsSurgeryValue p A D N.carrier N.orientation K
            (D ^ ((Fintype.card P.Component : ℤ) - 1)) := by
  have h : surgeryNumber p A D P o (fun _ => 0) (fun _ => true) =
      D ^ ((Fintype.card P.Component : ℤ) - 1) := by
    obtain ⟨hD0, h2, -⟩ := anomaly_mul hD
    rw [surgeryNumber_of_numCrossings_eq_zero p A D P h0, h2]
    simp only [sign_zero, SignType.coe_zero, Finset.sum_const_zero, neg_zero, zpow_zero, mul_one,
      Finset.prod_const, Finset.card_univ]
    rw [← pow_mul, ← zpow_natCast D, ← zpow_add₀ hD0]
    congr 1
    push_cast
    ring
  exact ⟨h, fun N K hP => ⟨hD, P, o, _, _, hP, h.symm⟩⟩

/-- Link with `WRT.IsBHMVPairValue`, whose formula has the colours `0, 1, …, (p - 3) / 2` and is
used on presentations of signature zero. Without crossings, and always for `p = 3`, such a
presentation gives one number, a value of both. -/
theorem isSurgeryValue_diagramValue (hD : IsGlobalDimension p A D) (P : PD) (o : P.Orientation)
    (f : P.Component → ℤ) (c : P.Component → Bool) (h0 : P.numCrossings = 0 ∨ p = 3)
    (N : BordismB.ClosedOrientedManifold 3) (K : Skein.FramedLink (𝓡 3) N.carrier)
    (hP : IsPairDiagram P o f c N.carrier N.orientation K)
    (hs : (((framedLinkingMatrix P o f).submatrix (Subtype.val : {a // c a = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ)).signature = 0) :
    IsSurgeryValue p A D N.carrier N.orientation K
        (IsBHMVPairValue.diagramValue p A D P o f c) ∧
      IsBHMVPairValue p A D N.carrier N.orientation K
        (IsBHMVPairValue.diagramValue p A D P o f c) := by
  have h : surgeryNumber p A D P o f c = IsBHMVPairValue.diagramValue p A D P o f c := by
    have h1 : D ^ (-1 - (Fintype.card {a // c a = true} : ℤ)) =
        D⁻¹ ^ (1 + Fintype.card {a // c a = true}) := by
      rw [show (-1 - (Fintype.card {a // c a = true} : ℤ)) =
        -((1 + Fintype.card {a // c a = true} : ℕ) : ℤ) by push_cast; ring, ← inv_zpow',
        zpow_natCast]
    rw [surgeryNumber, IsBHMVPairValue.diagramValue, hs, neg_zero, zpow_zero, mul_one, h1]
    congr 1
    rcases h0 with h | rfl
    · rw [LinkPoly.multiBracketAt_of_numCrossings_eq_zero A P h,
        LinkPoly.multiBracketAt_of_numCrossings_eq_zero A P h]
      refine Finset.prod_congr rfl fun a _ => ?_
      split_ifs
      · exact (colouredStabilizer_half hD.1 hD.2.1 hD.2.2.1 _).symm
      · rfl
    · rw [show levelColours 3 = Finset.range ((3 - 1) / 2) by decide]
  exact ⟨⟨hD, P, o, f, c, hP, h.symm⟩, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2, P, o, f, c,
    ⟨⟨K, Relation.EqvGen.refl _, hP⟩, hs⟩, rfl⟩

/-- A factor of the colours of all the components comes out of the multi-bracket. -/
theorem multiBracketAt_C_mul (A : ℂˣ) (P : PD) (r : ℂ) (q : P.Component → ℂ[X]) :
    LinkPoly.multiBracketAt A P (fun a => C r * q a) =
      r ^ Fintype.card P.Component * LinkPoly.multiBracketAt A P q := by
  rw [← LinkPoly.multiBracketAt_of_subset A P (fun a => C r * q a) (fun a => (q a).support)
    fun a => by rw [C_mul']; exact support_smul r _, ← LinkPoly.multiBracketAt_of_subset A P q _
      fun a => subset_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [coeff_C_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_assoc]

/-- Property. **The invariant of a 3-manifold without a link.** The values are the numbers
`D⁻¹ ⟨ω₀ * L⟩ (p₋ / D) ^ σ(L)` of Larsen and Wang, where `ω₀ = ω / D` and `p₋ = ⟨ω⟩_{U₋}`, for the
framed links `L` in the 3-sphere on which surgery gives the manifold. -/
theorem isSurgeryValue_empty_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {oM : Manifold.Orientation I M} {z : ℂ} :
    IsSurgeryValue p A D M oM ∅ z ↔ IsGlobalDimension p A D ∧
      ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
        (P : PD) (o : P.Orientation) (f : P.Component → ℤ),
        Kirby.IsSurgery L M oM ∧ P.IsFramedDiagramOfSphere o f L ∧
          z = D⁻¹ * LinkPoly.multiBracketAt A P (fun a =>
              C D⁻¹ * twistedColor A (levelColours p) (f a - P.linking o a a)) *
            (colouredStabilizer A (levelColours p) (-1) / D) ^
              ((framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).signature := by
  have key (hD : IsGlobalDimension p A D) (P : PD) (o : P.Orientation) (f : P.Component → ℤ) :
      surgeryNumber p A D P o f (fun _ => true) =
        D⁻¹ * LinkPoly.multiBracketAt A P (fun a =>
            C D⁻¹ * twistedColor A (levelColours p) (f a - P.linking o a a)) *
          (colouredStabilizer A (levelColours p) (-1) / D) ^
            ((framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).signature := by
    let u : {a : P.Component // (fun _ => true) a = true} ≃ P.Component :=
      Equiv.subtypeUnivEquiv fun _ => rfl
    have hσ : (((framedLinkingMatrix P o f).submatrix
        (Subtype.val : {a // (fun _ => true) a = true} → P.Component)
        Subtype.val).map (Int.cast : ℤ → ℝ)).signature =
        ((framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).signature := by
      unfold Matrix.signature
      rw [← Matrix.posInertia_submatrix_equiv u ((framedLinkingMatrix P o f).map _),
        ← Matrix.negInertia_submatrix_equiv u ((framedLinkingMatrix P o f).map _)]
      rfl
    obtain ⟨hD0, -, hκ⟩ := anomaly_mul hD
    rw [surgeryNumber, hσ, multiBracketAt_C_mul, Fintype.card_congr u, sub_eq_add_neg,
      zpow_add₀ hD0, zpow_neg_one, zpow_neg D, zpow_natCast, ← inv_pow, zpow_neg, ← inv_zpow,
      inv_eq_of_mul_eq_one_right hκ, div_eq_inv_mul]
    simp only [if_true]
    ring
  constructor
  · rintro ⟨hD, P, o, f, c, hP, rfl⟩
    obtain rfl := eq_true_of_isPairDiagram_empty hP
    obtain ⟨k, l, L, T, e, g, hfr, ⟨he, K, Q, comp, par, h1, h2, h3, h4, h5⟩, hc,
      ⟨h, ha, hb, hg⟩, -⟩ := hP
    obtain rfl : l = 0 := by
      by_contra hl
      obtain ⟨a, ha⟩ := he.2 (Fin.natAdd k ⟨0, Nat.pos_of_ne_zero hl⟩)
      obtain ⟨i, hi⟩ := (hc a).1 rfl
      have := congrArg Fin.val (ha.symm.trans hi)
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    exact ⟨hD, k, L, P, o, f, ⟨inferInstance, T, hfr, h, g, ha, hb, hg⟩,
      ⟨K, Q, comp, par, Equiv.ofBijective e he, h1, h2, h3, h4, h5⟩, key hD P o f⟩
  · rintro ⟨hD, n, L, P, o, f, ⟨-, T, hfr, h, g, ha, hb, hg⟩,
      ⟨K, Q, comp, par, e, h1, h2, h3, h4, h5⟩, rfl⟩
    exact ⟨hD, P, o, f, fun _ => true, ⟨n, 0, L, T, e, g, hfr,
      ⟨e.bijective, K, Q, comp, par, h1, h2, h3, h4, h5⟩,
      fun a => ⟨fun _ => ⟨e a, rfl⟩, fun _ => rfl⟩, ⟨h, ha, hb, hg⟩, by simp [Skein.bandSet]⟩,
      (key hD P o f).symm⟩

/-! ### The 3-sphere and `S² × S¹` -/

/-- Value. The 3-sphere with either orientation has the value `1 / D` if `D` is the positive number
`√p / |A² - A⁻²|` of Larsen and Wang or its negative, and for no other `D`. -/
theorem isSurgeryValue_sphere_iff (hp : Odd p) (h3 : 3 ≤ p) (hA : IsPrimitiveRoot A (2 * p))
    (oM : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    0 < Real.sqrt p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ∧
      (IsSurgeryValue p A D (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) oM ∅ D⁻¹ ↔
        D = ((Real.sqrt p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ : ℝ) : ℂ) ∨
          D = -((Real.sqrt p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ : ℝ) : ℂ)) := by
  have hc := conj_eq_inv_of_isPrimitiveRoot hA (by omega)
  have hn : ((‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ^ 2 : ℝ) : ℂ) =
      -((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub, map_pow, map_pow, hc,
      show starRingEnd ℂ ((A⁻¹ : ℂˣ) : ℂ) = (A : ℂ) by rw [← hc, starRingEnd_self_apply]]
    ring
  refine ⟨div_pos (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < p)))
    (norm_pos_iff.2 (sq_sub_inv_sq_ne_zero hA h3)), ?_⟩
  rw [← sq_eq_sq_iff_eq_or_eq_neg, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg p),
    Complex.ofReal_div, hn, Complex.ofReal_natCast, div_neg, ← neg_div]
  exact ⟨fun h => h.1.2.2.2, fun h => isSurgeryValue_sphere ⟨hp, h3, hA, h⟩ oM⟩

/-- Value. Let `P` be a diagram of a knot in the 3-sphere. With the band of any tube around the knot
the sphere has the value `(-A³) ^ (a - w) ⟨P⟩ / D`, where `a` is the linking number of the knot with
the parallel of the band and `w` the writhe of the diagram. -/
theorem isSurgeryValue_sphere_knot (hD : IsGlobalDimension p A D) {P : PD} {o : P.Orientation}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hP : P.IsDiagramOfSphere o K) (T : Knot.Tube K) :
    IsSurgeryValue p A D (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      (T.band (Function.Embedding.refl (Fin 1)))
      (D⁻¹ * ((((-A ^ 3) ^ ((T.corePair 0).sphereLinkingNumber 0 1 - P.writhe o) : ℂˣ) : ℂ) *
        LinkPoly.bracketAt A P)) := by
  obtain ⟨K', D', comp, par, e, h1, h2, h3, h4, h5⟩ :=
    hP.isFramedDiagramOfSphere_knot ((T.corePair 0).sphereLinkingNumber 0 1)
  obtain ⟨h, hh⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero
    (attachingMaps fun i : Fin 0 => T (Fin.castAdd 1 i))
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hP.card_component
  refine ⟨hD, P, o, fun _ => (T.corePair 0).sphereLinkingNumber 0 1, fun _ => false,
    ⟨0, 1, ⟨K, fun _ => (T.corePair 0).sphereLinkingNumber 0 1⟩, T, e, id,
      fun i => by rw [Fin.fin_one_eq_zero i],
      ⟨e.bijective, K', D', comp, par, h1, h2, h3, h4, h5⟩,
      fun a => ⟨fun hc => Bool.noConfusion hc, fun hi => hi.choose.elim0⟩,
      ⟨h, fun x _ => hh x, contMDiffOn_id, fun x _ => Manifold.Orientation.preservesAt_id _ x⟩,
      ?_⟩, ?_⟩
  · rw [Set.image_id]
    have h6 (j : Fin 1) : T j = T (Fin.natAdd 0 j) := by rw [Subsingleton.elim j 0]; rfl
    exact congrArg Skein.bandSet (funext₂ fun j q => congrFun (h6 j) (q.1, (q.2 : ℂ)))
  · have hlink : P.linking o x x = P.writhe o := by
      unfold PD.linking PD.writhe
      rw [Finset.filter_true_of_mem fun c _ => ⟨hx _, hx _⟩]
    rw [(isSurgeryValue_of_forall_false p A D P o _).1,
      Fintype.prod_eq_single x fun y hy => absurd (hx y) hy, hlink]

/-- Value. The manifold `S¹ × S²`, with any orientation, has the value `1`. -/
theorem isSurgeryValue_circle_prod_sphere (hD : IsGlobalDimension p A D)
    (oM : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsSurgeryValue p A D (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) oM ∅ 1 := by
  let o : circle.Orientation :=
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩
  refine ⟨hD, circle, o, fun _ => 0, fun _ => true, isPairDiagram_circle_prod_sphere oM o, ?_⟩
  rw [(isSurgeryValue_unlink hD circle rfl o).1, PD.card_component_of_numCrossings_eq_zero _ rfl]
  exact (zpow_zero D).symm

/-- Value with crossings. For `p ≥ 5` the manifold `S¹ × S²` with a circle fibre in it has the value
`0`: the Kirby colour on the surgery component kills the strand that passes through it. -/
theorem isSurgeryValue_circle_prod_sphere_fibre {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M)
    (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (K : Skein.FramedLink (𝓡 3) M) (ψ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      φ '' K = {x | ∃ t r, |r| ≤ 1 ∧ (Circle.exp t, ψ r) = x} ∧
        ∀ (p : ℕ) (A : ℂˣ) (D : ℂ), 5 ≤ p → IsGlobalDimension p A D →
          IsSurgeryValue p A D M oM K 0 := by
  obtain ⟨L, T, ψ, f, hψ, hf, h⟩ := exists_isPairDiagram_circle_prod_sphere_fibre M oM φ
  refine ⟨T.band (Function.Embedding.refl (Fin 1)), fun r => ψ r, ?_,
    fun p A D h5 hD => ⟨hD, _, _, _, _, h, ?_⟩⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨i, t, r, hr, rfl⟩, rfl⟩
      refine ⟨t, r, hr, ?_⟩
      rw [← hψ, Subsingleton.elim i 0]
      rfl
    · rintro ⟨t, r, hr, rfl⟩
      exact ⟨T 0 (t, (r : ℂ)), ⟨0, t, r, hr, rfl⟩, hψ t r⟩
  · have hp := hD.1
    have hA := IsPrimitiveRoot.coe_units_iff.2 hD.2.2.1
    have h1 : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv A
    have h0 : (twistedColor A (levelColours p) 0).eval
        (-(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4) = 0 := by
      rw [← sum_eval_S_mul_eval_S_eq_zero_of_odd hA hp h1 le_rfl (by omega), twistedColor,
        eval_finsetSum, sum_half_eq hp]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [eval_mul, eval_C, zpow_zero, Units.val_one, mul_one, neg_sq_sub_inv_sq]
      · intro i j hj
        have hr (k : ℕ) (hk : 0 < k) (hk' : k < 3) : (Chebyshev.S ℂ (j : ℤ)).eval
            (-(A : ℂ) ^ (2 * k) - ((A⁻¹ : ℂˣ) : ℂ) ^ (2 * k)) =
            (Chebyshev.S ℂ (i : ℤ)).eval
              (-(A : ℂ) ^ (2 * k) - ((A⁻¹ : ℂˣ) : ℂ) ^ (2 * k)) := by
          have h2 : (A : ℂ) ^ (2 * k) * ((A⁻¹ : ℂˣ) : ℂ) ^ (2 * k) = 1 := by
            rw [← mul_pow, h1, one_pow]
          refine eval_S_reflect h2 (fun h => ?_) (hj ▸ hp) ?_
          · refine hA.pow_ne_one_of_pos_of_lt (l := 4 * k) (by omega) (by omega) ?_
            linear_combination (A : ℂ) ^ (2 * k) * h + h2
          · rw [hj, ← pow_mul, mul_right_comm, pow_mul, hA.pow_eq_one, one_pow]
        exact congrArg₂ _ (hr 1 one_pos (by norm_num)) (hr 2 two_pos (by norm_num))
    have hne := LinkPoly.HomflyExample.hopf_component.1
    have hf' : f (LinkPoly.HomflyExample.hopf.componentOf
      (LinkPoly.HomflyExample.hopfCrossing 0, 0)) = 0 := hf
    rw [surgeryNumber, LinkPoly.multiBracketAt_hopf_of_support_subset_one A _ (by
      rw [if_neg (by rw [decide_eq_true_iff]; exact fun h => hne h.symm)]
      exact support_C_mul_X_subset _)]
    show (0 : ℂ) = _ * ((ite _ _ _ : ℂ[X]).eval _ * _)
    rw [if_pos (by rw [decide_eq_true_iff]; rfl), Kirby.linking_flatHopfOrientation, if_pos rfl,
      sub_zero, hf', h0, zero_mul, mul_zero]

/-- Property. If there is a value, `D²` is the sum of the squares of the quantum dimensions
`[i + 1]` of the colours `i = 0, 2, …, p - 3`, where `[n] = (A^(2n) - A^(-2n)) / (A² - A⁻²)`. -/
theorem sq_eq_sum_of_isSurgeryValue {N : BordismB.ClosedOrientedManifold 3}
    {K : Skein.FramedLink (𝓡 3) N.carrier} {z : ℂ}
    (h : IsSurgeryValue p A D N.carrier N.orientation K z) :
    D ^ 2 = ∑ i ∈ (Finset.range (p - 2)).filter Even,
      (((A : ℂ) ^ (2 * (i + 1)) - ((A⁻¹ : ℂˣ) : ℂ) ^ (2 * (i + 1))) /
        ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ^ 2 :=
  h.1.2.2.2.trans (sum_quantumDimension_sq h.1.1 h.1.2.1 h.1.2.2.1).1.symm

/-! ### The choice of `D` and the orientation -/

section Sign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {K : Skein.FramedLink I M} {z : ℂ}

/-- The parity of `1 + n + σ` is that of `1 + b₁` on every presentation of a 3-manifold with the
first Betti number `b₁`. -/
theorem zpow_sign_eq [IsManifold I ∞ M] {oM : Manifold.Orientation I M} {P : PD} {o : P.Orientation}
    {f : P.Component → ℤ} {c : P.Component → Bool} (h : IsPairDiagram P o f c M oM K) (x : M) :
    (-1 : ℂ) ^ (1 + (Fintype.card {a // c a = true} : ℤ) +
        (((framedLinkingMatrix P o f).submatrix (Subtype.val : {a // c a = true} → _)
          Subtype.val).map (Int.cast : ℤ → ℝ)).signature) =
      (-1) ^ (1 + Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ)) := by
  classical
  obtain ⟨k, L, ε, hL, hmat⟩ := FurtherTheorems.IntegralForm.exists_isSurgery_of_isPairDiagram h
  have hpar := FurtherTheorems.IntegralForm.even_signature_add_of_isSurgery hL x
  have hsig : (((framedLinkingMatrix P o f).submatrix (Subtype.val : {a // c a = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ)).signature =
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature := by
    simp only [Matrix.signature]
    rw [Matrix.posInertia_map_intCast_eq_of_equiv ε ((framedLinkingMatrix P o f).submatrix
        Subtype.val Subtype.val) _ hmat, Matrix.negInertia_map_intCast_eq_of_equiv ε
        ((framedLinkingMatrix P o f).submatrix Subtype.val Subtype.val) _ hmat]
  rw [hsig, Fintype.card_congr ε, Fintype.card_fin, ← zpow_natCast]
  set σ := ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature
  set b := Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ)
  rw [show 1 + (k : ℤ) + σ = ((1 + b : ℕ) : ℤ) + (σ + k + b) - 2 * b by push_cast; ring,
    zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), hpar.neg_one_zpow,
    (even_two_mul _).neg_one_zpow, mul_one, div_one]

/-- Property. The other choice of `D` multiplies the value of a 3-manifold with the first Betti
number `b₁` by `(-1) ^ (1 + b₁)`. -/
theorem isSurgeryValue_neg_iff [IsManifold I ∞ M] {oM : Manifold.Orientation I M} (x : M) :
    IsSurgeryValue p A (-D) M oM K
        ((-1) ^ (1 + Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ)) * z) ↔
      IsSurgeryValue p A D M oM K z := by
  have key {D z : ℂ} (h : IsSurgeryValue p A D M oM K z) : IsSurgeryValue p A (-D) M oM K
      ((-1) ^ (1 + Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ)) * z) := by
    obtain ⟨⟨hp, h3, hA, hD⟩, P, o, f, c, hP, rfl⟩ := h
    exact ⟨⟨hp, h3, hA, by rw [neg_sq, hD]⟩, P, o, f, c, hP, by
      rw [surgeryNumber_neg, zpow_sign_eq hP x]⟩
  refine ⟨fun h => ?_, key⟩
  have h1 := key h
  rwa [neg_neg, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at h1

/-- Link with `WRT.IsPairValue`. For `D = 1 / η`, where `η = (A² - A⁻²) / √(-p)`, the values are
those of `WRT.IsPairValue`. -/
theorem isSurgeryValue_eta_inv_iff [IsManifold I 1 M] {oM : Manifold.Orientation I M} (hp : Odd p)
    (h3 : 3 ≤ p) (hA : IsPrimitiveRoot A (2 * p)) :
    IsSurgeryValue p A (eta p A)⁻¹ M oM K z ↔ IsPairValue p A M oM K z :=
  isSurgeryValue_inv_eta_iff hp h3 hA

/-- Property. The opposite orientation of the 3-manifold gives the complex conjugate. -/
theorem isSurgeryValue_neg_orientation [IsManifold I 1 M] {oM : Manifold.Orientation I M}
    (h : IsSurgeryValue p A D M oM K z) : IsSurgeryValue p A D M (-oM) K (starRingEnd ℂ z) :=
  h.neg

/-- Property. **One value at `p = 3`.** The only colour is `0` and every link has the bracket `1`,
so a 3-manifold with the first Betti number `b₁` has the value `D ^ (1 + b₁)`, where `D = ±1`, and
no other, whatever the link in it. -/
theorem eq_of_isSurgeryValue_three [IsManifold I ∞ M] {oM : Manifold.Orientation I M} (x : M)
    (h : IsSurgeryValue 3 A D M oM K z) :
    (D = 1 ∨ D = -1) ∧ z = D ^ (1 + Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ)) := by
  obtain ⟨⟨-, -, hA, hD⟩, P, o, f, c, hP, rfl⟩ := h
  obtain ⟨h1, h2⟩ := loop_of_orderOf_eq_six hA.eq_orderOf.symm
  have he : D = 1 ∨ D = -1 := by
    refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    rw [hD, h2]
    norm_num
  have h3 : (A : ℂ) ^ 3 = -1 :=
    ((IsPrimitiveRoot.coe_units_iff.2 hA).pow (by norm_num) (by norm_num)).eq_neg_one_of_two_right
  have h4 : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv A
  have h5 : (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) = 1 := by
    generalize ((A⁻¹ : ℂˣ) : ℂ) = b at *
    generalize (A : ℂ) = a at *
    have h5 : b ^ 3 = -1 := by
      linear_combination b ^ 3 * h3 - (a ^ 2 * b ^ 2 + a * b + 1) * h4
    have h6 : (a + b) ^ 2 = 1 := by linear_combination -h1 + 2 * h4
    have h7 : (a + b) ^ 3 = -2 + 3 * (a + b) := by
      linear_combination h3 + h5 + 3 * (a + b) * h4
    linear_combination (1 / 2 : ℂ) * ((a + b) * h6 - h7)
  have h6 : twistFactor A 1 = 1 := Units.ext (by simp [twistFactor, h3])
  have h7 : LinkPoly.multiBracketAt A P (fun a => if c a = true then
      twistedColor A (levelColours 3) (f a - P.linking o a a)
      else C (((twistFactor A 1 ^ (f a - P.linking o a a) : ℂˣ) : ℂ)) * X) = 1 := by
    rw [LinkPoly.multiBracketAt_eq_prod_eval_one A h5]
    refine Finset.prod_eq_one fun a _ => ?_
    split <;> simp [twistedColor_levelColours_three, h6]
  refine ⟨he, ?_⟩
  rw [surgeryNumber, h7, mul_one, colouredStabilizer, twistedColor_levelColours_three, eval_one,
    mul_one]
  rcases he with rfl | rfl
  · simp
  · have h8 (n k : ℤ) : (-1 : ℂ) ^ (-1 - n) * (-1)⁻¹ ^ (-k) = (-1) ^ (1 + n + k) := by
      rw [show -1 - n = -(1 + n) by ring, ← inv_zpow', inv_neg_one, ← zpow_add₀ (by norm_num),
        show 1 + n + -k = 1 + n + k - 2 * k by ring, zpow_sub₀ (by norm_num),
        (even_two_mul k).neg_one_zpow, div_one]
    exact (h8 _ _).trans (zpow_sign_eq hP x)

end Sign

/-! ### Non-examples -/

/-- Non-example. There is no value for an even index or an index below `3`, at a root of another
order, or for a `D` whose square is not `-p / (A² - A⁻²)²`. -/
theorem not_isSurgeryValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {oM : Manifold.Orientation I M} {K : Skein.FramedLink I M}
    {z : ℂ} (h : Even p ∨ p < 3 ∨ orderOf A ≠ 2 * p ∨
      D ^ 2 ≠ -(p : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2) :
    ¬ IsSurgeryValue p A D M oM K z := by
  rintro ⟨⟨hp, h3, hA, hD⟩, -⟩
  rcases h with h | h | h | h
  · exact Nat.not_even_iff_odd.2 hp h
  · omega
  · exact h hA.eq_orderOf.symm
  · exact h hD

/-- Non-example. The empty manifold, which is not connected, has no value. -/
theorem not_isSurgeryValue_of_isEmpty {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [IsEmpty M]
    (oM : Manifold.Orientation (𝓡 3) M) (K : Skein.FramedLink (𝓡 3) M) (z : ℂ) :
    ¬ IsSurgeryValue p A D M oM K z :=
  fun ⟨_, P, o, f, c, h, _⟩ => not_isPairValue_of_isEmpty M oM K p A _ ⟨P, o, f, c, h, rfl⟩

/-- Non-example. The space `ℝ³`, which is not compact, has no value. -/
theorem not_isSurgeryValue_euclidean (K : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (z : ℂ) : ¬ IsSurgeryValue p A D (EuclideanSpace ℝ (Fin 3)) (Manifold.Orientation.euclidean 3)
      K z :=
  fun ⟨_, P, o, f, c, h, _⟩ => not_isPairValue_euclidean K p A _ ⟨P, o, f, c, h, rfl⟩

end

end ComparisonTheorems.SkeinHermitianForm.SurgeryValueSanity
