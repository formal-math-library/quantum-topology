import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.NetworkColours
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.NetworkValue

/-!
# A network with value not zero

The two halves of the network of a spine and its mirror, each loop closed round a circle, contract
to the pairs of coupons. With the colours and coupons chosen for them the network, summed over
Kirby colours of any degrees without integers, has a value that is not zero.

## Main definitions

* `Canon.UnrolledWeightModule.bottomNetwork`, `Canon.UnrolledWeightModule.topNetwork`: the halves.

## Main results

* `Canon.UnrolledWeightModule.colourSum_bottomNetwork`
* `Canon.UnrolledWeightModule.colourSum_topNetwork`
* `Canon.UnrolledWeightModule.exists_network_value`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon.UnrolledWeightModule

open RenormalizedInvariant SlicedTangle Generator

variable {r : ℕ} [r.AtLeastTwo] {x y : TangleEnd (UnrolledWeightModule r)}
  {v : List (TangleEnd (UnrolledWeightModule r))}

/-- The row below nested handles is that of the legs, round the inner row, and their mirror. -/
lemma loopRow_map (s : List (TangleEnd (UnrolledWeightModule r))) : ∀ J : List ℂ,
    loopRow s (J.map (highestWeightModule r)) = loopEnds r J ++ (s ++ dualEnds (loopEnds r J))
  | [] => by simp [loopRow, loopEnds]
  | j :: J => by
    simp [loopRow, loopRow_map s J, loopEnds, TangleEnd.flip]

/-- Handles joined to their mirrors are nested maxima. -/
lemma slices_loopsPairing {s : List (TangleEnd (UnrolledWeightModule r))} (D : WeightDiagram s []) :
    ∀ J : List ℂ, (loopsPairing D (J.map (highestWeightModule r))).slices =
      D.slices.map (Slice.whisker · (loopEnds r J) (dualEnds (loopEnds r J))) ++
        capsWord (loopEnds r J)
  | [] => by
    change D.slices = _
    simp [loopEnds, capsWord]
  | j :: J => by
    change ((((loopsPairing D (J.map (highestWeightModule r))).whiskerLeft
      [(highestWeightModule r j, false), (highestWeightModule r j, true)]).whiskerRight
      [(highestWeightModule r j, false), (highestWeightModule r j, true)]).slices ++
      (loopPairing (highestWeightModule r j)).slices) = _
    simp [loopPairing, slices_loopsPairing D J, SlicedTangle.comp,
      SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, ofGenerator, loopEnds, capsWord,
      Slice.whisker, TangleEnd.flip, Function.comp_def]

/-- The half of the network below: the coupons `B` and `B'`, the diagram `M` on the points, the
maxima of the points, and the loops closed round circles. -/
def bottomNetwork (J : List ℂ)
    (B : CouponColour (UnrolledWeightModule r) [] (x :: y :: (loopEnds r J ++ v)))
    (B' : CouponColour (UnrolledWeightModule r) []
      (dualEnds (y :: (loopEnds r J ++ v)) ++ [x.flip]))
    (M : WeightDiagram v v)
    (c : Fin (J.map (highestWeightModule r)).length → UnrolledWeightModule r) :
    WeightDiagram [] [x, y, y.flip, x.flip] :=
  ((ofGenerator (coupon B)).comp (((ofGenerator (coupon B')).whiskerLeft
      (x :: y :: (loopEnds r J ++ v))).copy (List.append_nil _)
        (t' := [x, y] ++ (loopRow (v ++ dualEnds v) (J.map (highestWeightModule r)) ++
          [y.flip, x.flip])) (by simp [loopRow_map, Generator.tgt]))).comp
    ((((loopsClosure true ((M.whiskerRight (dualEnds v)).comp (nestedMaxima v))
      (J.map (highestWeightModule r)) c).whiskerRight [y.flip, x.flip]).whiskerLeft [x, y]))

/-- The half of the network above: the coupons `A` and `A'` and the loops closed round circles. -/
def topNetwork (J : List ℂ) (A : CouponColour (UnrolledWeightModule r) [x, y] (loopEnds r J))
    (A' : CouponColour (UnrolledWeightModule r) [y.flip, x.flip] (dualEnds (loopEnds r J)))
    (c : Fin (J.map (highestWeightModule r)).length → UnrolledWeightModule r) :
    WeightDiagram [x, y, y.flip, x.flip] [] :=
  ((((ofGenerator (coupon A)).whiskerRight [y.flip, x.flip]).comp
      ((ofGenerator (coupon A')).whiskerLeft (loopEnds r J))).copy rfl
        (t' := loopRow [] (J.map (highestWeightModule r))) (by
          simp [loopRow_map, Generator.tgt])).comp
    (loopsClosure true (SlicedTangle.id []) (J.map (highestWeightModule r)) c)

/-- Combinations pass to a diagram put below. -/
lemma colourSum_comp_left {m : ℕ} {s t t' : List (TangleEnd (UnrolledWeightModule r))}
    (Ω : Fin m → UnrolledWeightModule r →₀ ℂ) (d : WeightDiagram s t)
    (T : (Fin m → UnrolledWeightModule r) → WeightDiagram t t') :
    colourSum Ω (fun c => d.comp (T c)) = d.eval id couponColour ≫ colourSum Ω T := by
  simp [colourSum, eval_comp, Preadditive.comp_sum]

/-- The half below contracts to the bottom pair of its coupons. -/
theorem colourSum_bottomNetwork {V : UnrolledWeightModule r} (J : List ℂ)
    (B : CouponColour (UnrolledWeightModule r) [] (x :: (V, true) :: (loopEnds r J ++ v)))
    (B' : CouponColour (UnrolledWeightModule r) []
      (dualEnds ((V, true) :: (loopEnds r J ++ v)) ++ [x.flip]))
    (M : WeightDiagram v v)
    (Ω : Fin (J.map (highestWeightModule r)).length → UnrolledWeightModule r →₀ ℂ)
    (K : Fin (J.map (highestWeightModule r)).length → ℂ)
    (hK : ∀ i, (Ω i).sum (fun U z => z • (encircling true
      [((J.map (highestWeightModule r)).get i, true),
        ((J.map (highestWeightModule r)).get i, false)] U :
      WeightDiagram _ _).eval id couponColour) =
        K i • (capCup ((J.map (highestWeightModule r)).get i)).eval id couponColour) :
    colourSum Ω (bottomNetwork J B B' M) ≫
        (((ofGenerator (cap (V, true))).whiskerRight [x.flip]).whiskerLeft [x] :
          WeightDiagram [x, (V, true), (V, false), x.flip] [x, x.flip]).eval id couponColour =
      (∏ i, K i) • (bottomPair (ofGenerator (coupon B)) (ofGenerator (coupon B'))
        (M.whiskerLeft ((V, true) :: loopEnds r J))).eval id couponColour := by
  have h : colourSum Ω (bottomNetwork J B B' M) = (∏ i, K i) •
      (((ofGenerator (coupon B)).comp (((ofGenerator (coupon B')).whiskerLeft
        (x :: (V, true) :: (loopEnds r J ++ v))).copy (List.append_nil _)
          (t' := [x, (V, true)] ++ (loopRow (v ++ dualEnds v) (J.map (highestWeightModule r)) ++
            [(V, false), x.flip])) (by simp [loopRow_map, Generator.tgt, TangleEnd.flip]))).comp
      ((((loopsPairing ((M.whiskerRight (dualEnds v)).comp (nestedMaxima v))
        (J.map (highestWeightModule r))).whiskerRight [(V, false), x.flip]).whiskerLeft
          [x, (V, true)]))).eval id couponColour := by
    refine (colourSum_comp_left Ω _ _).trans ?_
    rw [colourSum_whiskerLeft, colourSum_whiskerRight, colourSum_loopsClosure true _ _ Ω K hK,
      padRight_smul, padLeft_smul, Linear.comp_smul, eval_comp, eval_whiskerLeft, eval_whiskerRight]
    rfl
  refine (congrArg (· ≫ _) h).trans ((Linear.smul_comp _ _ _ _ _ _).trans
    (congrArg _ ((eval_comp _ _ _ _).symm.trans (congrArg _ (SlicedTangle.ext ?_)))))
  simp [bottomPair, nestedMaxima, slices_loopsPairing, SlicedTangle.comp, SlicedTangle.copy,
    SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, ofGenerator, capsWord, capsWord_append,
    Slice.whisker, TangleEnd.flip, Function.comp_def]

/-- The half above contracts to the top pair of its coupons. -/
theorem colourSum_topNetwork {V : UnrolledWeightModule r} (J : List ℂ)
    (A : CouponColour (UnrolledWeightModule r) [x, (V, true)] (loopEnds r J))
    (A' : CouponColour (UnrolledWeightModule r) [(V, false), x.flip] (dualEnds (loopEnds r J)))
    (Ω : Fin (J.map (highestWeightModule r)).length → UnrolledWeightModule r →₀ ℂ)
    (K : Fin (J.map (highestWeightModule r)).length → ℂ)
    (hK : ∀ i, (Ω i).sum (fun U z => z • (encircling true
      [((J.map (highestWeightModule r)).get i, true),
        ((J.map (highestWeightModule r)).get i, false)] U :
      WeightDiagram _ _).eval id couponColour) =
        K i • (capCup ((J.map (highestWeightModule r)).get i)).eval id couponColour) :
    (((ofGenerator (cup (V, true))).whiskerRight [x.flip]).whiskerLeft [x] :
          WeightDiagram [x, x.flip] [x, (V, true), (V, false), x.flip]).eval id couponColour ≫
        colourSum Ω (topNetwork (y := (V, true)) J A A') =
      (∏ i, K i) • (topPair (y := (V, true)) (ofGenerator (coupon A))
        (ofGenerator (coupon A'))).eval id couponColour := by
  have h : colourSum Ω (topNetwork (y := (V, true)) J A A') = (∏ i, K i) •
      (((((ofGenerator (coupon A)).whiskerRight [(V, false), x.flip]).comp
        ((ofGenerator (coupon A')).whiskerLeft (loopEnds r J))).copy rfl
          (t' := loopRow [] (J.map (highestWeightModule r)))
            (by simp [loopRow_map, Generator.tgt])).comp
        (loopsPairing (SlicedTangle.id []) (J.map (highestWeightModule r)))).eval id
          couponColour := by
    refine (colourSum_comp_left Ω _ _).trans ?_
    rw [colourSum_loopsClosure true _ _ Ω K hK, Linear.comp_smul, eval_comp]
    rfl
  refine (congrArg (_ ≫ ·) h).trans ((Linear.comp_smul _ _ _ _ _ _).trans
    (congrArg _ ((eval_comp _ _ _ _).symm.trans (congrArg _ (SlicedTangle.ext ?_)))))
  simp [topPair, nestedMaxima, slices_loopsPairing, SlicedTangle.comp, SlicedTangle.copy,
    SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, ofGenerator, Generator.tgt,
    Slice.whisker, TangleEnd.flip]

set_option maxRecDepth 8000 in
/-- Kirby colours without integral degree round loops of typical colours fuse. -/
lemma exists_fusion_scalars {J : List ℂ} (hJ : ∀ j ∈ J, ∀ n : ℤ, j ≠ n)
    {g : Fin (J.map (highestWeightModule r)).length → ℂ} (hg : ∀ i, ∀ n : ℤ, g i ≠ n) :
    ∃ K : Fin (J.map (highestWeightModule r)).length → ℂ, (∏ i, K i) ≠ 0 ∧
      ∀ i, (kirbyColour r (g i)).sum (fun U z => z • (encircling true
        [((J.map (highestWeightModule r)).get i, true),
          ((J.map (highestWeightModule r)).get i, false)] U :
        WeightDiagram _ _).eval id couponColour) =
          K i • (capCup ((J.map (highestWeightModule r)).get i)).eval id couponColour := by
  have h : ∀ i, ∃ K : ℂ, K ≠ 0 ∧ (kirbyColour r (g i)).sum (fun U z => z • (encircling true
      [((J.map (highestWeightModule r)).get i, true),
        ((J.map (highestWeightModule r)).get i, false)] U :
      WeightDiagram _ _).eval id couponColour) =
        K • (capCup ((J.map (highestWeightModule r)).get i)).eval id couponColour := by
    intro i
    obtain ⟨j, hj, e⟩ := List.mem_map.1 ((J.map (highestWeightModule r)).get_mem i)
    rw [← e]
    exact ⟨_, pairFusionScalar_ne_zero (Or.inl (hJ j hj)),
      sum_kirbyColour_eval_encircling_pair (Or.inl (hJ j hj)) (hg i)⟩
  choose K hK hsum using h
  exact ⟨K, Finset.prod_ne_zero_iff.2 fun i _ => hK i, hsum⟩

set_option maxRecDepth 8000 in
/-- Colours and coupons with a value that is not zero: one grading sphere and one morphism `Q`
for the circle round its strands, and for each shift of the second edge four coupons, so that the
network with `Q` has a value that is not zero for Kirby colours of all degrees without integers. -/
theorem exists_network_value (hr : 3 ≤ r) {P : List (TangleEnd (UnrolledWeightModule r))}
    (hP : ∀ p ∈ P, ¬ IsZero p.1)
    (hP0 : weightDegree (r := r) 0 (endsObject id P)) :
    ∃ (k : ℤ) (Q : CouponColour (UnrolledWeightModule r) (gradingEnds r k) (gradingEnds r k)),
      (∀ α : ℂ, (∀ n : ℤ, α ≠ n) → ∃ c : ℂ, c ≠ 0 ∧
        ((kirbyColour r α).sum fun U z => z • ((encircling true (gradingEnds r k) U).whiskerLeft
          P : WeightDiagram _ _).eval id couponColour) =
            c • (((ofGenerator (coupon Q)).whiskerLeft P : WeightDiagram (P ++ gradingEnds r k)
              (P ++ gradingEnds r k))).eval id couponColour) ∧
      ∀ {a : ℂ}, (∀ t : ℚ, a ≠ t) → ∀ {j₀ j₁ : ℂ} {J J' : List ℂ},
        (∀ j ∈ j₀ :: J, ∀ n : ℤ, j ≠ n) → (∀ j ∈ j₁ :: J', ∀ n : ℤ, j ≠ n) → ∀ s : ℤ, |s| ≤ 1 →
        let V' := highestWeightModule r (-(a + 2 * s))
        let V := highestWeightModule r a
        ∃ (B : CouponColour (UnrolledWeightModule r) [] ((V', true) :: sideEnds r a (j₀ :: J) P k))
          (B' : CouponColour (UnrolledWeightModule r) []
            (dualEnds (sideEnds r a (j₀ :: J) P k) ++ [(V', false)]))
          (A : CouponColour (UnrolledWeightModule r) [(V', true), (V, true)]
            (loopEnds r (j₁ :: J')))
          (A' : CouponColour (UnrolledWeightModule r) [(V, false), (V', false)]
            (dualEnds (loopEnds r (j₁ :: J')))),
          ∀ (β : ℂ) (gb : Fin ((j₀ :: J).map (highestWeightModule r)).length → ℂ)
            (ga : Fin ((j₁ :: J').map (highestWeightModule r)).length → ℂ),
            (∀ n : ℤ, β ≠ n) → (∀ i, ∀ n : ℤ, gb i ≠ n) → (∀ i, ∀ n : ℤ, ga i ≠ n) →
            ∃ w : ℂ, w ≠ 0 ∧ IsExtendedRenormalizedValue
              (fun c => network true V' V
                (bottomNetwork (x := (V', true)) (y := (V, true)) (j₀ :: J) B B'
                  ((ofGenerator (coupon Q)).whiskerLeft P)
                  ((c ∘ Fin.castAdd _) ∘ Fin.castAdd 1))
                ((c ∘ Fin.castAdd _) (Fin.natAdd _ 0))
                (topNetwork (x := (V', true)) (y := (V, true)) (j₁ :: J') A A'
                  (c ∘ Fin.natAdd _)))
              (Fin.append (Fin.append (fun i => kirbyColour r (gb i))
                fun _ : Fin 1 => kirbyColour r β) fun i => kirbyColour r (ga i)) w := by
  obtain ⟨k, Q, hQ, hs⟩ := exists_networkColours hr hP hP0
  refine ⟨k, Q, fun α hα => ?_, fun {a} ha {j₀ j₁ J J'} hJ hJ' s hs1 => ?_⟩
  · obtain ⟨c, hc, h⟩ := hQ α hα
    refine ⟨c, hc, ?_⟩
    rw [← colourSum_one _ (fun d => (encircling true (gradingEnds r k) (d 0)).whiskerLeft P),
      colourSum_whiskerLeft, colourSum_one, eval_whiskerLeft]
    refine (congrArg (padLeft id P) h).trans ((padLeft_smul P c _).trans ?_)
    erw [eval_ofGenerator]
    rfl
  · intro V' V
    obtain ⟨B, B', A, A', hb, hA⟩ := hs ha hJ hJ' s hs1
    refine ⟨B, B', A, A', fun β gb ga hβ hgb hga => ?_⟩
    obtain ⟨Kb, hKb, hfb⟩ := exists_fusion_scalars hJ hgb
    obtain ⟨Ka, hKa, hfa⟩ := exists_fusion_scalars hJ' hga
    have hna : ∀ n : ℤ, -(a + 2 * s) ≠ n := fun n h => by
      refine ne_intCast_of_irrational ha (-n - 2 * s) ?_
      push_cast
      linear_combination -h
    have haT : a ∈ typicalParameters r := Or.inl (ne_intCast_of_irrational ha)
    refine ⟨pairFusionScalar r a * (∏ i, Kb i) * (∏ i, Ka i) * modifiedDim r (-(a + 2 * s)),
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pairFusionScalar_ne_zero haT) hKb) hKa)
        (modifiedDim_ne_zero (Or.inl hna)),
      isExtendedRenormalizedValue_network true (Or.inl hna) V (kirbyColour r β)
        (sum_kirbyColour_eval_encircling_pair haT hβ) _ _ _ _ ?_ ?_⟩
    · exact (colourSum_bottomNetwork (x := (V', true)) (j₀ :: J) B B' _ _ Kb hfb).trans
        (congrArg _ hb)
    · exact (colourSum_topNetwork (x := (V', true)) (j₁ :: J') A A' _ Ka hfa).trans
        (congrArg _ hA)

end Canon.UnrolledWeightModule

end
