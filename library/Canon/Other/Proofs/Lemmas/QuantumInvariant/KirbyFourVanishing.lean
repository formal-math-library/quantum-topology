import Canon.Other.Proofs.Lemmas.Knot.Cable.Projection
import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Link
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Symmetry
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.UnderPairing
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.Invariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.EvenCable
import Canon.Other.Proofs.Lemmas.KnotPolynomial.JonesAtI.Value
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TauSix

/-!
# Unevenly linked cables at a primitive sixteenth root of unity

One parallel of a component links the rest of a cable as often as the component links the
parallels, less its self-writhe. When that is odd the cable is not evenly linked, so its Jones
polynomial vanishes at `t^(1/2) = exp(πi/4)`, and with it its bracket at every primitive
sixteenth root of unity. For an even matrix of odd determinant some parallel
does so as soon as some component has oddly many of them.

## Main results

* `Canon.LinkDiagram.bracketEval_kauffmanBracket_eq_zero`
* `Canon.LinkDiagram.not_isEvenlyLinked_cable`
* `Canon.LinkDiagram.bracketEval_cable_eq_zero`
-/

noncomputable section

open Finset Matrix

namespace Canon.LinkDiagram

variable {D : LinkDiagram}

/-- A marking of the visits that is constant along the components marks the slots. -/
theorem isFlip_visitOfSlot {y : Fin D.numCrossings × Bool → Bool}
    (hy : ∀ v, y (D.nextVisit v) = y v) : D.IsFlip fun x => y (D.visitOfSlot x) := by
  have hout : ∀ w : Fin D.numCrossings × Bool,
      y (D.visitOfSlot (D.edge (w.1, D.outSlot w.1 w.2))) = y w := fun w => by
    rw [D.edge_outSlot w.1 w.2, ← hy w]
    exact congrArg y (D.visitOfSlot_inSlot _ _)
  refine ⟨fun x => congrArg y ?_, fun x => ?_⟩
  · obtain ⟨c, s⟩ := x
    fin_cases s <;>
      simp [UnorientedDiagram.opposite, visitOfSlot]
  · cases hx : D.isOutgoing x
    · have hy' : D.isOutgoing (D.edge x) = true := by rw [isOutgoing_edge, hx]; rfl
      have h := hout (D.visitOfSlot (D.edge x))
      rw [D.outSlot_visitOfSlot hy', D.edge_edge] at h
      exact h.symm
    · have h := hout (D.visitOfSlot x)
      rwa [D.outSlot_visitOfSlot hx] at h

/-- A planar diagram that is not evenly linked has bracket zero at every primitive sixteenth
root of unity. -/
theorem bracketEval_kauffmanBracket_eq_zero (hD : D.IsPlanar) (h : ¬ D.IsEvenlyLinked) {a : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) 16) : bracketEval a D.kauffmanBracket = 0 := by
  obtain ⟨M, L, -, hL⟩ := IsPlanar.exists_represents hD
  set a₀ : ℂˣ := Units.mk0 (Complex.exp (-(Real.pi * Complex.I / 8))) (Complex.exp_ne_zero _)
  have ha₀ : IsPrimitiveRoot (a₀ : ℂ) 16 := by
    have h := (Complex.isPrimitiveRoot_exp 16 (by norm_num)).inv
    rw [← Complex.exp_neg] at h
    rwa [show (a₀ : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I / (16 : ℕ))) from
      congrArg Complex.exp (by push_cast; ring)]
  have hsqrt : a₀ ^ (-2 : ℤ) = sqrtI := Units.ext <| by
    rw [Units.val_zpow_eq_zpow_val]
    show Complex.exp (-(Real.pi * Complex.I / 8)) ^ (-2 : ℤ) =
      Complex.exp (Real.pi * Complex.I / 4)
    rw [← Complex.exp_int_mul]
    push_cast
    ring_nf
  have hne : D.numCrossings ≠ 0 := fun h0 => h fun f _ => by
    have : IsEmpty (Fin D.numCrossings) := by rw [h0]; infer_instance
    simp [flipSum]
  have hsub : ∀ p, LaurentPolynomial.eval₂ (Int.castRingHom ℂ) sqrtI p =
      bracketEval a₀ (jonesToBracketVariable p) := fun p => by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T n m =>
      simp only [bracketEval, map_mul, jonesToBracketVariable_C, jonesToBracketVariable_T,
        LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, ← hsqrt, ← zpow_mul]
  have h0 := hL.eval_I_eq_zero h
  rw [hsub, jonesToBracketVariable_jonesPolynomial, jonesPolynomialA, map_mul] at h0
  have hred : bracketEval a₀ D.reducedKauffmanBracket = 0 :=
    (mul_eq_zero.1 h0).resolve_left <| by
      rw [bracketEval, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
      refine mul_ne_zero ?_ (Units.ne_zero _)
      rcases Int.units_eq_one_or (-3 * D.writhe).negOnePow with e | e <;> rw [e] <;> simp
  refine bracketEval_eq_zero_of_isPrimitiveRoot (by norm_num) ha₀ ha ?_
  rw [← UnorientedDiagram.circleValue_mul_reducedKauffmanBracket (.inl hne), map_mul, hred,
    mul_zero]

/-- The flip sum of a marking of the visits that is constant along the components is twice the
signed number of passages of the marked part under the rest. -/
theorem flipSum_visitOfSlot (hD : D.IsPlanar) {y : Fin D.numCrossings × Bool → Bool}
    (hy : ∀ v, y (D.nextVisit v) = y v) :
    D.flipSum (fun x => y (D.visitOfSlot x)) =
      2 * ∑ c, D.sign c * (((y (c, false)).toNat : ℤ) * (1 - ((y (c, true)).toNat : ℤ))) := by
  classical
  let z : Fin D.numCrossings × Bool → ℤ := fun v => (y v).toNat
  have hz : ∀ v, z (D.nextVisit v) = z v := fun v => by simp only [z, hy]
  have hcomm := sum_sign_mul_comm hD (y := z) (z := fun _ => 1) hz fun _ => rfl
  simp only [mul_one, one_mul] at hcomm
  calc D.flipSum (fun x => y (D.visitOfSlot x))
      = ∑ c, (D.sign c * z (c, false) + D.sign c * z (c, true) -
          2 * (D.sign c * (z (c, false) * z (c, true)))) := by
        refine sum_congr rfl fun c _ => ?_
        have h0 : D.visitOfSlot (c, 0) = (c, false) := by simp [visitOfSlot]
        have h1 : D.visitOfSlot (c, 1) = (c, true) := by simp [visitOfSlot]
        simp only [h0, h1, z]
        cases y (c, false) <;> cases y (c, true) <;> simp
        ring
    _ = 2 * ∑ c, D.sign c * (z (c, false) * (1 - z (c, true))) := by
        simp only [sum_sub_distrib, sum_add_distrib, ← hcomm, ← mul_sum, mul_sub, mul_one]
        ring

variable {j : D.Component → ℕ}

/-- The next visit of a cable is its successor among the parallels. -/
theorem cableVisitAt_nextVisit (w : Fin (D.cable j).numCrossings × Bool) :
    D.cableVisitAt j ((D.cable j).nextVisit w) =
      D.cableSuccessor j (D.cableVisitAt j w) := by
  have hσ : (D.cable j).nextVisit = _ := nextVisit_ofSuccessor _ _ _
  rw [hσ]
  change D.cableVisitEquiv j ((D.cableNumbering j).symm (D.cableNumbering j
    ((D.cableVisitEquiv j).symm (D.cableSuccessor j (D.cableVisitAt j w))).1),
    ((D.cableVisitEquiv j).symm (D.cableSuccessor j (D.cableVisitAt j w))).2) = _
  rw [Equiv.symm_apply_apply]
  exact (D.cableVisitEquiv j).apply_symm_apply _

/-- The visits of the diagram and the parallels at a crossing in the grid of a crossing. -/
theorem cableVisitAt_cableNumbering (c : Fin D.numCrossings) (k : Fin (D.strandCopies j (c, false)))
    (l : Fin (D.strandCopies j (c, true))) :
    D.cableVisitAt j (D.cableNumbering j ⟨c, k, l⟩, false) =
        ⟨(c, false), k, D.crossingOrder c false l⟩ ∧
      D.cableVisitAt j (D.cableNumbering j ⟨c, k, l⟩, true) =
        ⟨(c, true), l, D.crossingOrder c true k⟩ := by
  constructor <;> simp only [cableVisitAt, Equiv.symm_apply_apply] <;> rfl

/-- If a component links the parallels of a cable with another parity than itself, the cable is
not evenly linked. -/
theorem not_isEvenlyLinked_cable (hD : D.IsPlanar) (hj : ∀ x, 0 < j x) {i : D.Component}
    (hodd : Odd ((D.underMatrix *ᵥ fun x => (j x : ℤ)) i - D.underMatrix i i)) :
    ¬ (D.cable j).IsEvenlyLinked := by
  classical
  intro hev
  -- mark the first parallel of `i`
  let y : Fin (D.cable j).numCrossings × Bool → Bool := fun w =>
    decide (D.componentAt (D.cableVisitAt j w).1 = i ∧ ((D.cableVisitAt j w).2.1 : ℕ) = 0)
  have hy : ∀ w, y ((D.cable j).nextVisit w) = y w := fun w => by
    obtain ⟨h1, h2⟩ := componentAt_cableSuccessor j hj (D.cableVisitAt j w)
    simp only [y]
    rw [cableVisitAt_nextVisit]
    simp only [h1, h2]
  let z : Fin (D.cable j).numCrossings × Bool → ℤ := fun w => (y w).toNat
  have hflip := flipSum_visitOfSlot (isPlanar_cable hD hj) hy
  set T : ℤ := ∑ c, (D.cable j).sign c * (z (c, false) * (1 - z (c, true)))
  have hT : T = (D.underMatrix *ᵥ fun x => (j x : ℤ)) i - D.underMatrix i i := by
    calc T = ∑ c, ∑ p : Fin (j (D.componentAt (c, false))) × Fin (j (D.componentAt (c, true))),
          D.sign c * ((if D.componentAt (c, false) = i ∧ (p.1 : ℕ) = 0 then 1 else 0) *
            (1 - if D.componentAt (c, true) = i ∧ (p.2 : ℕ) = 0 then 1 else 0)) := by
          refine sum_cable D j fun c p => ?_
          obtain ⟨k, l⟩ := p
          obtain ⟨h0, h1⟩ := cableVisitAt_cableNumbering (j := j) c k l
          simp only [sign_cable, z, y]
          rw [h0, h1]
          by_cases hA : D.componentAt (c, false) = i ∧ (k : ℕ) = 0 <;>
            by_cases hB : D.componentAt (c, true) = i ∧ (l : ℕ) = 0 <;>
            simp only [hA, hB, decide_false, if_false] <;> simp
      _ = ∑ c, if D.componentAt (c, false) = i then
            D.sign c * ((j (D.componentAt (c, true)) : ℤ) -
              if D.componentAt (c, true) = i then 1 else 0) else 0 := by
          refine sum_congr rfl fun c _ => ?_
          by_cases hl : D.componentAt (c, false) = i
          · rw [if_pos hl, Fintype.sum_prod_type, Fintype.sum_eq_single ⟨0, hj _⟩
              fun k hk => by simp [show (k : ℕ) ≠ 0 from fun e => hk (Fin.ext e)], ← mul_sum]
            simp only [hl, and_self, if_true, one_mul, sum_sub_distrib, sum_const, card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
            congr 2
            by_cases hu : D.componentAt (c, true) = i
            · rw [Fintype.sum_eq_single ⟨0, hj _⟩ fun k hk => by
                have : (k : ℕ) ≠ 0 := fun e => hk (Fin.ext e)
                simp [this]]
              simp [hu]
            · simp [hu]
          · simp [hl]
      _ = _ := by
          simp only [mulVec, dotProduct, underMatrix, sum_mul]
          rw [sum_comm, ← sum_sub_distrib]
          refine sum_congr rfl fun c _ => ?_
          by_cases hl : D.componentAt (c, false) = i
          · rw [Fintype.sum_eq_single (D.componentAt (c, true)) fun x hx => by simp [Ne.symm hx]]
            by_cases hu : D.componentAt (c, true) = i <;> simp [hl, hu, mul_sub]
          · simp [hl]
  obtain ⟨q, hq⟩ := hev _ (isFlip_visitOfSlot hy)
  obtain ⟨v, hv⟩ := hodd
  omega

/-- For an even matrix of odd determinant a cable with oddly many parallels of some component has
bracket zero at every primitive sixteenth root of unity. -/
theorem bracketEval_cable_eq_zero (hD : D.IsPlanar) (hj : ∀ x, 0 < j x)
    (heven : ∀ i, Even (D.underMatrix i i)) (hdet : Odd D.underMatrix.det)
    (hodd : ∃ i, Odd (j i)) {a : ℂˣ} (ha : IsPrimitiveRoot (a : ℂ) 16) :
    bracketEval a (D.cable j).kauffmanBracket = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, Odd ((D.underMatrix *ᵥ fun x => (j x : ℤ)) i) := by
    by_contra h
    obtain ⟨i, hi⟩ := hodd
    have hd : (D.underMatrix.map (Int.castRingHom (ZMod 2))).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast,
        ZMod.intCast_eq_one_iff_odd.2 hdet]
      exact one_ne_zero
    have := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd
      (v := fun x => ((j x : ℤ) : ZMod 2)) (funext fun x => ?_)) i
    · simp only [Int.cast_natCast, Pi.zero_apply] at this
      exact Nat.not_even_iff_odd.2 hi ((ZMod.natCast_eq_zero_iff_even).1 this)
    · have hx := ZMod.intCast_eq_zero_iff_even.2 (Int.not_odd_iff_even.1 fun e => h ⟨x, e⟩)
      rw [Pi.zero_apply, ← hx]
      simp [mulVec, dotProduct]
  exact bracketEval_kauffmanBracket_eq_zero (isPlanar_cable hD hj)
    (not_isEvenlyLinked_cable hD hj (hi.sub_even (heven i))) ha

end Canon.LinkDiagram

end
