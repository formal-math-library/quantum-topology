/-
Tests for the bracket of a parallel with a box.
-/
import Canon.ColoredJones.Braid.Sanity
import Canon.Lemmas.BarNatan.ClosedCurveSearch
import Canon.Lemmas.Diagram.StateTable
import Canon.Lemmas.Links3.VirtualTangle.Wire
import Canon.Published3.LongKnot.CableBracket
import Canon.Published3.LongKnot.CutOpen.Sanity
import Canon.Published3.VirtualTangle.BracketCoeff.Sanity
import Canon.Published3.VirtualTangle.Cable.Sanity
import Canon.TemperleyLieb.JonesWenzl.Sanity
import Canon.TemperleyLieb.MarkovTrace.Sanity

/-!
# Tests for the bracket of a parallel with a box

* For `N = 0` the value is `1`, and for `N = 1` one gets back the Kauffman bracket of the knot
  diagram that was cut open.
* For the straight line and `N = 2` one gets the Markov trace.
* Example: a line with a curl.
* With the Jones–Wenzl idempotent in the box one gets the coloured Jones polynomial: for `N = 2`,
  the straight line and a line with a curl, it is the framed coloured Jones polynomial of the colour
  `3` of the closed braids on one strand and with one crossing.
-/

namespace Published3.LongKnotDiagram.CableBracketSanity

open TemperleyLiebB VirtualTangleDiagram BarNatan

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The value at a diagram is the Kauffman bracket of the closed diagram. -/
theorem cableBracket_basis (K : LongKnotDiagram) (N : ℕ) (E : TemperleyLiebB.Diagram N N) :
    K.cableBracket N A (TL.basis R _ N E) = ∑ s, ((K.cable N).throughBox E).stateWeight (A : R)
      (↑A⁻¹ : R) (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) s :=
  (TL.basis R _ N).constr_basis R _ E

/-- The sum of the weights of all states does not depend on the record of a diagram. -/
theorem sum_stateWeight_eq_of_isIso {k : ℕ} {D D' : VirtualTangleDiagram k} (h : D.IsIso D')
    (u v δ : R) : ∑ s, D.stateWeight u v δ s = ∑ s, D'.stateWeight u v δ s := by
  rw [← BracketCoeffSanity.sum_bracketCoeff, ← BracketCoeffSanity.sum_bracketCoeff]
  exact Finset.sum_congr rfl fun σ _ =>
    (BracketCoeffSanity.bracketCoeff_eq_of_isIso h u v δ σ).symm

/-- A diagram without crossings has one state. -/
theorem sum_stateWeight_of_isEmpty {k : ℕ} (D : VirtualTangleDiagram k)
    (h : IsEmpty (Fin D.numCrossings)) (u v δ : R) {n : ℕ} (hn : ∀ s, (D.resolution s).loops = n) :
    ∑ s, D.stateWeight u v δ s = δ ^ n := by
  rw [Fintype.sum_unique, stateWeight, hn]
  simp

/-- For `N = 0` the value is the bracket `1` of the empty diagram. -/
theorem cableBracket_zero (K : LongKnotDiagram) : K.cableBracket 0 A 1 = 1 := by
  have h1 : (1 : TL R (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) 0) = TL.basis R _ 0 (Diagram.id 0) := rfl
  have h2 : IsEmpty (Fin (K.cable 0).numCrossings) := by
    rw [CableSanity.numCrossings_cable]
    exact Fin.isEmpty
  have h3 : IsEmpty (Fin ((K.cable 0).throughBox (Diagram.id 0)).numCrossings) := by
    have h : (K.cable 0).numCrossings = 0 := CableSanity.numCrossings_cable _ 0
    change IsEmpty (Fin (∑ _ : Fin 1, (K.cable 0).numCrossings))
    rw [h]
    exact Fin.isEmpty
  rw [h1, cableBracket_basis]
  refine (sum_stateWeight_of_isEmpty _ h3 _ _ _ (n := 0) fun s => ?_).trans (pow_zero _)
  have h4 : (K.cable 0).arcs.loops = 0 := (CableSanity.loops_cable _ 0).trans (Nat.zero_mul _)
  refine Nat.add_eq_zero_iff.2 ⟨Nat.add_eq_zero_iff.2 ⟨Nat.add_eq_zero_iff.2
    ⟨Nat.add_eq_zero_iff.2 ⟨rfl, Finset.sum_eq_zero fun _ _ => h4⟩,
      Fintype.card_eq_zero_iff.2 ⟨fun γ => ?_⟩⟩,
    Finset.sum_eq_zero fun c _ => h3.elim c⟩, Fintype.card_eq_zero_iff.2 ⟨fun γ => ?_⟩⟩
  · obtain ⟨((q | ⟨i, p⟩) | ⟨i, (p | y)⟩), -⟩ := Quotient.exists_rep γ.1
    · exact q.elim0
    · exact p.elim0
    · exact p.elim0
    · exact h2.elim y.1
  · obtain ⟨((q | ⟨i, p⟩) | ⟨i, (p | y)⟩), -⟩ := Quotient.exists_rep γ.1
    · exact q.elim0
    · exact h3.elim i
    · exact h3.elim i
    · exact h3.elim i

/-- For `N = 1` and the Jones–Wenzl idempotent in the box, which is a vertical strand, the value is
the Kauffman bracket of the knot diagram that was cut open. -/
theorem cableBracket_cutOpen (D : AbstractLinkDiagram) (h : D.IsKnotDiagram)
    (d : Fin D.numCrossings × ZMod 4) : (D.cutOpen h d).cableBracket 1 A (jonesWenzl R _ 1) =
      ∑ s, (Sanity.closedEquiv.symm D).stateWeight (A : R) (↑A⁻¹ : R)
        (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) s := by
  have h1 : jonesWenzl R (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) 1 = TL.basis R _ 1 (Diagram.id 1) := rfl
  have h2 : outerArcs (k := 2 * 1) (fun q => boxEnd 1 ((Diagram.id 1).1 ((boxEnd 1).symm q)))
      (by decide) (by decide) = AbstractLinkDiagram.CutOpenSanity.closeUp := by
    refine ArcDiagram.eq_of_pair_eq ?_ rfl
    rintro (q | ⟨i, q⟩)
    · exact q.elim0
    · fin_cases q <;> rfl
  rw [h1, cableBracket_basis]
  refine (sum_stateWeight_eq_of_isIso (IsIso.wire _ fun _ => CableSanity.isIso_cable_one _)
    _ _ _).trans (sum_stateWeight_eq_of_isIso ?_ _ _ _)
  refine Eq.mpr ?_ (AbstractLinkDiagram.CutOpenSanity.isIso_closeUp D h d)
  rw [← h2]

/-- For the straight line and `N = 2` the value is the Markov trace. -/
theorem cableBracket_trivial :
    trivial.cableBracket 2 A = markovTrace R (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) 2 := by
  have h1 : ∀ (E : Diagram 2 2) (s : _ → Bool),
      (resolution ((trivial.cable 2).throughBox E) s).loops = E.closureLoops := by
    decide +kernel
  refine (TL.basis R _ 2).ext fun E => ?_
  rw [cableBracket_basis, TraceSanity.markovTrace_basis]
  exact sum_stateWeight_of_isEmpty _ (inferInstanceAs (IsEmpty (Fin 0))) _ _ _ (h1 E)

/-- A line with a curl. -/
def curl (o : Bool) : LongKnotDiagram where
  numCrossings := 1
  arcs := TangleDiagram.tableArcs 2 1 ![2, 5, 0, 4, 3, 1] (by decide) (by decide)
  oddOver _ := o
  skeleton_loops := by
    revert o
    decide +kernel

/-- A curl multiplies the value by `-A ^ 3` or by its inverse, as the crossing is. -/
theorem cableBracket_curl (o : Bool) : (curl o).cableBracket 1 A 1 =
    -(if o then (↑A⁻¹ : R) else A) ^ 3 * (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) := by
  have h1 : (1 : TL R (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) 1) = TL.basis R _ 1 (Diagram.id 1) := rfl
  let D : VirtualTangleDiagram 0 :=
    throughBox (N := 1) (curl o).toVirtualTangleDiagram (Diagram.id 1)
  have h2 : ∀ o b : Bool, (resolution (throughBox (N := 1) (curl o).toVirtualTangleDiagram
      (Diagram.id 1)) fun _ => b).loops = if o = b then 2 else 1 := by
    decide +kernel
  have h3 (f : (Fin 1 → Bool) → R) : ∑ s, f s = f (fun _ => false) + f fun _ => true := by
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
    rfl
  have h4 (b : Bool) : D.stateWeight (A : R) (↑A⁻¹ : R) (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2)
      (fun _ => b) = (if b then (↑A⁻¹ : R) else A) *
        (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ (if o = b then 2 else 1) := by
    have h : D.numCrossings = 1 := rfl
    rw [← h2 o b]
    cases b <;> simp [stateWeight, h] <;> rfl
  have hA : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
  rw [h1, cableBracket_basis]
  refine (sum_stateWeight_eq_of_isIso (IsIso.wire _ fun _ => CableSanity.isIso_cable_one _)
    _ _ _).trans ((h3 (D.stateWeight _ _ _)).trans ?_)
  refine (congrArg₂ (· + ·) (h4 false) (h4 true)).trans ?_
  cases o
  · simp only [Bool.false_eq_true, if_true, if_false, pow_one]
    linear_combination ((↑A⁻¹ : R) ^ 3 + (A : R) ^ 2 * ↑A⁻¹) * hA
  · simp only [Bool.true_eq_false, Bool.false_eq_true, if_true, if_false, pow_one]
    linear_combination ((A : R) * (↑A⁻¹ : R) ^ 2 + (A : R) ^ 3) * hA

/-! ### The coloured Jones polynomial -/

/-- The quantum integer `[3]`. -/
theorem qInt_three : (QuantumGroup.qInt ColoredJones.v 3 : LaurentPolynomial ℤ) =
    LaurentPolynomial.T 4 + 1 + LaurentPolynomial.T (-4) := by
  have h := QuantumGroup.qInt_natCast ColoredJones.v 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  refine h.trans ?_
  change LaurentPolynomial.T 2 ^ 2 + 1 + LaurentPolynomial.T (-2) ^ 2 = _
  rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]
  norm_num

/-- **The coloured Jones polynomial of the unknot**: for the straight line, `N = 2` and the
Jones–Wenzl idempotent in the box, the value is the coloured Jones polynomial of the colour `3` of
the closed braid without crossings. -/
theorem cableBracket_jonesWenzl_trivial {K : Type*} [Field K] (A : Kˣ)
    (hA : -(A : K) ^ 2 - (↑A⁻¹ : K) ^ 2 ≠ 0) : trivial.cableBracket 2 A (jonesWenzl K _ 2) =
      LaurentPolynomial.eval₂ (Int.castRingHom K) A (ColoredJones.framed 3 1 []) := by
  have hA0 : (A : K) ≠ 0 := A.ne_zero
  rw [cableBracket_trivial, TraceSanity.markovTrace_jonesWenzl_two (isUnit_iff_ne_zero.2 hA),
    ColoredJones.framed_unknot, Nat.cast_ofNat, qInt_three]
  simp [LaurentPolynomial.eval₂_T]
  field_simp
  ring

/-- The arcs of the `2`-parallel of a curl that is closed up through a box.  The box holds two
vertical strands for `b = false`, and a cup and a cap for `b = true`. -/
def closedEdge (b : Bool) (d : Fin 4 × ZMod 4) : Fin 4 × ZMod 4 :=
  finProdFinEquiv.symm ((bif b then ![8, 11, 4, 7, 2, 15, 9, 3, 0, 6, 12, 1, 10, 14, 13, 5] else
    ![3, 11, 4, 0, 2, 15, 9, 8, 7, 6, 12, 1, 10, 14, 13, 5] : Fin (4 * 4) → Fin (4 * 4))
      (finProdFinEquiv (m := 4) (n := 4) d))

/-- The code of the `2`-parallel of a curl that is closed up through a box. -/
def closedCurl (b o : Bool) : Diagram.PD where
  numCrossings := 4
  edge := closedEdge b
  edge_edge := by decide +revert
  edge_ne := by decide +revert
  isOver := Diagram.PD.overOfOdd fun _ => o
  isOver_rot := Diagram.PD.overOfOdd_rot _
  loops := 0
  planar := ⟨by decide +kernel +revert⟩

/-- The two diagrams in a box with two strands. -/
def box (b : Bool) : TemperleyLiebB.Diagram 2 2 :=
  bif b then Diagram.cupCap 0 Nat.one_lt_two else Diagram.id 2

/-- The `2`-parallel of a curl, closed up through a box, has this code. -/
theorem isIso_closedCurl (b o : Bool) :
    (((curl o).cable 2).throughBox (box b)).IsIso ⟨(closedCurl b o).numCrossings,
      ArcDiagram.ofPD (closedCurl b o), (closedCurl b o).oddOver⟩ := by
  have h1 : ∀ b : Bool, ∀ x : Fin (0 + 4 * 4), TangleDiagram.pointEquiv 0 4
      ((((curl false).cable 2).throughBox (box b)).arcs.pair
        ((TangleDiagram.pointEquiv 0 4).symm x)) =
      TangleDiagram.pointEquiv 0 4 ((ArcDiagram.ofPD (closedCurl b false)).pair
        ((TangleDiagram.pointEquiv 0 4).symm x)) := by
    decide +kernel
  have h2 (b : Bool) : Fintype.card (ArcDiagram.SubstLoop (outerArcs (k := 2 * 2)
      (fun q => boxEnd 2 ((box b).1 ((boxEnd 2).symm q)))
      (fun q => by rw [Equiv.symm_apply_apply, (box b).2.1, Equiv.apply_symm_apply])
      fun q h => (box b).2.2.1 _ ((boxEnd 2).eq_symm_apply.2 h))
        fun _ => ((curl false).cable 2).arcs) = 0 := by
    refine ClosedCurve.card_eq_zero_of_walk _ _ 4 ?_
    cases b <;> decide +kernel
  have h3 (x : ArcEnd (Fin 4) (fun _ => 4) 0) :
      TangleDiagram.relabel (Equiv.refl (Fin 4)) (fun _ => 0) x = x := by
    obtain q | ⟨c, i⟩ := x
    · exact q.elim0
    · exact congrArg (fun j => (Sum.inr ⟨c, j⟩ : ArcEnd (Fin 4) (fun _ => 4) 0)) (add_zero i)
  have h4 : ((curl o).cable 2).arcs.loops = 0 := CableSanity.loops_cable _ 2
  refine ⟨congrArg₂ (fun m n => 0 + m + n) ((Fin.sum_univ_one fun _ => _).trans h4) (h2 b),
    Equiv.refl (Fin 4), fun _ => 0, fun x => ?_, by cases b <;> cases o <;> decide⟩
  obtain ⟨y, rfl⟩ := (TangleDiagram.pointEquiv 0 4).symm.surjective x
  exact (congrArg _ (h3 _)).trans
    (((TangleDiagram.pointEquiv 0 4).injective (h1 b y)).symm.trans (h3 _).symm)

/-- The Kauffman bracket of the closed diagram. -/
theorem bracketAt_closedCurl {K : Type*} [Field K] (A : Kˣ) (b o : Bool) :
    LinkPoly.bracketAt A (closedCurl b o) = if b then -(A : K) ^ 2 - (↑A⁻¹ : K) ^ 2 else
      (if o then (↑A⁻¹ : K) else A) ^ 12 + (if o then (↑A⁻¹ : K) else A) ^ 8 +
        (if o then (↑A⁻¹ : K) else A) ^ 4 + 1 := by
  have h1 : (closedCurl b o).bracketCoeffs =
      if b then [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0] else
        if o then [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else
          [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] := by
    decide +kernel +revert
  have hA : (A : K) ≠ 0 := A.ne_zero
  refine ((closedCurl b o).sum_bracket_eq (by decide : 4 < 64) A).trans ?_
  rw [h1, Units.val_inv_eq_inv_val]
  cases b <;> cases o <;> simp [Diagram.StateTable.evalList, closedCurl] <;> field_simp <;> ring

/-- **The coloured Jones polynomial of a diagram with a crossing**: for a line with a curl, `N = 2`
and the Jones–Wenzl idempotent in the box, the value is the framed coloured Jones polynomial of the
colour `3` of the closed braid with one crossing. -/
theorem cableBracket_jonesWenzl_curl {K : Type*} [Field K] (A : Kˣ)
    (hA : -(A : K) ^ 2 - (↑A⁻¹ : K) ^ 2 ≠ 0) (o : Bool) :
    (curl o).cableBracket 2 A (jonesWenzl K _ 2) =
      LaurentPolynomial.eval₂ (Int.castRingHom K) A (ColoredJones.framed 3 2 [(0, o)]) := by
  have hA0 : (A : K) ≠ 0 := A.ne_zero
  have h1 (b : Bool) : (curl o).cableBracket 2 A (TL.basis K _ 2 (box b)) =
      LinkPoly.bracketAt A (closedCurl b o) := by
    rw [cableBracket_basis, ← StateWeightSanity.sum_stateWeight_ofPD]
    exact sum_stateWeight_eq_of_isIso (isIso_closedCurl b o) _ _ _
  have h2 : (1 : TL K (-(A : K) ^ 2 - (↑A⁻¹ : K) ^ 2) 2) = TL.basis K _ 2 (box false) := rfl
  have h3 : TL.gen K (-(A : K) ^ 2 - (↑A⁻¹ : K) ^ 2) 0 (Nat.lt_succ_self 1) =
      TL.basis K _ 2 (box true) := rfl
  have h4 := ColoredJones.framed_kink 3 (by norm_num)
  rw [Nat.cast_ofNat, qInt_three] at h4
  rw [JonesWenzlSanity.jonesWenzl_two, map_sub, map_smul, h2, h3, h1, h1, bracketAt_closedCurl,
    bracketAt_closedCurl, if_pos rfl, if_neg Bool.false_ne_true, Ring.inverse_eq_inv',
    smul_eq_mul, inv_mul_cancel₀ hA, Units.val_inv_eq_inv_val]
  cases o
  · rw [h4.2]
    simp [LaurentPolynomial.eval₂_T]
    field_simp
  · rw [h4.1]
    simp [LaurentPolynomial.eval₂_T]
    field_simp
    ring

end Published3.LongKnotDiagram.CableBracketSanity
