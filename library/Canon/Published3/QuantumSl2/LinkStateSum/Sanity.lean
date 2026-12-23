/-
Tests for the state sums of links coloured by modules of quantum `sl₂`.
-/
import Canon.Published3.QuantumSl2.LinkStateSum
import Canon.Published3.ColoredJones.DownwardStateSum.Sanity
import Canon.Published3.QuantumSl2.BracketRMatrix.Sanity
import Canon.Published3.QuantumSl2.Irreducible
import Canon.Published3.StateSum.VertexModel.Sanity
import Canon.QuantumSl2.RMatrix.Sanity
import Canon.Lemmas.Links3.StateSum.VertexModel
import Canon.Lemmas.QuantumSl2.Fundamental

/-!
# Tests for the state sums of links coloured by modules of quantum `sl₂`

* Values: curls in all their drawings, the Hopf link, circles without crossings, and the trivial
  module.
* `stateSum_one`: for the fundamental module the state sum is the coloured Jones polynomial of
  colour `1`, for every downward diagram.
* `linkStateWeight_reverse`: the fundamental module does not see the direction of the strands.
-/

namespace Published3.QuantumSl2.LinkStateSumSanity

open Diagram Diagram.Example _root_.QuantumSl2 WeightModuleB

universe u

variable {k : Type u} [Field k] {s : kˣ} {D : PD}

/-- The inverse braiding of the fundamental module, in the entries of the R-matrix of the Kauffman
bracket. -/
theorem braidingInvMatrix_stdModule (s : kˣ) :
    braidingInvMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2)) = (bracketRMatrix s)⁻¹.1 := by
  let B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
    braidingInvMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2))
  have h : B * (bracketRMatrix s).1 = 1 := by
    rw [BracketRMatrixSanity.eq_braidingMatrix]
    exact braidingInvMatrix_mul_braidingMatrix _ _
  exact Units.eq_inv_of_mul_eq_one_right h

/-- The weight of a crossing of strands coloured by the fundamental module is an entry of the
R-matrix of the Kauffman bracket or of its inverse. -/
theorem crossingEntry_std (o : D.Orientation) (c : D.Crossing) (ℓ : ZMod 4 → Fin 2) :
    crossingEntry o (fun _ => stdModule (s ^ 2)) c ℓ =
      (if D.sign o c = 1 then bracketRMatrix s else (bracketRMatrix s)⁻¹).1
        (ℓ (lowerLeft o c + 1 + 2), ℓ (lowerLeft o c + 2))
        (ℓ (lowerLeft o c), ℓ (lowerLeft o c + 1)) := by
  split_ifs with hs
  · rw [BracketRMatrixSanity.eq_braidingMatrix]
    exact congrFun₂ (if_pos (decide_eq_true hs)) _ _
  · rw [← braidingInvMatrix_stdModule]
    exact congrFun₂ (if_neg (ne_true_of_eq_false (decide_eq_false hs))) _ _

/-- When all strands are reversed, the signs of the crossings do not change, and the lower left end
of a crossing becomes the upper right one. -/
theorem sign_reverse (o : D.Orientation) (c : D.Crossing) {o' : D.Orientation}
    (h : ∀ d, o'.out d = !o.out d) :
    D.sign o' c = D.sign o c ∧ lowerLeft o' c = lowerLeft o c + 2 := by
  cases h0 : o.out (c, 0) <;> cases h1 : o.out (c, 1) <;>
    simp [PD.sign, lowerLeft, h, h0, h1] <;> decide

/-- The state sum of a downward diagram all of whose components carry the fundamental module, with
numbered edges: the edge number `j` is `E j` and makes `t j` turns, and the edges with the numbers
`e c 0`, `e c 1`, `e c 2`, `e c 3` end at the lower left, the lower right, the upper right and the
upper left of the crossing `c`. -/
theorem linkStateSum_std (s : kˣ) (o : D.Orientation) {t h1 h2} {m : ℕ} {E : Fin m → D.Edge}
    (hE : Function.Bijective E) {t' : Fin m → ℤ}
    (ht : ∀ j, DownwardDiagram.edgeTurns ⟨D, o, t, h1, h2⟩ (E j) = t' j)
    (e : D.Crossing → Fin 4 → Fin m)
    (he : ∀ c, E (e c 0) = D.edgeOf (c, lowerLeft o c + 2) ∧
      E (e c 1) = D.edgeOf (c, lowerLeft o c + 2 + 1) ∧
      E (e c 2) = D.edgeOf (c, lowerLeft o c + 2 + 2) ∧
      E (e c 3) = D.edgeOf (c, lowerLeft o c + 2 + 1 + 2)) :
    linkStateSum ⟨D, o, t, h1, h2⟩ (fun _ => stdModule (s ^ 2)) = ∑ g : Fin m → Fin 2,
      (∏ c, (if D.sign o c = 1 then bracketRMatrix s else (bracketRMatrix s)⁻¹).1
          (g (e c 3), g (e c 2)) (g (e c 0), g (e c 1))) *
        ∏ j, (((s ^ 2) ^ (t' j * (![1, -1] : Fin 2 → ℤ) (g j)) : kˣ) : k) := by
  have hr : ∀ d, E ((Equiv.ofBijective E hE).symm (D.edgeOf d)) = D.edgeOf d :=
    fun d => (Equiv.ofBijective E hE).apply_symm_apply _
  refine (VertexModel.stateSum_numbering (S := Fin 2) D hE hr _ _).trans ?_
  refine Finset.sum_congr rfl fun g _ => congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => ?_)
    (Finset.prod_congr rfl fun j _ => by rw [← ht j]; rfl)
  have h : ∀ i j, E j = D.edgeOf (c, i) → (Equiv.ofBijective E hE).symm (D.edgeOf (c, i)) = j :=
    fun i j hj => (Equiv.symm_apply_eq _).2 hj.symm
  rw [← h _ _ (he c).1, ← h _ _ (he c).2.1, ← h _ _ (he c).2.2.1, ← h _ _ (he c).2.2.2]
  have hu := sign_reverse o c (o' := DownwardDiagram.upward ⟨D, o, t, h1, h2⟩) fun _ => rfl
  rw [← hu.1, ← hu.2]
  exact crossingEntry_std (DownwardDiagram.upward ⟨D, o, t, h1, h2⟩) c _

/-- The three drawings of a circle with one positive crossing as a downward diagram, one for each
region of the diagram that can be the unbounded one. -/
def kinkDrawing (i : Fin 3) : DownwardDiagram where
  toPD := kink
  orientation := kinkOrientation
  turns d := ![![1, -1, 1, -1], ![1, -1, -1, 1], ![-1, 1, 1, -1]] i d.2
  turns_edge := by decide +revert
  regionTurns_eq := by decide +revert

/-- The value of a positive curl, coloured by the fundamental module, is that of the circle times
`s³`, however it is drawn. -/
theorem linkStateSum_kink (s : kˣ) (i : Fin 3) :
    linkStateSum (kinkDrawing i) (fun _ => stdModule (s ^ 2)) =
      (s : k) ^ 3 * ((s : k) ^ 2 + ((s⁻¹ : kˣ) : k) ^ 2) := by
  have hE : Function.Bijective ![kink.edgeOf ((0 : Fin 1), 0), kink.edgeOf ((0 : Fin 1), 2)] := by
    decide
  have hs : kink.sign kinkOrientation (0 : Fin 1) = 1 := by decide
  have hp : ∀ f : kink.Crossing → k, ∏ c, f c = f (0 : Fin 1) := fun f => Fin.prod_univ_one f
  refine (linkStateSum_std s kinkOrientation hE (t' := ![![-1, 1], ![-1, -1], ![1, 1]] i)
    (by decide +revert) (fun _ => ![0, 1, 1, 0]) (by decide)).trans ?_
  simp only [hp, hs, VertexModel.sum_two, Fin.prod_univ_two, Fin.sum_univ_two]
  fin_cases i <;> simp [BracketRMatrixSanity.val_apply] <;> field_simp <;> ring

/-- The value of a negative curl is that of the circle times `s⁻³`. -/
theorem linkStateSum_kinkNeg (s : kˣ) :
    linkStateSum DownwardStateSumSanity.kinkNeg (fun _ => stdModule (s ^ 2)) =
      ((s⁻¹ : kˣ) : k) ^ 3 * ((s : k) ^ 2 + ((s⁻¹ : kˣ) : k) ^ 2) := by
  have hE : Function.Bijective
      ![kinkNeg.edgeOf ((0 : Fin 1), 0), kinkNeg.edgeOf ((0 : Fin 1), 2)] := by decide
  have hs : kinkNeg.sign kinkNegOrientation (0 : Fin 1) = -1 := by decide
  have hp : ∀ f : kinkNeg.Crossing → k, ∏ c, f c = f (0 : Fin 1) := fun f => Fin.prod_univ_one f
  refine (linkStateSum_std s kinkNegOrientation hE (t' := ![-1, 1]) (by decide)
    (fun _ => ![0, 1, 1, 0]) (by decide)).trans ?_
  simp only [hp, hs, VertexModel.sum_two, Fin.prod_univ_two, Fin.sum_univ_two]
  simp [bracketRMatrix, finProdFinEquiv]
  field_simp
  ring

/-- The Hopf link with positive crossings as a closed braid with two strands. -/
def hopfDrawing : DownwardDiagram where
  toPD := hopf
  orientation := hopfOrientation
  turns d := ![![-1, 0, 0, -1], ![1, 0, 0, 1]] d.1 d.2
  turns_edge := by decide
  regionTurns_eq := by decide

/-- The positive Hopf link with both components coloured by the fundamental module has the value
`[4] = q³ + q + q⁻¹ + q⁻³`. -/
theorem linkStateSum_hopf (s : kˣ) :
    linkStateSum hopfDrawing (fun _ => stdModule (s ^ 2)) =
      (s : k) ^ 6 + (s : k) ^ 2 + ((s⁻¹ : kˣ) : k) ^ 2 + ((s⁻¹ : kˣ) : k) ^ 6 := by
  have hE : Function.Bijective ![hopf.edgeOf ((0 : Fin 2), 0), hopf.edgeOf ((0 : Fin 2), 1),
    hopf.edgeOf ((0 : Fin 2), 2), hopf.edgeOf ((0 : Fin 2), 3)] := by decide
  have hs : ∀ c, hopf.sign hopfOrientation c = 1 := by decide
  have hp : ∀ f : hopf.Crossing → k, ∏ c, f c = f (0 : Fin 2) * f (1 : Fin 2) :=
    fun f => Fin.prod_univ_two f
  refine (linkStateSum_std s hopfOrientation hE (t' := ![1, 0, 0, 1]) (by decide)
    ![![1, 2, 3, 0], ![0, 3, 2, 1]] (by decide)).trans ?_
  simp only [hp, hs, VertexModel.sum_four, Fin.prod_univ_four, Fin.sum_univ_two]
  simp [BracketRMatrixSanity.val_apply]
  field_simp
  ring

/-- The Hopf link with negative crossings has the same value. -/
theorem linkStateSum_hopfNeg (s : kˣ) :
    linkStateSum DownwardStateSumSanity.hopfNeg (fun _ => stdModule (s ^ 2)) =
      (s : k) ^ 6 + (s : k) ^ 2 + ((s⁻¹ : kˣ) : k) ^ 2 + ((s⁻¹ : kˣ) : k) ^ 6 := by
  have hE : Function.Bijective ![hopf.edgeOf ((0 : Fin 2), 0), hopf.edgeOf ((0 : Fin 2), 1),
    hopf.edgeOf ((0 : Fin 2), 2), hopf.edgeOf ((0 : Fin 2), 3)] := by decide
  have hs : ∀ c, hopf.sign hopfOrientationNeg c = -1 := by decide
  have hp : ∀ f : hopf.Crossing → k, ∏ c, f c = f (0 : Fin 2) * f (1 : Fin 2) :=
    fun f => Fin.prod_univ_two f
  refine (linkStateSum_std s hopfOrientationNeg hE (t' := ![1, 1, 0, 0]) (by decide)
    ![![2, 3, 0, 1], ![1, 0, 3, 2]] (by decide)).trans ?_
  simp only [hp, hs, VertexModel.sum_four, Fin.prod_univ_four, Fin.sum_univ_two]
  simp [bracketRMatrix, finProdFinEquiv]
  field_simp
  ring

/-- The elements `K` and `K⁻¹` have the same trace on every module. -/
theorem sum_zpow_neg_wt {q : kˣ} (V : WeightModuleB q) :
    ∑ a, ((q ^ (-V.wt a) : kˣ) : k) = ∑ a, ((q ^ V.wt a : kˣ) : k) := by
  have h := congrArg (((q : k) - ((q⁻¹ : kˣ) : k)) * Matrix.trace ·) V.comm
  simp only [Matrix.trace_sub, Matrix.trace_mul_comm V.F, sub_self, mul_zero,
    Matrix.trace_diagonal, Finset.mul_sum, QuantumGroup.sub_inv_mul_qInt,
    Finset.sum_sub_distrib] at h
  exact (sub_eq_zero.1 h.symm).symm

/-- `m` circles without crossings. -/
def unlinkDrawing (m : ℕ) (dir : Fin m → Bool) : DownwardDiagram where
  toPD := unlink m
  orientation := unlinkOrientation m dir
  turns d := d.1.elim0
  turns_edge d := d.1.elim0
  regionTurns_eq d := d.1.elim0

/-- Each circle without crossings contributes the trace of `K`, whichever way it turns. -/
theorem linkStateSum_unlink (s : kˣ) (V : WeightModuleB (s ^ 2)) (m : ℕ) (dir : Fin m → Bool) :
    linkStateSum (unlinkDrawing m dir) (fun _ => V) =
      (∑ a, (((s ^ 2) ^ V.wt a : kˣ) : k)) ^ m := by
  have h : linkStateSum (unlinkDrawing m dir) (fun _ => V) = ∏ e : (unlink m).Edge,
      ∑ a, (((s ^ 2) ^ ((unlinkDrawing m dir).edgeTurns e * V.wt a) : kˣ) : k) := by
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun ℓ _ => one_mul _
  have h1 : ∀ e : (unlink m).Edge,
      ∑ a, (((s ^ 2) ^ ((unlinkDrawing m dir).edgeTurns e * V.wt a) : kˣ) : k) =
        ∑ a, (((s ^ 2) ^ V.wt a : kˣ) : k) := by
    rintro (q | i)
    · exact q.inductionOn fun d => d.1.elim0
    · change ∑ a, (((s ^ 2) ^ ((if dir i then 1 else -1) * V.wt a) : kˣ) : k) = _
      split_ifs
      · simp only [one_mul]
      · simp only [neg_one_mul, sum_zpow_neg_wt]
  rw [h, Finset.prod_congr rfl fun e _ => h1 e, Finset.prod_const, Finset.card_univ,
    PD.CircleSanity.card_edge]
  exact congrArg _ (Nat.zero_add m)

/-- A circle coloured by the irreducible module of dimension `n + 1` has the value
`[n + 1] = qⁿ + qⁿ⁻² + ⋯ + q⁻ⁿ`. -/
theorem linkStateSum_circle (s : kˣ) (n : ℕ) (dir : Fin 1 → Bool) :
    linkStateSum (unlinkDrawing 1 dir) (fun _ => irreducibleModule (s ^ 2) n) =
      QuantumGroup.qInt (s ^ 2) (n + 1) := by
  rw [linkStateSum_unlink, pow_one, ← qTrace_id_weylModule, qTrace, id_val, Matrix.one_mul,
    WeightModuleB.K, Matrix.trace_diagonal]

/-- The diagram with all strands reversed, which runs downwards after half a turn. -/
def reverse (X : DownwardDiagram) : DownwardDiagram where
  toPD := X.toPD
  orientation := X.upward
  turns := X.turns
  turns_edge := X.turns_edge
  regionTurns_eq d := by
    have h : regionTurns X.toPD X.upward X.turns d = regionTurns X.toPD X.orientation X.turns d :=
      Finset.sum_congr rfl fun e _ => by simp [DownwardDiagram.upward]
    rw [h]
    exact X.regionTurns_eq d

/-- The weight of a labelling by basis vectors of the fundamental module does not change when all
strands are reversed and the two basis vectors are exchanged. -/
theorem linkStateWeight_reverse (s : kˣ) (X : DownwardDiagram) (ℓ : X.toPD.Edge → Fin 2) :
    linkStateWeight (reverse X) (fun _ => stdModule (s ^ 2)) (fun e => (ℓ e).rev) =
      linkStateWeight X (fun _ => stdModule (s ^ 2)) ℓ := by
  have hR : ∀ a b c d : Fin 2, (bracketRMatrix s).1 (b.rev, a.rev) (d.rev, c.rev) =
      (bracketRMatrix s).1 (c, d) (a, b) := by
    intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [BracketRMatrixSanity.val_apply]
  have hR' : ∀ a b c d : Fin 2, (bracketRMatrix s)⁻¹.1 (b.rev, a.rev) (d.rev, c.rev) =
      (bracketRMatrix s)⁻¹.1 (c, d) (a, b) := by
    intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [bracketRMatrix, finProdFinEquiv]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => ?_)
    (Finset.prod_congr rfl fun e _ => ?_)
  · let o : X.toPD.Orientation := (reverse X).upward
    refine (crossingEntry_std o c fun i => (ℓ (X.toPD.edgeOf (c, i))).rev).trans
      (Eq.trans ?_ (crossingEntry_std X.upward c _).symm)
    have h := sign_reverse X.upward c (o' := o) fun _ => rfl
    rw [h.1, h.2]
    have h4 : ∀ i : ZMod 4, i + 2 + 1 + 2 = i + 1 ∧ i + 2 + 2 = i ∧ i + 2 + 1 = i + 1 + 2 := by
      decide
    rw [(h4 _).1, (h4 _).2.1, (h4 _).2.2]
    split_ifs
    · exact hR _ _ _ _
    · exact hR' _ _ _ _
  · have hw : ∀ a : Fin 2, (![1, -1] : Fin 2 → ℤ) a.rev = -(![1, -1] : Fin 2 → ℤ) a := by decide
    have ht : (reverse X).edgeTurns e = -X.edgeTurns e := by
      rcases e with q | i
      · induction q using Quotient.inductionOn with | _ d
        change (if (!X.orientation.out d) = true then X.turns d else -X.turns d) =
          -(if X.orientation.out d = true then X.turns d else -X.turns d)
        cases X.orientation.out d <;> simp
      · change (if (!X.orientation.loopDir i) = true then (1 : ℤ) else -1) =
          -(if X.orientation.loopDir i = true then 1 else -1)
        cases X.orientation.loopDir i <;> simp
    change (((s ^ 2) ^ ((reverse X).edgeTurns e * (![1, -1] : Fin 2 → ℤ) (ℓ e).rev) : kˣ) : k) = _
    rw [hw, ht, neg_mul_neg]
    rfl

/-- Coloured by the trivial module, every link has the value one. -/
theorem linkStateSum_unit (s : kˣ) (X : DownwardDiagram) :
    linkStateSum X (fun _ => (unit : WeightModuleB (s ^ 2))) = 1 := by
  have h1 : ∀ b, colouredCrossing b (unit : WeightModuleB (s ^ 2)) unit ((), ()) ((), ()) = 1 := by
    intro b
    cases b <;> simp only [colouredCrossing, braidingMatrix, braidingInvMatrix,
      RMatrix.Sanity.rMatrix_unit_left, inv_one] <;> exact Matrix.one_apply_eq _
  have h : ∀ ℓ : X.toPD.Edge → Unit,
      linkStateWeight X (fun _ => (unit : WeightModuleB (s ^ 2))) ℓ = 1 := by
    intro ℓ
    refine (congrArg₂ (· * ·) (Finset.prod_eq_one fun c _ => ?_)
      (Finset.prod_eq_one fun e _ => ?_)).trans (one_mul 1)
    · exact h1 _
    · change (((s ^ 2) ^ (X.edgeTurns e * 0) : kˣ) : k) = 1
      rw [mul_zero, zpow_zero, Units.val_one]
  exact (Finset.sum_congr rfl fun ℓ _ => h ℓ).trans (by simp)

/-- The weights of a crossing in the state sum of the coloured Jones polynomial of colour `1` are
the entries of the R-matrix on the fundamental module, up to the factor of the framing. -/
theorem crossingWeight_one (s : kˣ) (a b c d : Fin 2) :
    ColouredJones.crossingWeight (s ^ 2)⁻¹ 1 true a b c d =
        ((s ^ (-3 : ℤ) : kˣ) : k) * (bracketRMatrix s).1 (c, d) (a, b) ∧
      ColouredJones.crossingWeight (s ^ 2)⁻¹ 1 false a b c d =
        ((s ^ (3 : ℤ) : kˣ) : k) * (bracketRMatrix s)⁻¹.1 (c, d) (a, b) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [ColouredJones.crossingWeight, bracketRMatrix, finProdFinEquiv, qPochhammerSelf, qBinomial,
      qBinomialNat] <;>
    first | (constructor <;> field_simp) | (field_simp <;> ring)

variable (X : DownwardDiagram) (ℓ : X.toPD.Edge → Fin 2)

/-- The label of an arc is that of the edge on which its ends lie. -/
theorem edgeOf_arc (d : X.toPD.Dart) : X.toPD.edgeOf (X.arc d).1 = X.toPD.edgeOf d := by
  unfold DownwardDiagram.arc
  split_ifs
  · rfl
  · exact X.toPD.edgeOf_edge d

/-- The ends of a crossing at which the strands arrive: the over strand arrives at the upper right
end if the crossing is positive, and at the upper left end if it is negative. -/
theorem arrival_eq (c : X.toPD.Crossing) :
    X.arrival (X.toPD.sign X.orientation c = 1) c = (c, lowerLeft X.upward c + 2) ∧
      X.arrival (X.toPD.sign X.orientation c ≠ 1) c = (c, lowerLeft X.upward c + 1 + 2) := by
  have h : X.toPD.isOver (c, 0) = !X.toPD.oddOver c := by
    rw [X.toPD.isOver_eq]
    cases X.toPD.oddOver c <;> decide
  have e : (2 + 2 : ZMod 4) = 0 ∧ (2 + 1 + 2 : ZMod 4) = 1 ∧ (1 + 1 + 2 : ZMod 4) = 0 ∧
    (3 + 2 : ZMod 4) = 1 ∧ (3 + 1 + 2 : ZMod 4) = 2 := by decide
  cases h0 : X.orientation.out (c, 0) <;> cases h1 : X.orientation.out (c, 1) <;>
    cases h2 : X.toPD.oddOver c <;>
    simp [PD.sign, lowerLeft, DownwardDiagram.upward, DownwardDiagram.arrival, PD.opp, h0, h1, h2,
      h, e]

/-- The weights of a crossing in the two state sums. -/
theorem weight_one (s : kˣ) (c : X.toPD.Crossing) :
    X.weight (s ^ 2)⁻¹ (n := 1) (fun d => ℓ (X.toPD.edgeOf d.1)) c =
      ((s ^ (-3 * X.toPD.sign X.orientation c) : kˣ) : k) *
        crossingEntry X.upward (fun _ => stdModule (s ^ 2)) c fun i =>
          ℓ (X.toPD.edgeOf (c, i)) := by
  have ha := arrival_eq X c
  have e : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
  rw [crossingEntry_std, (sign_reverse X.orientation c (o' := X.upward) fun _ => rfl).1]
  simp only [DownwardDiagram.weight, DownwardDiagram.labelIn, DownwardDiagram.labelOut, edgeOf_arc]
  rcases X.toPD.sign_eq_one_or X.orientation c with h | h
  · simp only [h, decide_true, ne_eq, not_true_eq_false, decide_false] at ha
    rw [if_pos h, if_pos h, h, ha.1, ha.2]
    simp only [PD.opp, e]
    exact (crossingWeight_one s _ _ _ _).1
  · have h' : ¬X.toPD.sign X.orientation c = 1 := by rw [h]; decide
    simp only [h', decide_false, ne_eq, not_false_eq_true, decide_true] at ha
    rw [if_neg h', if_neg h', h, ha.1, ha.2]
    simp only [PD.opp, e]
    exact (crossingWeight_one s _ _ _ _).2

/-- The edges are the arcs between the crossings and the circles without crossings. -/
noncomputable def arcEquiv : X.Arc ⊕ Fin X.toPD.loops ≃ X.toPD.Edge :=
  Equiv.sumCongr (Equiv.ofBijective (fun d => Quotient.mk X.toPD.edgeSetoid d.1) (by
    refine ⟨fun d d' h => ?_, fun q => q.inductionOn fun d =>
      ⟨X.arc d, Sum.inl_injective (edgeOf_arc X d)⟩⟩
    rcases Quotient.exact h with h | h
    · exact Subtype.ext h.symm
    · exact absurd d'.2 (by rw [h, X.orientation.out_edge, d.2]; decide))) (.refl _)

/-- **The state sum of the coloured Jones polynomial.** For the fundamental module the state sum is
that of the coloured Jones polynomial of colour `1`, at `q⁻¹` and up to the factor of the framing.
-/
theorem stateSum_one (s : kˣ) : X.stateSum (s ^ 2)⁻¹ 1 =
    ((s ^ (-3 * X.toPD.writhe X.orientation) : kˣ) : k) *
      linkStateSum X (fun _ => stdModule (s ^ 2)) := by
  let w : ℤ → Fin 2 → k := fun t a => (((s ^ 2) ^ (t * (![1, -1] : Fin 2 → ℤ) a) : kˣ) : k)
  have hw : ((s ^ (-3 * X.toPD.writhe X.orientation) : kˣ) : k) =
      ∏ c, ((s ^ (-3 * X.toPD.sign X.orientation c) : kˣ) : k) := by
    rw [PD.writhe, Finset.mul_sum, ← Units.coe_prod]
    exact congrArg _ (map_sum (zmultiplesHom (Additive kˣ) (Additive.ofMul s)) _ _)
  have hp : ∀ (t : ℤ) (a : Fin 2),
      (((s ^ 2)⁻¹ ^ (t * (2 * ((a : ℕ) : ℤ) - (1 : ℕ))) : kˣ) : k) = w t a := by
    intro t a
    simp only [w]
    rw [inv_zpow', ← mul_neg]
    fin_cases a <;> rfl
  have hc : (∑ a ∈ Finset.range 2, (((s ^ 2)⁻¹ ^ (2 * (a : ℤ) - (1 : ℕ)) : kˣ) : k)) ^
      X.toPD.loops = ∑ p : Fin X.toPD.loops → Fin 2, ∏ i, w (X.edgeTurns (.inr i)) (p i) := by
    rw [← Fintype.prod_sum fun i a => w (X.edgeTurns (.inr i)) a, ← Fin.prod_const]
    refine Finset.prod_congr rfl fun i _ => ?_
    change _ = ∑ a, w (if X.orientation.loopDir i then 1 else -1) a
    simp only [w]
    cases X.orientation.loopDir i <;> simp [Finset.sum_range_succ, Fin.sum_univ_two, add_comm]
  rw [DownwardDiagram.stateSum, hc, Fintype.sum_mul_sum, ← Fintype.sum_prod_type', linkStateSum,
    Finset.mul_sum]
  refine (Fintype.sum_equiv ((Equiv.arrowCongr (arcEquiv X).symm (.refl (Fin 2))).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans (.prodComm _ _))) _ _ fun ℓ => ?_).symm
  have he : ∏ e, w (X.edgeTurns e) (ℓ e) =
      (∏ d : X.Arc, w (X.turns d.1) (ℓ (X.toPD.edgeOf d.1))) *
        ∏ i, w (X.edgeTurns (.inr i)) (ℓ (.inr i)) := by
    rw [← (arcEquiv X).prod_comp, Fintype.prod_sum_type]
    refine congrArg (· * _) (Finset.prod_congr rfl fun d _ => ?_)
    exact congrArg (w · _) (if_pos d.2)
  have h1 : linkStateWeight X (fun _ => stdModule (s ^ 2)) ℓ =
      (∏ c, crossingEntry X.upward (fun _ => stdModule (s ^ 2)) c fun i =>
        ℓ (X.toPD.edgeOf (c, i))) * ∏ e, w (X.edgeTurns e) (ℓ e) := rfl
  rw [h1, he, hw, ← mul_assoc, ← Finset.prod_mul_distrib, ← mul_assoc, mul_comm]
  exact congrArg (_ * ·) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun c _ => (weight_one X ℓ s c).symm)
    (Finset.prod_congr rfl fun d _ => (hp _ _).symm))

end Published3.QuantumSl2.LinkStateSumSanity
