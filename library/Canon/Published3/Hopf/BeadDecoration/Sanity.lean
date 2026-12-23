import Canon.Lemmas.Hopf.SweedlerRibbon
import Canon.Lemmas.Links3.Hopf.StrandProducts
import Canon.Published3.Hopf.BeadDecoration

/-!
# Tests for the universal invariant of tangles

* The elements at a crossing: the positive and the negative crossing cancel; for a universal
  R-matrix both strands may be turned upwards together, and one strand turned upwards changes the
  positive into the negative crossing, up to conjugation by the balancing element.  In Sweedler's
  algebra that conjugation cannot be left out.
* The elements at a minimum and at a maximum cancel, and the square of the antipode is the
  conjugation by the element at a minimum.
* The invariants of the diagrams with one crossing and with one extremum are the elements above, in
  all directions of the strands; two crossings above each other show the order of the factors.
* A strand that runs down, up and down again: the elements at its two extrema cancel.
* A strand with a circle around it: an arc and a closed component.
* For a bottom tangle the invariant is the one of the library.  For its closure it is the image of
  that one under the universal quantum trace, and it does not depend on the points from which the
  closed components are read.
-/

namespace Published3.BeadDecorationSanity

open TensorProduct Diagram Diagram.Sliced Diagram.Elementary HopfAlgebra Links.BeadDecoration
  Links.StrandProducts

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-! ### Crossings -/

/-- The elements at a positive and at a negative crossing with both strands directed downwards
cancel. -/
theorem tangleCrossingBeads_mul {R : A ⊗[k] A} (hR : IsUnit R) :
    tangleCrossingBeads k R true false false * tangleCrossingBeads k R false false false = 1 := by
  simpa [tangleCrossingBeads] using Ring.mul_inverse_cancel R hR

/-- For a universal R-matrix the elements at a crossing do not change when both strands are turned
upwards. -/
theorem tangleCrossingBeads_up_up {R : A ⊗[k] A} (hR : Hopf.IsUniversalRMatrix k R) (pos : Bool) :
    tangleCrossingBeads k R pos true true = tangleCrossingBeads k R pos false false := by
  have h : TensorProduct.map (antipode k) (antipode k) (Ring.inverse R) = Ring.inverse R := by
    rw [hR.ringInverse_eq, LinearMap.rTensor, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      LinearMap.comp_id]
    conv_rhs => rw [← hR.map_antipode]
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]
  cases pos <;> simp [tangleCrossingBeads, h, hR.map_antipode]

/-- For a universal R-matrix, turning the under strand of the positive picture upwards, or the over
strand of the negative picture, gives the elements of a crossing of the other sign. -/
theorem tangleCrossingBeads_up_down {R : A ⊗[k] A} (hR : Hopf.IsUniversalRMatrix k R) :
    tangleCrossingBeads k R true true false = tangleCrossingBeads k R false false false ∧
      tangleCrossingBeads k R false false true = tangleCrossingBeads k R true false false := by
  constructor
  · simp [tangleCrossingBeads, hR.ringInverse_eq, LinearMap.rTensor]
  · have h := hR.map_antipode
    simp only [tangleCrossingBeads, Bool.false_eq_true, if_false, if_true, hR.ringInverse_eq,
      TensorProduct.map_id, LinearMap.id_apply]
    rw [LinearMap.rTensor, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp,
      LinearMap.comp_id, h]

/-- For a ribbon Hopf algebra with balancing element `κ`, turning the over strand of the positive
picture upwards gives the elements of a negative crossing conjugated by `κ` on that strand. -/
theorem tangleCrossingBeads_down_up {R : A ⊗[k] A} {v : A} (hv : Hopf.IsRibbonElement k R v) :
    tangleCrossingBeads k R true false true =
      ((1 : A) ⊗ₜ[k] Hopf.balancingElement k R v) * tangleCrossingBeads k R false false false *
        ((1 : A) ⊗ₜ[k] Ring.inverse (Hopf.balancingElement k R v)) := by
  have hconj : ∀ T : A ⊗[k] A, TensorProduct.map LinearMap.id (antipode k ∘ₗ antipode k) T =
      ((1 : A) ⊗ₜ[k] Hopf.balancingElement k R v) * T *
        ((1 : A) ⊗ₜ[k] Ring.inverse (Hopf.balancingElement k R v)) := by
    intro T
    induction T using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [hv.ringInverse_balancingElement,
        hv.isPivotalElem_balancingElement.antipode_antipode]
    | add x y hx hy => rw [map_add, hx, hy, mul_add, add_mul]
  have h := (tangleCrossingBeads_up_down hv.toIsUniversalRMatrix).2
  simp only [tangleCrossingBeads, Bool.false_eq_true, if_false, if_true, TensorProduct.map_id,
    LinearMap.id_apply] at h ⊢
  rw [← hconj]
  conv_lhs => rw [← h]
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]

/-- In Sweedler's algebra with the triangular R-matrix `R₁` the two strands of a crossing behave
differently: turning the under strand of the positive picture upwards gives the elements of a
negative crossing, turning the over strand upwards does not. -/
theorem tangleCrossingBeads_sweedler :
    tangleCrossingBeads ℚ (Hopf.Sweedler.rMatrix (1 / 2 : ℚ) 1) true true false =
        tangleCrossingBeads ℚ (Hopf.Sweedler.rMatrix (1 / 2 : ℚ) 1) false false false ∧
      tangleCrossingBeads ℚ (Hopf.Sweedler.rMatrix (1 / 2 : ℚ) 1) true false true ≠
        tangleCrossingBeads ℚ (Hopf.Sweedler.rMatrix (1 / 2 : ℚ) 1) false false false := by
  have hR := (Hopf.Sweedler.isTriangular_rMatrix (show 2 * (1 / 2 : ℚ) = 1 by norm_num)
    1).toIsUniversalRMatrix
  refine ⟨(tangleCrossingBeads_up_down hR).1, fun h => ?_⟩
  simp only [tangleCrossingBeads, Bool.false_eq_true, if_false, if_true, hR.ringInverse_eq] at h
  have h1 := congrArg (TensorProduct.lid ℚ ℚ ∘
    TensorProduct.map Hopf.Sweedler.coeffXLin Hopf.Sweedler.coeffXLin) h
  simp [Hopf.Sweedler.rMatrix, Hopf.Sweedler.rTensor] at h1
  norm_num at h1

/-! ### Extrema -/

/-- In a ribbon Hopf algebra the elements at a minimum and at a maximum run through from left to
right cancel, and the square of the antipode is the conjugation by them. -/
theorem extremumBead_conj {R : A ⊗[k] A} {v : A} (hv : Hopf.IsRibbonElement k R v) (x : A) :
    extremumBead k R v true true * extremumBead k R v false true = 1 ∧
      antipode k (antipode k x) =
        extremumBead k R v true true * x * extremumBead k R v false true := by
  have hg := hv.isPivotalElem_balancingElement
  refine ⟨?_, ?_⟩
  · simpa [extremumBead, hv.ringInverse_balancingElement] using
      hg.isGroupLikeElem.mul_antipode_cancel
  · simpa [extremumBead, hv.ringInverse_balancingElement] using hg.antipode_antipode x

/-- In Sweedler's algebra with the ribbon element `1` the element at a minimum is the group-like
element `g` if the strand runs from left to right, and `1` if it runs from right to left. -/
theorem extremumBead_sweedler (a : ℚ) :
    extremumBead ℚ (Hopf.Sweedler.rMatrix (1 / 2 : ℚ) a) 1 true true = Hopf.Sweedler.g ∧
      extremumBead ℚ (Hopf.Sweedler.rMatrix (1 / 2 : ℚ) a) 1 true false = 1 := by
  refine ⟨?_, rfl⟩
  rw [extremumBead, if_pos rfl, if_pos rfl, Hopf.balancingElement_one,
    Hopf.Sweedler.drinfeldElement_rMatrix (by norm_num)]

/-! ### The universal invariant -/

private theorem lift_beadMul_crossing (T : A ⊗[k] A) (a b c : Bool) :
    PiTensorProduct.lift (Hopf.beadMul k (antipode k) 2 2
        [(0, Sum.inl ((0, 0), false, c, a)), (1, Sum.inl ((0, 0), true, c, b))])
      (LinearMap.mul' k (PiTensorProduct k fun _ : Fin 2 => A)
          (TensorProduct.map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 0).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 1).toLinearMap T)) =
      Hopf.pairTensor k A (TensorProduct.map (if a then antipode k else LinearMap.id)
        (if b then antipode k else LinearMap.id) T) := by
  induction T using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod,
      Hopf.lift_beadMul_tprod, Hopf.pairTensor_tmul]
    cases a <;> cases b <;>
    · simp [List.ofFn_succ, Hopf.slotMap, PiTensorProduct.singleAlgHom_apply,
        PiTensorProduct.tprod_mul_tprod]
      congr 1
      ext i
      fin_cases i <;> simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The invariant of the diagram with one crossing and its two strands, the under strand first,
consists of the elements of the crossing.  The under strand of the positive picture joins the bottom
right end to the top left one, that of the negative picture the bottom left end to the top right
one, and each strand is entered from below if it is directed upwards. -/
theorem universalTangleInvariant_crossing (R : A ⊗[k] A) (v : A) (pos underUp overUp : Bool) :
    universalTangleInvariant k R v [[if pos then crossPos else crossNeg]]
        ![(0, !underUp, if pos = underUp then 1 else 0),
          (0, !overUp, if pos = overUp then 0 else 1)] ![] =
      Hopf.pairTensor k A (tangleCrossingBeads k R pos underUp overUp) ⊗ₜ
        PiTensorProduct.tprod k fun i => i.elim0 := by
  have hslots : Hopf.beadSlots (List.ofFn fun i : Fin 2 =>
      ((orbit [[if pos then crossPos else crossNeg]]
        (![(0, !underUp, if pos = underUp then 1 else 0),
          (0, !overUp, if pos = overUp then 0 else 1)] i)).flatMap
        (Hopf.tangleBeadAt [[if pos then crossPos else crossNeg]])).reverse) =
      [(0, Sum.inl ((0, 0), false, !pos, underUp)), (1, Sum.inl ((0, 0), true, !pos, overUp))] := by
    cases pos <;> cases underUp <;> cases overUp <;> decide
  have h := lift_beadMul_crossing (if pos then R else Ring.inverse R) underUp overUp (!pos)
  rw [universalTangleInvariant_arcs]
  refine congrArg (· ⊗ₜ _) ((strandProducts_eq_of_slots R v hslots
    (by cases pos <;> cases underUp <;> cases overUp <;> decide)).trans ?_)
  simp only [tangleCrossingBeads, ← h]
  congr 1
  cases pos <;>
    simp [Hopf.slotElement, List.ofFn_succ, Hopf.secondLegSlot, List.findIdx_cons]

/-- The invariants of the diagrams with one minimum and with one maximum are the elements of the
extremum, the strand being entered at its left end if it runs from left to right. -/
theorem universalTangleInvariant_extremum (R : A ⊗[k] A) (v : A) (isMin leftToRight : Bool) :
    universalTangleInvariant k R v [[if isMin then min else max]]
        (fun _ : Fin 1 => (0, isMin, if leftToRight then 0 else 1)) ![] =
      (PiTensorProduct.tprod k fun _ => extremumBead k R v isMin leftToRight) ⊗ₜ
        PiTensorProduct.tprod k fun i => i.elim0 := by
  have hslots : Hopf.beadSlots (List.ofFn fun _ : Fin 1 =>
      ((orbit [[if isMin then min else max]] (0, isMin, if leftToRight then 0 else 1)).flatMap
        (Hopf.tangleBeadAt [[if isMin then min else max]])).reverse) =
      if leftToRight then [(0, Sum.inr !isMin)] else [] := by
    cases isMin <;> cases leftToRight <;> decide
  rw [universalTangleInvariant_arcs]
  refine congrArg (· ⊗ₜ _) ((strandProducts_eq_of_slots R v hslots
    (by cases isMin <;> cases leftToRight <;> decide)).trans ?_)
  cases leftToRight
  · simp [extremumBead, PiTensorProduct.one_def, Hopf.beadMul]
    rfl
  · cases isMin <;>
    · simp [extremumBead, Hopf.slotElement, List.ofFn_succ, Hopf.beadMul, Hopf.slotMap,
        MultilinearMap.mkPiAlgebraFin_apply]
      congr 1
      funext i
      fin_cases i
      simp

/-- The elements at the extrema of a strand that runs down, up and down again cancel, whether it
runs to the left or to the right. -/
theorem universalTangleInvariant_zigzag {R : A ⊗[k] A} {v : A}
    (hκ : IsUnit (Hopf.balancingElement k R v)) {w : List (List Elementary)}
    (hw : w = [[.max, .id], [.id, .min]] ∨ w = [[.id, .max], [.min, .id]]) :
    universalTangleInvariant k R v w ![(0, true, 0)] ![] =
      (PiTensorProduct.tprod k fun _ => 1) ⊗ₜ PiTensorProduct.tprod k fun i => i.elim0 := by
  rw [universalTangleInvariant_arcs]
  refine congrArg (· ⊗ₜ _) ?_
  obtain rfl | rfl := hw
  · refine (strandProducts_eq_of_slots R v (slots := []) (by decide) (by decide)).trans ?_
    simp [PiTensorProduct.one_def, Hopf.beadMul]
    rfl
  · refine (strandProducts_eq_of_slots R v (slots := [(0, Sum.inr true), (0, Sum.inr false)])
      (by decide) (by decide)).trans ?_
    simp [Hopf.slotElement, List.ofFn_succ, Hopf.beadMul, Hopf.slotMap,
      MultilinearMap.mkPiAlgebraFin_apply, PiTensorProduct.tprod_mul_tprod,
      ← Pi.mulSingle_mul, Ring.inverse_mul_cancel _ hκ]
    rfl

/-- Two positive crossings above each other, both strands directed downwards and the first one
starting at the top left: for `R = ∑ α ⊗ β` the products on the strands are the two factors of
`R₂₁ R`, the element met last standing on the left. -/
theorem universalTangleInvariant_doubleCrossing (a b v : A) :
    universalTangleInvariant k (a ⊗ₜ[k] b) v [[crossPos], [crossPos]]
        ![(0, true, 0), (0, true, 1)] ![] =
      PiTensorProduct.tprod k ![b * a, a * b] ⊗ₜ PiTensorProduct.tprod k fun i => i.elim0 := by
  have hslots : Hopf.beadSlots (List.ofFn fun i : Fin 2 =>
      ((orbit [[crossPos], [crossPos]] (![(0, true, 0), (0, true, 1)] i)).flatMap
        (Hopf.tangleBeadAt [[crossPos], [crossPos]])).reverse) =
      [(0, Sum.inl ((1, 0), true, false, false)), (0, Sum.inl ((0, 0), false, false, false)),
        (1, Sum.inl ((1, 0), false, false, false)), (1, Sum.inl ((0, 0), true, false, false))] := by
    decide
  rw [universalTangleInvariant_arcs]
  refine congrArg (· ⊗ₜ _) ((strandProducts_eq_of_slots _ v hslots (by decide)).trans ?_)
  simp [Hopf.slotElement, List.ofFn_succ, Hopf.secondLegSlot, List.findIdx_cons, Hopf.beadMul,
    Hopf.slotMap, MultilinearMap.mkPiAlgebraFin_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext i
  fin_cases i <;> simp

/-- **A circle around a strand.**  The strand is directed downwards, and the circle runs downwards
where it is linked with the strand.  For `R = ∑ α ⊗ β` the invariant consists of the two factors of
`R₂₁ R`, with the universal quantum trace applied to the second one. -/
theorem universalTangleInvariant_encircled {a b v : A}
    (hκ : IsUnit (Hopf.balancingElement k (a ⊗ₜ[k] b) v)) :
    universalTangleInvariant k (a ⊗ₜ[k] b) v [[id, max], [crossPos, id], [crossPos, id], [id, min]]
        ![(0, true, 0)] ![(0, false, 2)] =
      (PiTensorProduct.tprod k fun _ => b * a) ⊗ₜ
        PiTensorProduct.tprod k fun _ => universalQuantumTrace k A (a * b) := by
  have hslots : Hopf.beadSlots (List.ofFn fun i : Fin (1 + 1) =>
      ((orbit [[id, max], [crossPos, id], [crossPos, id], [id, min]]
        (Fin.append ![(0, true, 0)] ![(0, false, 2)] i)).flatMap
        (Hopf.tangleBeadAt [[id, max], [crossPos, id], [crossPos, id], [id, min]])).reverse) =
      [(0, Sum.inl ((2, 0), true, false, false)), (0, Sum.inl ((1, 0), false, false, false)),
        (1, Sum.inr false), (1, Sum.inl ((2, 0), false, false, false)),
        (1, Sum.inl ((1, 0), true, false, false))] := by
    decide
  have h : TensorPower.mulEquiv.symm (strandProducts k (a ⊗ₜ[k] b) v
      [[id, max], [crossPos, id], [crossPos, id], [id, min]]
        (Fin.append ![(0, true, 0)] ![(0, false, 2)])) =
      (PiTensorProduct.tprod k fun _ : Fin 1 => b * a) ⊗ₜ[k]
        PiTensorProduct.tprod k fun _ : Fin 1 =>
          Hopf.balancingElement k (a ⊗ₜ[k] b) v * (a * b) := by
    rw [LinearEquiv.symm_apply_eq, ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]
    refine (strandProducts_eq_of_slots _ v hslots (by decide)).trans ?_
    simp [Hopf.slotElement, List.ofFn_succ, Hopf.secondLegSlot, List.findIdx_cons, Hopf.beadMul,
      Hopf.slotMap, MultilinearMap.mkPiAlgebraFin_apply, PiTensorProduct.singleAlgHom_apply,
      PiTensorProduct.tprod_mul_tprod]
    congr 1
    funext i
    fin_cases i <;> simp [Fin.append, Fin.addCases]
  rw [universalTangleInvariant, h, TensorProduct.map_tmul, PiTensorProduct.map_tprod,
    LinearMap.id_apply]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc,
    Ring.inverse_mul_cancel _ hκ, one_mul]

/-- For a diagram of a bottom tangle, the `i`-th component being entered at its right end point, the
result is the universal invariant of the bottom tangle. -/
theorem universalTangleInvariant_bottomTangle (R : A ⊗[k] A) (v : A)
    {w : List (List Diagram.Elementary)} {n : ℕ} (hw : IsBottomTangle w n) :
    universalTangleInvariant k R v w (fun i : Fin n => (w.length - 1, false, 2 * i.val + 1)) ![] =
      Hopf.universalInvariant k R v w n ⊗ₜ PiTensorProduct.tprod k fun i => i.elim0 := by
  rw [universalTangleInvariant_arcs, strandProducts_eq_universalInvariant R v hw]

/-- The invariant of the closure of a bottom tangle is the image of that of the bottom tangle under
the universal quantum trace in every factor. -/
theorem universalTangleInvariant_closure {R : A ⊗[k] A} {v : A}
    (hκ : IsUnit (Hopf.balancingElement k R v)) {w : List (List Diagram.Elementary)} {n : ℕ}
    (hw : IsBottomTangle w n) :
    universalTangleInvariant k R v (closure w n) ![]
        (fun i : Fin n => (w.length - 1, false, 2 * i.val + 1)) =
      (PiTensorProduct.tprod k fun i => i.elim0) ⊗ₜ
        PiTensorProduct.map (fun _ => universalQuantumTrace k A)
          (Hopf.universalInvariant k R v w n) := by
  have h1 : LinearMap.mulLeft k (Ring.inverse (Hopf.balancingElement k R v)) ∘ₗ
      LinearMap.mulLeft k (Hopf.balancingElement k R v) = LinearMap.id := by
    ext x
    simp [← mul_assoc, Ring.inverse_mul_cancel _ hκ]
  rw [universalTangleInvariant_circles, strandProducts_closure R v hw, ← LinearMap.comp_apply,
    ← PiTensorProduct.map_comp]
  simp only [LinearMap.comp_assoc, h1, LinearMap.comp_id]

end Published3.BeadDecorationSanity
