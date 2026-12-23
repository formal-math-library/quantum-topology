import Canon.Other.Proofs.Lemmas.Skein.MarkedBar
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EndPairs
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpanningHeights

/-!
# Kauffman triples at a crossing of a link

A resolution of the diagram of a link at one crossing becomes a Kauffman triple: the window is
turned by a quarter if the over strand runs along the second axis, and the smoothings get the
crossing data of the link.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open Canon.SmoothDisc

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}

/-- The square of a window is the same after a quarter turn. -/
lemma quarterTurn_image_modelSquare :
    (φ ∘ discSurface.quarterTurn) '' modelSquare = φ '' modelSquare := by
  rw [image_comp]
  refine congrArg _ (Set.ext fun w => ⟨?_, fun hw => ⟨planePoint (w 1) (-w 0), ?_, ?_⟩⟩)
  · rintro ⟨v, hv, rfl⟩ i
    fin_cases i
    · simpa [discSurface.quarterTurn_apply] using hv 1
    · simpa [discSurface.quarterTurn_apply] using hv 0
  · intro i
    fin_cases i
    · simpa using hw 1
    · simpa using hw 0
  · rw [discSurface.quarterTurn_apply]
    exact plane_ext (by simp) (by simp)

/-- The centre of a crossing window has the directions of both axes. -/
lemma CurveDiagram.mem_directions_of_crossing {D : CurveDiagram S} (hφ : IsPlanarWindow S φ)
    (hD : D.image ∩ φ '' modelSquare = φ '' (crossingShape ∩ modelSquare)) (m : Fin 2) :
    mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single m 1) ∈ D.directions (φ 0) := by
  have h : HasShape φ crossingPairShape D := hD
  have hh : (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h0 : pieceParam 2⁻¹ = 0 := by simp [pieceParam]
  have hp : crossingPairShape.piece m 0 = 0 := by
    fin_cases m <;> exact plane_ext (by simp [crossingPairShape]) (by simp [crossingPairShape])
  have hd : deriv (crossingPairShape.piece m) 0 = EuclideanSpace.single m 1 := by
    fin_cases m
    · refine ((hasDerivAt_planePoint (hasDerivAt_id (0 : ℝ))
          (hasDerivAt_const (0 : ℝ) (0 : ℝ))).deriv :
        deriv (fun s : ℝ => planePoint s 0) 0 = _).trans ?_
      exact plane_ext (by simp) (by simp)
    · refine ((hasDerivAt_planePoint (hasDerivAt_const (0 : ℝ) (0 : ℝ))
          (hasDerivAt_id (0 : ℝ))).deriv :
        deriv (fun s : ℝ => planePoint 0 s) 0 = _).trans ?_
      exact plane_ext (by simp) (by simp)
  obtain ⟨i, t, ht, r, hx, hv, hr⟩ :=
    (h.piece_sign hφ (fun _ => true) m).2 2⁻¹ hh
  have hv' := velocity_piecePath hφ (P := crossingPairShape) m hh
  simp only [piecePath, Function.comp_apply, h0, hp] at hx hv hv'
  have hti : t ∈ innerDomain (D.isArc i) := mem_innerDomain_of_notMem_marked
    (D.Icc_subset_paramDomain i ht) (hx ▸ (hφ.2.2 0).2.1)
  rw [hd] at hv'
  set σ := signOf (exitSign φ D (fun _ => true) (crossingPairShape.stop m))
  have hσ : σ * (19 / 10 : ℝ) ≠ 0 := mul_ne_zero (signOf_ne_zero _) (by norm_num)
  refine ⟨i, t, D.Icc_subset_paramDomain i ht, hx, ?_⟩
  rw [D.curveVelocityWithin_true i ht, hv'] at hv
  have e : mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single m 1) =
      ((σ * (19 / 10))⁻¹ * r) • curveVelocityWithin S (D.isArc i) (D.curve i) t := by
    rw [mul_smul, ← hv]
    refine Eq.trans ?_ (congrArg (fun w => (σ * (19 / 10))⁻¹ • σ • w) (map_smul _ _ _)).symm
    rw [← mul_smul σ]
    refine Eq.trans ?_ (inv_smul_smul₀ hσ _).symm
    exact congrArg (fun z => (mfderiv (𝓡 2) (𝓡∂ 2) φ z (EuclideanSpace.single m 1) :
      EuclideanSpace ℝ (Fin 2))) (show crossingPairShape.piece m (pieceParam 2⁻¹) = 0 by
        rw [h0, hp]).symm
  rw [e]
  exact isStrandDirection_smul hti
    (mul_ne_zero (inv_ne_zero hσ) (left_ne_zero_of_mul hr.ne'))

namespace Link

variable {L : Link S}

/-- At the centre of a crossing window one of the axes is over the other. -/
lemma isOver_or_isOver_of_crossing (hφ : IsPlanarWindow S φ)
    (hD : L.image ∩ φ '' modelSquare = φ '' (crossingShape ∩ modelSquare)) :
    L.IsOver (φ 0) (mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single 0 1))
        (mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single 1 1)) ∨
      L.IsOver (φ 0) (mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single 1 1))
        (mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single 0 1)) := by
  obtain ⟨i, s, hs, hi, hu⟩ := CurveDiagram.mem_directions_of_crossing hφ hD 0
  obtain ⟨j, t, ht, hj, hw⟩ := CurveDiagram.mem_directions_of_crossing hφ hD 1
  have hm := (hφ.2.2 0).2.1
  have hs' := CurveDiagram.mem_innerDomain_of_notMem_marked hs (hi ▸ hm)
  have ht' := CurveDiagram.mem_innerDomain_of_notMem_marked ht (hj ▸ hm)
  obtain ⟨r, -, -, hr⟩ := id hu
  obtain ⟨q, -, -, hq⟩ := id hw
  have hli : LinearIndependent ℝ ![mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single 0 1),
      mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single 1 1)] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h0 : a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 =
        (0 : EuclideanSpace ℝ (Fin 2)) := hφ.injective_mfderiv 0
      (((map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ a _) (map_smul _ b _))).trans
        (hab.trans (map_zero _).symm))
    exact ⟨by simpa using congrArg (fun v => v 0) h0, by simpa using congrArg (fun v => v 1) h0⟩
  have hne := CurveDiagram.not_samePlace_of_linearIndependent hli hs' ht' ⟨r, hr⟩ ⟨q, hq⟩
  rcases lt_or_gt_of_ne (L.height_ne i j s hs' t ht' (hi.trans hj.symm) hne) with h | h
  · exact .inr ⟨j, t, ht, i, s, hs, hj, hi, h, hw, hu⟩
  · exact .inl ⟨i, s, hs, j, t, ht, hi, hj, h, hu, hw⟩

/-- The two smoothings of a resolution carry heights with the crossing data of the link outside
the window, and then its twist at the marked points. -/
theorem exists_links_of_isResolution {DA DB : CurveDiagram S}
    (h : CurveDiagram.IsResolution φ L.toCurveDiagram DA DB)
    (hA : Disjoint DA.crossingPoints (windowCore φ))
    (hB : Disjoint DB.crossingPoints (windowCore φ)) :
    ∃ LA LB : Link S, LA.toCurveDiagram = DA ∧ LB.toCurveDiagram = DB ∧
      (LA.endpointTwist = L.endpointTwist ∧ LB.endpointTwist = L.endpointTwist) ∧
      ∀ x ∉ φ '' modelSquare, LA.IsOver x = L.IsOver x ∧ LB.IsOver x = L.IsOver x := by
  have hφ := h.1
  have hD : HasShape φ crossingPairShape L.toCurveDiagram := h.2.1
  have hWm : ∀ y ∈ S.marked, y ∉ windowCore φ := fun y hy ⟨p, _, hp⟩ =>
    (hφ.2.2 p).2.1 (hp ▸ hy)
  have hcore : windowCore φ ⊆ φ '' modelSquare :=
    windowCore_subset_smallWindow.trans smallWindow_subset
  have himg : ∀ {X : CurveDiagram S} {P : PairShape}, HasShape φ P X →
      X.image \ φ '' modelSquare = L.image \ φ '' modelSquare →
      X.image \ windowCore φ = L.image \ windowCore φ := fun hX hXL => Set.ext fun x =>
    ⟨fun hx => ⟨mem_image_of_outside hD hX hXL hx.1 hx.2, hx.2⟩,
      fun hx => ⟨mem_image_of_outside hX hD hXL.symm hx.1 hx.2, hx.2⟩⟩
  have hSA : HasShape φ smoothingPairShapeA DA := by
    rw [HasShape, shape_smoothingPairShapeA]; exact h.2.2.1
  have hSB : HasShape φ smoothingPairShapeB DB := by
    rw [HasShape, shape_smoothingPairShapeB]; exact h.2.2.2.1
  obtain ⟨LA, rfl, hA'⟩ := L.exists_link_of_image_sdiff_eq (isClosed_windowCore hφ) hWm
    (himg hSA h.2.2.2.2.1) hA
  obtain ⟨LB, rfl, hB'⟩ := L.exists_link_of_image_sdiff_eq (isClosed_windowCore hφ) hWm
    (himg hSB h.2.2.2.2.2) hB
  exact ⟨LA, LB, rfl, rfl,
    ⟨(endpointTwist_numEndPairs_eq_of_sdiff_eq (isClosed_windowCore hφ) hWm
        (himg hSA h.2.2.2.2.1) fun y hy => hA' y (hWm y hy)).1,
      (endpointTwist_numEndPairs_eq_of_sdiff_eq (isClosed_windowCore hφ) hWm
        (himg hSB h.2.2.2.2.2) fun y hy => hB' y (hWm y hy)).1⟩,
    fun x hx => ⟨hA' x fun h => hx (hcore h), hB' x fun h => hx (hcore h)⟩⟩

/-- A resolution of the diagram of a link at a crossing, the over strand running along the first
axis, gives a Kauffman triple with the two smoothings in this order and the twist of the link. -/
theorem exists_isKauffmanTriple_of_isOver {DA DB : CurveDiagram S}
    (h : CurveDiagram.IsResolution φ L.toCurveDiagram DA DB)
    (hA : Disjoint DA.crossingPoints (windowCore φ))
    (hB : Disjoint DB.crossingPoints (windowCore φ))
    (ho : L.IsOver (φ 0) (mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single 0 1))
      (mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single 1 1))) :
    ∃ LA LB : Link S, L.IsKauffmanTriple LA LB ∧ LA.toCurveDiagram = DA ∧
      LB.toCurveDiagram = DB ∧ LA.endpointTwist = L.endpointTwist ∧
      LB.endpointTwist = L.endpointTwist := by
  obtain ⟨LA, LB, rfl, rfl, ht, hout⟩ := exists_links_of_isResolution h hA hB
  exact ⟨LA, LB, ⟨φ, h, ho, hout⟩, rfl, rfl, ht⟩

/-- A resolution of the diagram of a link at a crossing gives a Kauffman triple. -/
theorem exists_isKauffmanTriple {DA DB : CurveDiagram S}
    (h : CurveDiagram.IsResolution φ L.toCurveDiagram DA DB)
    (hA : Disjoint DA.crossingPoints (windowCore φ))
    (hB : Disjoint DB.crossingPoints (windowCore φ)) :
    ∃ LA LB : Link S, L.IsKauffmanTriple LA LB ∧
      (LA.toCurveDiagram = DA ∧ LB.toCurveDiagram = DB ∨
        LA.toCurveDiagram = DB ∧ LB.toCurveDiagram = DA) := by
  have hφ := h.1
  obtain ⟨LA, LB, rfl, rfl, -, hout⟩ := exists_links_of_isResolution h hA hB
  rcases isOver_or_isOver_of_crossing hφ h.2.1 with ho | ho
  · exact ⟨LA, LB, ⟨φ, h, ho, hout⟩, .inl ⟨rfl, rfl⟩⟩
  · refine ⟨LB, LA, ⟨_, h.comp_quarterTurn, ?_, ?_⟩, .inr ⟨rfl, rfl⟩⟩
    · rw [(hφ.comp_quarterTurn.2 0).1, (hφ.comp_quarterTurn.2 0).2, Function.comp_apply, map_zero]
      exact ho.neg_right (hφ.2.2 0).2.1
    · rw [quarterTurn_image_modelSquare]
      exact fun x hx => (hout x hx).symm

end Link

end Canon.MarkedSurface

end
