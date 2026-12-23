import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.EndSides
import Canon.TangleGeneral.Generation.Proofs.SmoothParameters
import Canon.TangleGeneral.Glued.Proofs.Legs
import Canon.TangleGeneral.Local.Proofs.PointedTensor

/-!
# The two sides glued along the smooth turns

The turns with smooth starting directions include in both sides of the glued labels, as the common
part up to weak equivalence, so the two sides glued along them are weakly contractible. Hence maps
out of the two sides with a section over their values at the turns are the value at one label.

## Main definitions

* `TangleGeneral.DimensionOne.turnLeg b`: the smooth turns in the side of an end.
* `TangleGeneral.DimensionOne.sideValues`: maps out of the labels of slices on the two sides.
* `TangleGeneral.DimensionOne.turnValues`: their values at the turns.

## Main results

* `TangleGeneral.DimensionOne.sideValues_turnValues`: the values at the turns are those at the
  labels of the two ends.
* `TangleGeneral.DimensionOne.isWeakEquivalence_pullback_turnValues`: the gluing.
* `TangleGeneral.DimensionOne.sideValues_evalAt`: at the constant path it is the value at the
  label of the framed point.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed HigherCat
  CobordismLow Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open TangleGeneral.Generation (Turn upward smoothTurnSet isWeakEquivalence_smoothTurnSet_ι)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} {E W : SSet.{0}}

/-- **The smooth turns in the side of an end.** -/
abbrev turnLeg (b : Bool) : (smoothTurnSet 0 k : SSet.{0}) ⟶
    (endSidePart (k := k) b : SSet.{0}) :=
  (smoothTurnSet 0 k).ι ≫ turnsIso.hom ≫ SSet.Subcomplex.homOfLE (middle_le_endSidePart b)

/-- **The two sides glued along the smooth turns are weakly contractible.** -/
theorem isWeakEquivalence_toUnit_pushout_turnLeg :
    HigherCat.IsWeakEquivalence (toUnit (pushout (turnLeg (k := k) true) (turnLeg false))) := by
  have hcover : endSidePart (k := k) true ⊔ endSidePart false = ⊤ := Sides.side_sup _
  have hinf : endSidePart (k := k) true ⊓ endSidePart false = Sides.middle (upward 0 k) :=
    le_antisymm (Sides.inf_le_middle _)
      (le_inf (Sides.middle_le_left _) (Sides.middle_le_right _))
  have sq := (IsPushout.of_hasPushout (turnLeg (k := k) true) (turnLeg false))
  have sq' := SSet.Subcomplex.BicartSq.isPushout
    (A₁ := Sides.middle (upward 0 k)) (A₂ := endSidePart true) (A₃ := endSidePart false)
    (A₄ := ⊤) ⟨hcover, hinf⟩
  let m : pushout (turnLeg (k := k) true) (turnLeg false) ⟶
      ((⊤ : (Sides.sidesSpace (upward 0 k)).Subcomplex) : SSet.{0}) :=
    pushout.desc (SSet.Subcomplex.homOfLE le_top) (SSet.Subcomplex.homOfLE le_top)
      (by simp only [turnLeg, Category.assoc, SSet.Subcomplex.homOfLE_comp])
  have hm : Canon.IsWeakEquivalence m :=
    Canon.IsWeakEquivalence.of_isPushout_map sq sq' (a := (smoothTurnSet 0 k).ι ≫ turnsIso.hom)
      (b := 𝟙 _) (c := 𝟙 _) (p := m) (by simp only [turnLeg, Category.comp_id, Category.assoc])
      (by simp only [turnLeg, Category.comp_id, Category.assoc])
      ((pushout.inl_desc _ _ _).trans (Category.id_comp _).symm)
      ((pushout.inr_desc _ _ _).trans (Category.id_comp _).symm)
      ((isWeakEquivalence_smoothTurnSet_ι 0 k).comp (Canon.IsWeakEquivalence.of_isIso _))
      (Canon.IsWeakEquivalence.of_isIso _) (Canon.IsWeakEquivalence.of_isIso _)
  rw [← toUnit_unique (m ≫ (⊤ : (Sides.sidesSpace (upward 0 k)).Subcomplex).ι ≫ toUnit _)
    (toUnit _)]
  exact ((HigherCat.Bridge.isWeakEquivalence_iff _).1 hm).comp
    ((isWeakEquivalence_of_isIso _).comp (Sides.isWeakEquivalence_toUnit_sidesSpace _))

variable (k E) in
/-- **Maps out of the labels of slices on the two sides.** -/
abbrev sideValues : (ihom (extComplex (Slices.SlicedLabel 0 k 0))).obj E ⟶
    (ihom (endSidePart (k := k) true : SSet.{0})).obj E ⊗
      (ihom (endSidePart (k := k) false : SSet.{0})).obj E :=
  lift ((pre (sideLabel true)).app E) ((pre (sideLabel false)).app E)

variable (k E) in
/-- **The values on the sides at the smooth turns.** -/
abbrev turnValues : (ihom (endSidePart (k := k) true : SSet.{0})).obj E ⊗
      (ihom (endSidePart (k := k) false : SSet.{0})).obj E ⟶
    (ihom (smoothTurnSet 0 k : SSet.{0})).obj E ⊗ (ihom (smoothTurnSet 0 k : SSet.{0})).obj E :=
  (pre (turnLeg true)).app E ⊗ₘ (pre (turnLeg false)).app E

/-- The label of an end, at the smooth turns. -/
abbrev endLabelMap (b : Bool) :
    (smoothTurnSet 0 k : SSet.{0}) ⟶ extComplex (Slices.SlicedLabel 0 k 0) :=
  (smoothTurnSet 0 k).ι ≫ extSing.map (endLabel.comp ((ContinuousMap.id (Turn 0 k)).prodMk
    (ContinuousMap.const _ b)))

/-- **The values at the turns are those at the labels of the two ends.** -/
theorem sideValues_turnValues :
    sideValues k E ≫ turnValues k E =
      lift ((pre (endLabelMap true)).app E) ((pre (endLabelMap false)).app E) := by
  have h : ∀ b, turnLeg (k := k) b ≫ sideLabel b = endLabelMap b := fun b => by
    simp [turnLeg, endLabelMap, middle_sideLabel]
  rw [lift_map]
  simp only [← NatTrans.comp_app, ← pre_map, h]

/-- **Pairs of maps on the sides with a section over their values at the turns** are the value at
a label of the first side. -/
theorem isWeakEquivalence_pullback_turnValues [SSet.KanComplex E]
    (π : W ⟶ (smoothTurnSet 0 k : SSet.{0})) (p q : W ⟶ E)
    [Fibration (lift π p)] [Fibration (lift π q)] (hp : HigherCat.IsWeakEquivalence (lift π p))
    (hq : HigherCat.IsWeakEquivalence (lift π q))
    (x : (endSidePart (k := k) true : SSet.{0}) _⦋0⦌) :
    Canon.IsWeakEquivalence (pullback.fst (turnValues k E) (Glued.sectionValues π p q) ≫
      fst _ _ ≫ SSet.evalAt E x) :=
  Glued.isWeakEquivalence_pullback_evalAt_of_legs isWeakEquivalence_toUnit_pushout_turnLeg π p q
    (rlp_monomorphisms_of_isWeakEquivalence hp) (rlp_monomorphisms_of_isWeakEquivalence hq) x

/-- **At the constant path the values on the sides are the value at the label of the point.** -/
theorem sideValues_evalAt :
    sideValues k E ≫ fst _ _ ≫ SSet.evalAt E (Sides.baseVertex (upward 0 k)) =
      Local.evVertex ((extSing.vertexEquiv _).symm (Slices.pointLabel 0 k 0)) E := by
  refine (lift_fst_assoc _ _ _).trans ((SSet.pre_app_comp_evalAt _ _ _).trans
    ((congrArg (SSet.evalAt E) sideLabel_baseVertex).trans ?_))
  rw [Local.evVertex, uncurry_id_eq_ev]
  rfl

end TangleGeneral.DimensionOne
