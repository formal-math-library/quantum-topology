import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Line
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ProjectiveSplitting
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Draws
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Modification.Triples
import Canon.Other.Proofs.QuantumInvariant.CGP.Extension

/-!
# The broken circle is presented by its closed diagram

The broken circle is a modification of the straight one when the coupons split a projective
colour through `V_α ⊗ W`, `α` no integer. Without surgery the closed diagram with two coupons
presents it. For the colour
`V_γ`, typical, broken through any `V_α ⊗ W` its value is `d(γ)`, also for an integral class.

## Main results

* `Canon.ModifiedStrand.isLocalModification_brokenTriple`
* `Canon.ModifiedStrand.presents_brokenTriple`
* `Canon.ModifiedStrand.exists_isLocalModification_value`
-/

noncomputable section

open Set Real CategoryTheory MonoidalCategory Canon.SlicedTangle
open scoped Manifold ContDiff

namespace Canon.ModifiedStrand

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {P V W : UnrolledWeightModule r}
  (f : CouponColour (UnrolledWeightModule r) [(P, true)] [(V, true), (W, true)])
  (g : CouponColour (UnrolledWeightModule r) [(V, true), (W, true)] [(P, true)])
  (d d' : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

/-- The two circles are related by a modification. -/
theorem isLocalModification_brokenTriple {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    {W : UnrolledWeightModule r}
    (f : CouponColour (UnrolledWeightModule r) [(P, true)]
      [(highestWeightModule r α, true), (W, true)])
    (g : CouponColour (UnrolledWeightModule r) [(highestWeightModule r α, true), (W, true)]
      [(P, true)])
    (hfg : f ≫ g = 𝟙 _) (hproj : Projective P) (hP : weightDegree d P)
    (hV : weightDegree d' (highestWeightModule r α)) (hW : weightDegree (d - d') W) :
    (straightTriple d P).IsLocalModification (brokenTriple f g d d').graph
      (brokenTriple f g d d').omega :=
  ⟨P, W, α, f, g, chart, hproj, hα, hfg, isLocalDiffeomorphAt_chart, injective_chart,
    isOrientationPreserving_chart, fun c => c.elim0, strandsAlong_straight_box P,
    ⟨strandsAlong_broken_box f g, strandsAlong_broken_outside f g, couponsAlong_brokenGraph f g⟩,
    ⟨rfl, isCompatible_brokenTriple f g d d' hP hV hW⟩, exists_pullback_eq f g d d'⟩

/-- The closed diagram with the two coupons, without surgery component. -/
def diagram : SurgeryRibbonDiagram r :=
  ⟨0, (inserted (P := (Sum.inr P : Fin 0 ⊕ UnrolledWeightModule r)) (V := Sum.inr V)
      (W := Sum.inr W) (GraphCoupon.mk (n := 0) f) (GraphCoupon.mk (n := 0) g)).closeUp,
    fun j => j.elim0⟩

/-- Colouring leaves the diagram with the colours of the graph. -/
lemma colour_diagram (c : Fin 0 → UnrolledWeightModule r) :
    (diagram f g).colour c = (inserted f g).closeUp := by
  apply SlicedTangle.ext
  simp [diagram, inserted, SurgeryRibbonDiagram.colour, SlicedTangle.mapColours,
    Slice.mapColours, Generator.mapColours, SurgeryRibbonDiagram.colourCoupon,
    SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight, Slice.whisker,
    SlicedTangle.ofGenerator, TangleEnd.flip]
  constructor <;> exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

lemma map_drawn {κ κ' : Type*} (h : κ → κ') (a : κ) (c : ℝ → EuclideanSpace ℝ (Fin 3))
    (s : Set ℝ) : Prod.map h _root_.id '' drawn a c s = drawn (h a) c s := by
  rw [drawn, drawn, image_image]
  rfl

/-- Without surgery the diagram presents the broken circle. -/
theorem presents_brokenTriple (g₀ : Fin 0 → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (diagram f g).Presents (brokenTriple f g d d') g₀ SurgeryExamples.emptyLink := by
  refine ⟨Equiv.refl (Fin 0), graph f g ⟨0, left_mem_Icc.2 zero_le_one⟩, fun i => i.elim0,
    _root_.id, fun i => i.elim0,
    SurgeryRibbonDiagram.Draws.depicts ⟨rfl, isPlaneFramed_graph f g, fun i => i.elim0, ?_, ?_⟩,
    ⟨Link.isOpenTubeFamily_of_numComponents_eq_zero rfl _, fun i => i.elim0⟩,
    Link.isSurgeryGluing_id_of_numComponents_eq_zero rfl _ _, ?_, fun i => i.elim0⟩
  · refine Eq.trans (union_eq_right.2 ?_) ?_
    · rintro q ⟨i, -⟩
      exact i.elim0
    · simp only [diagram, drawnStrands_graph, drawnStrands_closeUp_legs, legs, closing,
        image_union, map_drawn]
  · rw [show (diagram f g).diagram.drawnCoupons = _ from
      (drawnCoupons_graph (P := (Sum.inr P : Fin 0 ⊕ UnrolledWeightModule r))
        (GraphCoupon.mk (n := 0) f) (GraphCoupon.mk (n := 0) g)
        ⟨0, left_mem_Icc.2 zero_le_one⟩).symm]
    simp only [EmbeddedRibbonGraph.drawnCoupons, ← range_comp]
    refine congrArg range (funext fun c => ?_)
    change Fin 2 at c
    fin_cases c <;> rfl
  · refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun i => i.elim0, fun _ => rfl,
      fun _ => rfl, fun c => ⟨_root_.id, contDiff_id, bijOn_id _, fun p _ => rfl, fun p _ => rfl⟩,
      fun i => i.elim0, fun i => ?_⟩
    change Fin 3 at i
    have hc := isPlaneCurve_arc i
    refine ⟨IntervalReparam.id, fun p => tangentMap (𝓡 3) (𝓡 3) toSphereThree
      (planeBand p.1 (arc i) p.2), fun t _ => rfl, ?_, fun u hu t ht => ⟨rfl, ?_⟩,
      fun t _ => ⟨rfl, rfl⟩, fun u hu t _ => ?_⟩
    · exact ((contMDiff_toSphereThree.contMDiff_tangentMap (m := ∞) (by simp)).comp
        hc.contMDiff_planeBand).contMDiffOn
    · exact ((graph f g ⟨u, hu⟩).map contMDiff_toSphereThree toSphereThree_injective
        mfderiv_toSphereThree_injective).independent_edge i t ht
    · have h0 := factor_pos (left_mem_Icc.2 zero_le_one) (hc.deriv_ne_zero t)
      refine ⟨factor u (deriv (arc i) t) / factor 0 (deriv (arc i) t),
        div_pos (factor_pos hu (hc.deriv_ne_zero t)) h0, ?_⟩
      show mfderiv (𝓡 3) (𝓡 3) toSphereThree (arc i t)
          (factor u (deriv (arc i) t) • planeFraming (deriv (arc i) t)) =
        _ • mfderiv (𝓡 3) (𝓡 3) toSphereThree (arc i t)
          (factor 0 (deriv (arc i) t) • planeFraming (deriv (arc i) t))
      set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓡 3) (𝓡 3) toSphereThree (arc i t)
      show L (factor u (deriv (arc i) t) • planeFraming (deriv (arc i) t)) =
        (factor u (deriv (arc i) t) / factor 0 (deriv (arc i) t)) •
          L (factor 0 (deriv (arc i) t) • planeFraming (deriv (arc i) t))
      rw [map_smul, map_smul, smul_smul, div_mul_cancel₀ _ h0.ne']

/-- The strand cut open evaluates to the product of the coupons. -/
lemma cutEndomorphism_inserted : cutEndomorphism (inserted f g) =
    (ρ_ P).inv ≫ (f ≫ g) ≫ (ρ_ P).hom := by
  change (ρ_ P).inv ≫ (𝟙 _ ≫ Slice.eval _root_.id (fun _ _ b => b) ⟨[], .coupon f, []⟩ ≫
    𝟙 _ ≫ Slice.eval _root_.id (fun _ _ b => b) ⟨[], .coupon g, []⟩ ≫ 𝟙 _) ≫ (ρ_ P).hom = _
  simp only [Slice.eval, padEnds, Generator.eval, Generator.src, Generator.tgt,
    List.nil_append, List.cons_append, tensorList_cons, tensorList_nil,
    tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp only [endObject, signedObject]
  monoidal

/-- The trivial module has degree zero. -/
lemma weightDegree_lineModule_zero :
    weightDegree (0 : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (lineModule r 0) := by
  intro μ hμ
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  let v : ℂ := x
  have h : μ * v = 0 :=
    (UnrolledQuantumGroup.mem_weightSpace.1 hx).symm.trans
      (show (Algebra.ofId ℂ (Module.End ℂ ℂ)) (UnrolledQuantumGroup.lineCharacter r 0
        UnrolledQuantumGroup.H) v = 0 by simp [UnrolledQuantumGroup.lineCharacter])
  rw [(mul_eq_zero.1 h).resolve_right hx0]
  rfl

/-- A circle of typical colour `V_γ` has, for every `α` that is no integer, a modification
through `V_α`, with value `d(γ)` if `r` is not divisible by `4`. -/
theorem exists_isLocalModification_value {α γ : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    (hγ : γ ∈ typicalParameters r) :
    ∃ G hG ω', (straightTriple (QuotientAddGroup.mk (γ + r - 1))
        (highestWeightModule r γ)).IsLocalModification G ω' ∧
      (¬ 4 ∣ r → ColouredTriple.IsCGPInvariant ⟨GreatCircle.sphereManifold, G, hG, ω'⟩
        (modifiedDim r γ)) := by
  set P := highestWeightModule r γ
  set V := highestWeightModule r α
  set d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := QuotientAddGroup.mk (γ + r - 1)
  set d' : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := QuotientAddGroup.mk (α + r - 1)
  have hd : weightDegree d P := weightDegree_highestWeightModule
    (congrArg QuotientAddGroup.mk (by simp [UnrolledQuantumGroup.hwWeight]))
  have hd' : weightDegree d' V := weightDegree_highestWeightModule
    (congrArg QuotientAddGroup.mk (by simp [UnrolledQuantumGroup.hwWeight]))
  have hproj : Projective P := projective_of_iso_typical hγ (Iso.refl _)
  obtain ⟨f₀, g₀, h₀⟩ := exists_splitting_of_projective α P
  have hW : weightDegree (d - d') (Vᘁ ⊗ P) := by
    have h := weightDegree_tensor (weightDegree_rightDual hd') hd
    rwa [show -d' + d = d - d' by abel] at h
  let f : CouponColour (UnrolledWeightModule r) [(P, true)] [(V, true), (Vᘁ ⊗ P, true)] :=
    (ρ_ P).hom ≫ f₀ ≫ V ◁ (ρ_ (Vᘁ ⊗ P)).inv
  let g : CouponColour (UnrolledWeightModule r) [(V, true), (Vᘁ ⊗ P, true)] [(P, true)] :=
    (V ◁ (ρ_ (Vᘁ ⊗ P)).hom) ≫ g₀ ≫ (ρ_ P).inv
  have hfg : f ≫ g = 𝟙 _ := by
    show ((ρ_ P).hom ≫ f₀ ≫ V ◁ (ρ_ (Vᘁ ⊗ P)).inv) ≫
      (V ◁ (ρ_ (Vᘁ ⊗ P)).hom) ≫ g₀ ≫ (ρ_ P).inv = 𝟙 (P ⊗ 𝟙_ (UnrolledWeightModule r))
    rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      ← Category.assoc f₀, h₀, Category.id_comp, Iso.hom_inv_id]
  refine ⟨(brokenTriple f g d d').graph, rfl, (brokenTriple f g d d').omega,
    isLocalModification_brokenTriple d d' hα f g hfg hproj hd hd' hW, fun hr => ?_⟩
  refine ⟨isCompatible_brokenTriple f g d d' hd hd' hW, hr, diagram f g,
    Fin.elim0, SurgeryExamples.emptyLink, Fin.elim0, modifiedDim r γ,
    presents_brokenTriple f g d d' _,
    ⟨⟨_, presents_brokenTriple f g d d' _⟩, Or.inr ⟨rfl, .inr (0 : Fin 3), hproj⟩⟩,
    ⟨fun i => i.elim0, ?_⟩, ?_⟩
  · refine ⟨fun _ => modifiedDim r γ, fun c _ => ⟨projectiveTrace r,
      isModifiedTrace_projectiveTrace, fun β hβ h => projectiveTrace_highestWeightModule hβ h,
      P, hproj, inserted f g, ?_, ?_⟩, ?_⟩
    · rw [show (diagram f g).colour c = _ from colour_diagram f g c]
      exact Relation.EqvGen.refl _
    · have hT : cutEndomorphism (inserted f g) = 𝟙 P := by
        refine (cutEndomorphism_inserted f g).trans ?_
        refine (congrArg (fun x => (ρ_ P).inv ≫ x ≫ (ρ_ P).hom) hfg).trans ?_
        exact (congrArg ((ρ_ P).inv ≫ ·) (Category.id_comp _)).trans (ρ_ P).inv_hom_id
      rw [hT]
      exact (projectiveTrace_highestWeightModule hγ _).symm
    · have : IsEmpty (Fin (diagram f g).numSurgery) := Fin.isEmpty'
      rw [Fintype.piFinset_of_isEmpty, Finset.univ_unique, Finset.sum_singleton,
        Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  · have hn : SurgeryExamples.emptyLink.sigmaPos = 0 ∧ SurgeryExamples.emptyLink.sigmaNeg = 0 := by
      have h (Q : QuadraticForm ℝ (Fin 0 → ℝ)) : sigPos Q = 0 :=
        Nat.le_zero.1 ((sigPos_le_finrank Q).trans (by simp))
      exact ⟨h _, h _⟩
    rw [SpatialFramedLink.normalizedValue, hn.1, hn.2]
    simp

end Canon.ModifiedStrand

end
