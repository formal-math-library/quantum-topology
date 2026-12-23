import Canon.Other.Proofs.Lemmas.TQFT.Surface.MobiusEuler
import Canon.Other.Proofs.Lemmas.TQFT.Surface.UnorientedComponents

/-!
# Connected surfaces with crosscaps

A connected oriented surface glued to folded cylinders is connected, has one sheet if a circle is
folded by a half turn, and has the sum of the Euler characteristics.

## Main results

* `UnorientedBordism.connectedSpace_comp_of_meets`, `UnorientedBordism.hasEulerChar_comp`;
* `connectedSpace_fold_comp`, `subsingleton_sheetFibre_fold_comp`, `hasEulerChar_fold_comp`;
* `hasEulerChar_fold_sum`.
-/

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Real

noncomputable section

namespace Canon.UnorientedBordism

variable {X Y Z : ClosedManifold 1} (W : UnorientedBordism X Y) (V : UnorientedBordism Y Z)

/-- A bordism whose components all reach the outgoing end, glued to a connected one, is
connected. -/
theorem connectedSpace_comp_of_meets [ConnectedSpace V.carrier]
    (h : ∀ w, ∃ y, W.outCollar (y, 0) ∈ connectedComponent w) :
    ConnectedSpace (W.comp V).carrier := by
  let G := W.gluing V
  obtain ⟨v₀⟩ : Nonempty V.carrier := inferInstance
  have hV : range G.inr ⊆ connectedComponent (G.inr v₀) :=
    (isPreconnected_range G.continuous_inr).subset_connectedComponent (mem_range_self v₀)
  refine connectedSpace_iff_connectedComponent.2 ⟨G.inr v₀, eq_univ_of_forall fun p ↦ ?_⟩
  rcases G.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨v, rfl⟩
  · obtain ⟨y, hy⟩ := h w
    have h0 : G.inl (W.outCollar (y, 0)) = G.inr (V.inCollar (y, 0)) :=
      G.inl_eq_inr_iff.2 ⟨y, rfl, rfl⟩
    exact connectedComponent_eq (hV (mem_range_self (V.inCollar (y, 0)))) ▸
      (isPreconnected_connectedComponent.image _ G.continuous_inl.continuousOn
        ).subset_connectedComponent ⟨_, hy, h0⟩ ⟨w, mem_connectedComponent, rfl⟩
  · exact hV (mem_range_self v)

/-- Two connected bordisms glued along a nonempty manifold make a connected one. -/
theorem connectedSpace_comp [ConnectedSpace W.carrier] [ConnectedSpace V.carrier]
    (y : Y.carrier) : ConnectedSpace (W.comp V).carrier :=
  connectedSpace_comp_of_meets W V fun w ↦ ⟨y, by simp⟩

/-- The Euler characteristics of glued bordisms add up. -/
theorem hasEulerChar_comp {a b : ℤ} (ha : HasEulerChar W.carrier a)
    (hb : HasEulerChar V.carrier b) : HasEulerChar (W.comp V).carrier (a + b) := by
  let G := W.gluing V
  have : T2Space G.Space := inferInstanceAs (T2Space (W.comp V).carrier)
  have hM : ∀ T : Set Y.carrier, IsClopen T → HasEulerChar T 0 := fun T hT ↦ by
    obtain ⟨m, ⟨φ⟩⟩ := TQFT.exists_circlePower_diffeomorph_unoriented Y
    exact (TQFT.hasEulerChar_clopen (TQFT.circlePower m).manifold
      (hT.preimage φ.toHomeomorph.continuous)).of_homeomorph (preimageHomeomorph φ.toHomeomorph T)
  refine (TQFT.hasEulerChar_gluing_clopen G hM isClopen_univ ?_ ?_).of_homeomorph
    (Homeomorph.Set.univ _)
  · exact ha.of_homeomorph (Homeomorph.Set.univ _).symm
  · exact hb.of_homeomorph (Homeomorph.Set.univ _).symm

end Canon.UnorientedBordism

namespace Canon.TQFT

open Canon.Manifold (intervalFlip intervalFlip_intervalFlip coe_intervalFlip_apply)

variable {X Y : ClosedManifold 1} (ν : X.FreeInvolution) (V : UnorientedBordism X Y)

/-- Folded cylinders glued to a connected surface make a connected surface. -/
theorem connectedSpace_fold_comp [ConnectedSpace V.carrier] :
    ConnectedSpace (ν.foldBordism.comp V).carrier := by
  let G := ν.foldBordism.gluing V
  obtain ⟨v₀⟩ : Nonempty V.carrier := inferInstance
  have hV : range G.inr ⊆ connectedComponent (G.inr v₀) :=
    (isPreconnected_range G.continuous_inr).subset_connectedComponent (mem_range_self v₀)
  refine connectedSpace_iff_connectedComponent.2
    ⟨G.inr v₀, eq_univ_of_forall fun p ↦ ?_⟩
  rcases G.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨v, rfl⟩
  · obtain ⟨⟨x, t⟩, rfl⟩ := ν.surjective_fold w
    have hline : Continuous fun r : Icc (0 : ℝ) 1 ↦ G.inl (ν.fold (x, r)) :=
      G.continuous_inl.comp (ν.continuous_fold.comp (continuous_const.prodMk continuous_id))
    have h0 : G.inl (ν.fold (x, ⟨0, by norm_num⟩)) = G.inr (V.inCollar (x, 0)) :=
      G.inl_eq_inr_iff.2 ⟨x, (ν.collar_zero x).symm, rfl⟩
    exact connectedComponent_eq (hV (mem_range_self (V.inCollar (x, 0)))) ▸
      (isPreconnected_range hline).subset_connectedComponent ⟨_, h0⟩ ⟨t, rfl⟩
  · exact hV (mem_range_self v)

/-- A circle folded by a half turn leaves one sheet over its component. -/
theorem subsingleton_sheetFibre_fold_comp [ConnectedSpace V.carrier]
    {e : Circle → X.carrier} (he : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ e)
    (heν : ∀ z, e (Circle.exp π * z) = ν.toDiffeomorph (e z))
    (c : ConnectedComponents (ν.foldBordism.comp V).carrier) :
    ((ν.foldBordism.comp V).sheetBase ⁻¹' {c}).Subsingleton := by
  let G := ν.foldBordism.gluing V
  let C := Circle × Icc (0 : ℝ) 1
  let U : Opens C := ⟨{a | 0 < (a.2 : ℝ) ∧ (a.2 : ℝ) < 1},
    (isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_snd)).inter
      (isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd))⟩
  let T : C ≃ₘ^∞⟮collarModel 1, collarModel 1⟯ C := circleHalfTurn.turn
  have hTU : ∀ a : U, T a.1 ∈ U := fun a ↦ by
    obtain ⟨h₀, h₁⟩ := a.2
    refine ⟨?_, ?_⟩
    · show 0 < ((intervalFlip a.1.2 : Icc (0 : ℝ) 1) : ℝ)
      rw [coe_intervalFlip_apply]
      linarith
    · show ((intervalFlip a.1.2 : Icc (0 : ℝ) 1) : ℝ) < 1
      rw [coe_intervalFlip_apply]
      linarith
  let νU : U → U := fun a ↦ ⟨T a.1, hTU a⟩
  have hTν : ∀ a : C, (e (T a).1, (T a).2) = ν.turn (e a.1, a.2) := fun a ↦
    Prod.ext (heν a.1) rfl
  let g : U → (ν.foldBordism.comp V).carrier := fun a ↦ G.inl (ν.fold (e a.1.1, a.1.2))
  have hg : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ g := fun a ↦ by
    have ha : ν.fold (e a.1.1, a.1.2) ∈ G.away₁ := fun ⟨x, hx⟩ ↦ by
      obtain ⟨h₀, h₁⟩ := a.2
      rcases ν.fold_eq_fold_iff.1 ((ν.collar_zero x).symm.trans hx) with h | h
      · exact h₀.ne' (congrArg (fun q : X.carrier × Icc (0 : ℝ) 1 ↦ (q.2 : ℝ)) h)
      · refine h₁.ne ?_
        have h' := congrArg (fun q : X.carrier × Icc (0 : ℝ) 1 ↦ (q.2 : ℝ)) h
        simpa [ClosedManifold.FreeInvolution.turn, coe_intervalFlip_apply] using h'
    exact (((U.isLocalDiffeomorph_val a).comp _ _ ((he a.1.1).prodMap
      ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph a.1.2))).comp _ _
        (ν.isLocalDiffeomorph_fold _)).comp _ _ (G.isLocalDiffeomorphAt_inl ha)
  have hgν : g ∘ νU = g := funext fun a ↦ congrArg G.inl
    ((congrArg ν.fold (hTν a.1)).trans (ν.fold_turn (e a.1.1, a.1.2)))
  let o := ManifoldOrientation.restrict circle.cylinderOrientation U
  have hrev : IsOrientationReversing circle.cylinderOrientation circle.cylinderOrientation T := by
    have h := (isOrientationPreserving_circle_mul (Circle.exp π)).prodMap
      isOrientationReversing_intervalFlip
      ((contMDiff_mul_left (n := ∞) (I := 𝓡 1) (a := Circle.exp π)).mdifferentiable (by simp))
      (intervalFlip.mdifferentiable (by simp))
    show IsOrientationPreserving _ (-(circle.orientation.prod (ManifoldOrientation.Icc 0 1))) T
    rw [ManifoldOrientation.neg_prod_right]
    exact h
  have hνd : MDifferentiable (collarModel 1) (collarModel 1) νU := fun a ↦
    ((U.isLocalDiffeomorph_val (νU a)).of_comp
      ((T.continuous.comp continuous_subtype_val).subtype_mk hTU).continuousAt
      ((U.isLocalDiffeomorph_val (n := ∞) a).comp _ _ (T.isLocalDiffeomorph _))
      ).mdifferentiableAt (by simp)
  have hor : IsOrientationReversing o o νU := fun a ↦ by
    have hval : ∀ b : U, MDifferentiableAt (collarModel 1) (collarModel 1) Subtype.val b := fun b ↦
      (U.isLocalDiffeomorph_val (n := ∞) b).mdifferentiableAt (by simp)
    refine PreservesOrientationAt.of_comp_left
      (isOrientationPreserving_neg_neg_iff.2
        (ManifoldOrientation.isOrientationPreserving_restrict circle.cylinderOrientation U) _) ?_
      (hval _) (hνd a)
    show PreservesOrientationAt o (-circle.cylinderOrientation) (T ∘ Subtype.val) a
    exact PreservesOrientationAt.comp (hrev a.1)
      (ManifoldOrientation.isOrientationPreserving_restrict circle.cylinderOrientation U a)
      (T.mdifferentiable (by simp) _) (hval a)
  have hU : IsPreconnected (U : Set C) := by
    have hI : IsPreconnected {t : Icc (0 : ℝ) 1 | 0 < (t : ℝ) ∧ (t : ℝ) < 1} :=
      (IsInducing.subtypeVal.isPreconnected_image).1 (by
        convert isPreconnected_Ioo (a := (0 : ℝ)) (b := 1) using 1
        ext r
        exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ht, fun hr ↦ ⟨⟨r, hr.1.le, hr.2.le⟩, hr, rfl⟩⟩)
    convert (isPreconnected_univ (α := Circle)).prod hI using 1
    ext a
    exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hU
  have := connectedSpace_fold_comp ν V
  let a₀ : U := ⟨((1 : Circle), ⟨1 / 2, by norm_num, by norm_num⟩), by norm_num, by norm_num⟩
  obtain rfl : c = ConnectedComponents.mk (g a₀) := Subsingleton.elim _ _
  exact (ν.foldBordism.comp V).subsingleton_sheetFibre o hg hνd hor hgν a₀

/-- The Euler characteristics of folded cylinders and of a surface glued to them add up. -/
theorem hasEulerChar_fold_comp {a b : ℤ} (ha : HasEulerChar ν.Space a)
    (hb : HasEulerChar V.carrier b) : HasEulerChar (ν.foldBordism.comp V).carrier (a + b) :=
  UnorientedBordism.hasEulerChar_comp _ V ha hb

/-- The Euler characteristics of folded cylinders of a disjoint union add up. -/
theorem hasEulerChar_fold_sum {X' : ClosedManifold 1} (ν' : X'.FreeInvolution) {a b : ℤ}
    (ha : HasEulerChar ν.Space a) (hb : HasEulerChar ν'.Space b) :
    HasEulerChar (ν.sum ν').Space (a + b) := by
  obtain ⟨Φ, -⟩ := ν.isEquivalent_foldBordism_sum ν'
    (Diffeomorph.sumEmpty (𝓡 1) (ClosedManifold.empty 1).carrier ∞).symm
  exact (ha.sum hb).of_homeomorph Φ.toHomeomorph.symm

end Canon.TQFT
