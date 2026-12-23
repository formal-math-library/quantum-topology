import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.TwistStep
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingStepInertia
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.BlowUp
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Comparison
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.ComparisonFormula
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.KirbyLift
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.TwistClass

/-!
# Surgeries that differ by a unit circle step

Away from the circle the step is a full twist, which takes meridians of the components kept to
meridians, so their degrees agree. The two graphs are moved off the wall of the twist and the
circle is blown down beside the other components, for the factor `Δ±` of its sign.

## Main results

* `Canon.SphereSurgery.exists_compares_of_isUnitCircleStep`
-/

noncomputable section

open CategoryTheory Set Function Filter
open scoped Manifold ContDiff Topology Real

namespace Canon

open UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma isClosed_twistWall : IsClosed twistWall :=
  (isClosed_eq (f := fun p : E3 => p 0 ^ 2 + p 1 ^ 2) (by fun_prop) continuous_const).inter
    (isClosed_le (f := fun p : E3 => |p 2|) (by fun_prop) continuous_const)

private lemma isLocalDiffeomorphAt_fullTwist (k : ℤ) {x : E3} (hx : x ∉ twistWall) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fullTwist k) x :=
  isLocalDiffeomorphAt_of_bijective_mfderiv isClosed_twistWall.isOpen_compl
    (fun y hy => (contDiffAt_fullTwist k hy).contMDiffAt.contMDiffWithinAt) hx (by
      rw [mfderiv_eq_fderiv]
      exact ⟨fderiv_fullTwist_injective k hx, LinearMap.surjective_of_injective
        (f := (fderiv ℝ (fullTwist k) x).toLinearMap) (fderiv_fullTwist_injective k hx)⟩)

private lemma preservesOrientationAt_fullTwist (k : ℤ) {x : E3} (hx : x ∉ twistWall) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) (fullTwist k) x := by
  have hd : differential (𝓡 3) (𝓡 3) (fullTwist k) x = fderiv ℝ (fullTwist k) x :=
    mfderiv_eq_fderiv
  show PreservesOrientation (differential (𝓡 3) (𝓡 3) (fullTwist k) x).toLinearMap
    (euclideanOrientation 3) (euclideanOrientation 3)
  rw [hd]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  show 0 < (fderiv ℝ (fullTwist k) x).det
  rw [det_fderiv_fullTwist k hx]
  exact one_pos

variable {r : ℕ} [r.AtLeastTwo]

/-- Graphs isotopic beside a link in all colours have the same value with coloured loops. -/
private lemma SpaceRibbonGraph.valueWithLoops_congr {G R : SpaceRibbonGraph r}
    {L : FramedLink (𝓡 3) E3} (hG : Disjoint L.image G.1.image) (hR : Disjoint L.image R.1.image)
    (h : ∀ c hd, (G.withLoops L c hd).IsIsotopic (R.withLoops L c hR))
    (Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ) :
    G.valueWithLoops L Ω = R.valueWithLoops L Ω := by
  simp only [SpaceRibbonGraph.valueWithLoops, dif_pos hG, dif_pos hR]
  exact Finset.sum_congr rfl fun c _ =>
    congrArg _ (SpaceRibbonGraph.value_eq_value_of_isIsotopic (h c hG))

namespace SphereSurgery

variable {A B : SphereSurgery}

/-- Along a unit circle step the degrees of the components kept agree: off the wall the twist
carries meridians to meridians. -/
private theorem degree_eq_of_isUnitCircleStep
    (h : A.link.IsUnitCircleStep A.glue B.link B.glue)
    {e : Option (Fin B.link.numComponents) ≃ Fin A.link.numComponents} {ε : ℤ}
    (htw : A.link.IsCircleTwistVia B.link e ε) {GA GB G' : SpaceRibbonGraph r}
    {θ : singularHomology 1 ↥G'.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {gA : Fin A.link.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {gB : Fin B.link.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hA : (G'.sphereTriple θ).IsReadBy A.link A.glue GA gA)
    (hB : (G'.sphereTriple θ).IsReadBy B.link B.glue GB gB) (k : Fin B.link.numComponents) :
    gA (e (some k)) = gB k := by
  obtain ⟨e', ε', -, hc', hn', hk', -, -, hC⟩ := h
  have h0 : e' none = e none := by
    obtain ⟨t, ht⟩ : HopfPair.horizontalCircle 0 ∈ range (A.link.curve (e none)) := by
      rw [htw.1]
      exact SurgeryExamples.range_horizontalCircle.subset ⟨0, rfl⟩
    exact ((A.link.eq_imp _ _ t 0 (ht.trans (congrFun hc' 0).symm)).1).symm
  obtain rfl : ε' = ε := hn'.symm.trans (h0 ▸ htw.2.1)
  obtain ⟨i, hi⟩ : ∃ i, i = e (some k) := ⟨_, rfl⟩
  have hek : e' (some k) = i := hi.symm ▸ (A.link.eq_imp _ _ 0 0
    (fullTwist_injective _ ((hk' k 0).2.1.symm.trans (htw.2.2 k 0).2.1))).1
  rw [← hi]
  have hik : ∀ t, A.link.curve i t ∉ twistWall ∧
      B.link.curve k t = fullTwist (-ε') (A.link.curve i t) := fun t =>
    hek ▸ ⟨(hk' k t).1, (hk' k t).2.1⟩
  -- a neighbourhood of the component on which the exterior maps differ by the twist
  obtain ⟨C, hCc, hCi, hCW⟩ := exists_compact_between
    ((A.link.periodic i).compact_of_continuous one_ne_zero (A.link.smooth i).continuous)
    isClosed_twistWall.isOpen_compl (by rintro _ ⟨t, rfl⟩; exact (hik t).1)
  obtain ⟨ψ, -, hψB, hψ⟩ := hC C hCc (Set.disjoint_left.2 fun x hx => hCW hx)
  obtain ⟨V, hV, hBV, hψV⟩ := eventually_nhdsSet_iff_exists.1 hψB
  let N := interior C ∩ (twistWallᶜ ∩ fullTwist (-ε') ⁻¹' (V ∩ GB.1.imageᶜ))
  have hft : ContinuousOn (fullTwist (-ε')) twistWallᶜ := fun x hx =>
    (contDiffAt_fullTwist _ hx).continuousAt.continuousWithinAt
  have hN : IsOpen N := isOpen_interior.inter (hft.isOpen_inter_preimage
    isClosed_twistWall.isOpen_compl (hV.inter GB.1.isCompact_image.isClosed.isOpen_compl))
  have hBk : ∀ t, B.link.curve k t ∈ B.link.toLink.image := fun t => mem_iUnion.2 ⟨k, t, rfl⟩
  have hiN : ∀ t, A.link.curve i t ∈ N := fun t =>
    ⟨hCi ⟨t, rfl⟩, (hik t).1, by
      show fullTwist (-ε') _ ∈ V ∩ GB.1.imageᶜ
      rw [← (hik t).2]
      exact ⟨hBV (hBk t), Set.disjoint_left.1 hB.disjoint (hBk t)⟩⟩
  obtain ⟨γ, hγ⟩ := A.tubes.1.exists_isMeridianLoop_union GA.1.isCompact_image.isClosed
    hA.disjoint i
  obtain ⟨γ', hγ', -⟩ := hγ.exists_avoiding hN.isClosed_compl fun t _ => not_not_intro (hiN t)
  have hγN : ∀ w, (γ' w : E3) ∈ N := fun w => not_not.1 fun hn => (γ' w).2 (.inr hn)
  have hγoff : ∀ w, (γ' w : E3) ∉ A.link.toLink.image ∪ GA.1.image := fun w hn =>
    (γ' w).2 (.inl hn)
  have hoff : ∀ y ∈ N, y ∉ A.link.toLink.image →
      fullTwist (-ε') y ∉ B.link.toLink.image ∪ GB.1.image := by
    rintro y hy hyA (hyB | hyG)
    · obtain ⟨j, t, hjt⟩ := mem_iUnion.1 hyB
      rw [(hk' j t).2.1] at hjt
      exact hyA (fullTwist_injective _ hjt ▸ mem_iUnion.2 ⟨e' (some j), t, rfl⟩)
    · exact hy.2.2.2 hyG
  -- the twisted meridian
  let γB : C(Circle, ↥(B.link.toLink.image ∪ GB.1.image)ᶜ) :=
    ⟨fun w => ⟨fullTwist (-ε') (γ' w), hoff _ (hγN w) fun hn => hγoff w (.inl hn)⟩,
      (hft.comp_continuous (continuous_subtype_val.comp γ'.continuous)
        fun w => (hγN w).2.1).subtype_mk _⟩
  obtain ⟨φ, hl, hinj, ho, hax, ⟨s, hs, hsc, hsa⟩, hw⟩ := id hγ'
  have haxis : ∀ z : ℝ, φ !₂[0, 0, z] = A.link.curve i (s z) := fun z => (hsa z).2
  have hφN : ∀ x, φ x ∈ N := fun x => by
    by_cases hx : x 0 = 0 ∧ x 1 = 0
    · rw [show x = !₂[0, 0, x 2] by ext j; fin_cases j <;> simp [hx.1, hx.2], haxis]
      exact hiN _
    · exact not_not.1 fun hn => hx ((hax x).1 (.inr hn))
  have hγB : IsMeridianLoop (standardOrientation 3) (B.link.toLink.image ∪ GB.1.image)
      (B.link.curve k) univ γB := by
    refine ⟨fullTwist (-ε') ∘ φ, fun x => (hl x).comp (K := 𝓡 3) (P := E3)
      (isLocalDiffeomorphAt_fullTwist _ (hφN x).2.1), (fullTwist_injective _).comp hinj,
      fun x => PreservesOrientationAt.comp (preservesOrientationAt_fullTwist _ (hφN x).2.1) (ho x)
        ((isLocalDiffeomorphAt_fullTwist _ (hφN x).2.1).mdifferentiableAt (by simp))
        ((hl x).mdifferentiableAt (by simp)), fun x => ⟨fun hm => ?_, fun hx => ?_⟩,
      ⟨s, hs, hsc, fun z => ⟨mem_univ _, ?_⟩⟩, fun w => congrArg (fullTwist (-ε')) (hw w)⟩
    · by_contra hx
      exact hoff _ (hφN x) (fun hn => hx ((hax x).1 (.inl (.inl hn)))) hm
    · show fullTwist (-ε') (φ x) ∈ _
      rw [show x = !₂[0, 0, x 2] by ext j; fin_cases j <;> simp [hx.1, hx.2], haxis,
        ← (hik _).2]
      exact .inl (hBk _)
    · show fullTwist (-ε') (φ _) = _
      rw [haxis, ← (hik _).2]
  obtain ⟨j, hj⟩ := ColouredTriple.exists_exteriorMap (X := G'.sphereTriple θ) A.gluing
    hA.disjoint hA.carried
  let ι : C(↥(A.link.toLink.image ∪ GA.1.image ∪ Nᶜ)ᶜ, ↥(A.link.toLink.image ∪ GA.1.image)ᶜ) :=
    ContinuousMap.inclusion (compl_subset_compl.2 subset_union_left)
  have hγA := hγ'.restrict subset_union_left (fun t _ => .inl (mem_iUnion.2 ⟨i, t, rfl⟩)) ι
    fun _ => rfl
  rw [hA.degree i (ι.comp γ') (j.comp (ι.comp γ')) hγA fun w => hj _,
    hB.degree k γB (j.comp (ι.comp γ')) hγB fun w => (hj _).trans ?_]
  have h1 := (hψ _ (interior_subset (hγN w).1) fun hn => hγoff w (.inl hn)).2
  rw [hψV _ (hγN w).2.2.1] at h1
  exact h1.symm

/-- Surgeries that differ by a unit circle step compare by `Δ±` of the sign of the circle, one
direction by it and the other by its inverse. -/
theorem exists_compares_of_isUnitCircleStep (hr : ¬ 4 ∣ r)
    (h : A.link.IsUnitCircleStep A.glue B.link B.glue) :
    ∃ c : ℂ, c ≠ 0 ∧ A.Compares B r c ∧ B.Compares A r c⁻¹ ∧
      c * B.normalisation r = A.normalisation r := by
  classical
  obtain ⟨e, ε, hε, -, htw, hk, htr⟩ := h.exists_transfer (r := r) A.isGluedBy B.isGluedBy
  set c : ℂ := if ε = 1 then deltaPlus r else deltaMinus r with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef]
    split_ifs
    exacts [deltaPlus_ne_zero hr, deltaMinus_ne_zero hr]
  have key : A.Compares B r c := by
    intro GA GB G' θ gA gB ΩA ΩB hθ _ hA hB ha _ kA kB
    obtain ⟨_, RB, dA, dB, φ, rfl, hφ, hW, hcar, hisoA, hisoB⟩ :=
      htr GA GB G'.inSphere hA.disjoint hB.disjoint hA.carried hB.carried
    have dGA : Disjoint A.link.toFramedLink.image GA.1.image := by
      rw [A.link.toFramedLink_image_eq]; exact hA.disjoint
    have dGB : Disjoint B.link.toFramedLink.image GB.1.image := by
      rw [B.link.toFramedLink_image_eq]; exact hB.disjoint
    -- the other components and the circle
    let f : Fin B.link.numComponents ↪ Fin A.link.numComponents :=
      ⟨fun k => e (some k), fun a b hab => Option.some_inj.1 (e.injective hab)⟩
    let e₁ : Fin A.link.numComponents ≃ Fin B.link.numComponents ⊕ Fin 1 :=
      e.symm.trans ((Equiv.optionEquivSumPUnit.{0} _).trans
        ((Equiv.refl _).sumCongr finOneEquiv.symm))
    have he : ∀ k, e₁ (f k) = .inl k := fun k => by
      show Sum.map id _ (Equiv.optionEquivSumPUnit _ (e.symm (e (some k)))) = _
      rw [e.symm_apply_apply]
      rfl
    have he₀ : e₁ (e none) = .inr 0 := by
      simp [e₁, eq_iff_true_of_subsingleton]
    let L' := A.link.selectComponents f
    let U := A.link.selectComponents
      ⟨fun _ : Fin 1 => e none, fun _ _ _ => Subsingleton.elim _ _⟩
    have hband : ∀ i, A.link.toFramedLink.band i =
        Sum.elim L'.toFramedLink.band U.toFramedLink.band (e₁ i) := fun i => by
      obtain ⟨_ | k, rfl⟩ := e.surjective i
      · exact (congrArg (Sum.elim L'.toFramedLink.band U.toFramedLink.band) he₀).symm ▸ rfl
      · exact (congrArg (Sum.elim L'.toFramedLink.band U.toFramedLink.band) (he k)).symm ▸ rfl
    have hsplit := dA
    rw [FramedLink.image_eq_union (L₁ := L'.toFramedLink) (L₂ := U.toFramedLink) e₁ hband,
      disjoint_union_left] at hsplit
    let Ω₁ : Fin B.link.numComponents → UnrolledWeightModule r →₀ ℂ := fun k => ΩA (e (some k))
    let Ω₂ : Fin 1 → UnrolledWeightModule r →₀ ℂ := fun _ => ΩA (e none)
    have hΩ : ΩA = fun i => Sum.elim Ω₁ Ω₂ (e₁ i) := funext fun i => by
      obtain ⟨_ | k, rfl⟩ := e.surjective i
      · exact (congrArg (Sum.elim Ω₁ Ω₂) he₀).symm
      · exact (congrArg (Sum.elim Ω₁ Ω₂) (he k)).symm
    -- blow the circle down beside each colouring of the others
    have hterm : ∀ c₁ ∈ Fintype.piFinset fun k => (Ω₁ k).support,
        ((GA.moved φ).withLoops L'.toFramedLink c₁ hsplit.1).valueWithLoops U.toFramedLink Ω₂ =
          c * (RB.withLoops B.link.toFramedLink c₁ dB).value := fun c₁ hc₁ => by
      obtain ⟨θ₀, hθ₀, γ, hγ, hrel⟩ := A.exists_class_rest hθ hA (e none) f e₁ he he₀ hφ c₁
        (fun k => weightDegree_of_mem_support_of_isKirbyColour (kA (e (some k)))
          (Fintype.mem_piFinset.1 hc₁ k)) hsplit.1
      rw [htw.2.1] at hrel
      refine SpaceRibbonGraph.valueWithLoops_blowUp _ _ θ₀ hθ₀ ε hε U rfl (fun _ => htw.1) (fun _ =>
        htw.2.1) ?_ ?_ _
        (ha (e none)) γ (0 : Fin 1) hγ hrel Ω₂ fun _ => kA (e none)
      · refine Eq.subst (motive := fun S => Disjoint S twistWall)
          (SpaceRibbonGraph.image_withLoops (L := L'.toFramedLink) c₁ hsplit.1).symm ?_
        rw [L'.toFramedLink_image_eq]
        refine Disjoint.union_left (Set.disjoint_left.2 fun x hx => ?_) hW
        obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
        exact (hk k t).1
      · refine (SpatialFramedLink.isCarriedBy_toRibbonGraph L' B.link (Equiv.refl _)
          (fullTwist (-ε)) (fun k => ⟨.id, fun t => (hk k t).2.1.symm, ?_⟩) c₁).union hcar
          (hsplit.1.mono_left (FramedLink.image_toRibbonGraph L'.toFramedLink c₁).le)
          (dB.mono_left (FramedLink.image_toRibbonGraph B.link.toFramedLink _).le)
        have hfr : (fun t => fderiv ℝ (fullTwist (-ε)) (L'.curve k t) (L'.framing k t)) =
            B.link.framing k := funext fun t => (hk k t).2.2.symm
        rw [hfr]
        exact (B.link.isFraming k).homotopic_refl
    have hB₁ : GB.valueWithLoops B.link.toFramedLink ΩB =
        RB.valueWithLoops B.link.toFramedLink Ω₁ :=
      (SpaceRibbonGraph.valueWithLoops_eq_of_isKirbyColour hθ B.tubes B.gluing hB (Ω := Ω₁) (Ω' :=
        ΩB)
        (fun k => degree_eq_of_isUnitCircleStep h htw hA hB k ▸ kA (e (some k))) kB).symm.trans
        (SpaceRibbonGraph.valueWithLoops_congr dGB dB hisoB Ω₁)
    have hsum := SpaceRibbonGraph.valueWithLoops_eq_sum (G := GA.moved φ)
      (L := A.link.toFramedLink) (L₁ := L'.toFramedLink) (L₂ := U.toFramedLink)
      e₁ hband hsplit.1 hsplit.2 Ω₁ Ω₂
    have hA₁ := SpaceRibbonGraph.valueWithLoops_congr dGA dA hisoA ΩA
    have hA₂ : (GA.moved φ).valueWithLoops A.link.toFramedLink ΩA =
        (GA.moved φ).valueWithLoops A.link.toFramedLink fun i => Sum.elim Ω₁ Ω₂ (e₁ i) :=
      congrArg _ hΩ
    refine (hA₁.trans (hA₂.trans hsum)).trans ?_
    rw [hB₁, show RB.valueWithLoops B.link.toFramedLink Ω₁ = _ from dif_pos dB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₁ hc₁ => ?_
    refine (congrArg (_ * ·) (hterm c₁ hc₁)).trans ?_
    exact mul_left_comm _ c _
  refine ⟨c, hc, key, fun GB GA G' θ gB gA ΩB ΩA hθ hP hB hA hb ha kB kA => ?_, ?_⟩
  · rw [key GA GB G' θ gA gB ΩA ΩB hθ hP hA hB ha hb kA kB, inv_mul_cancel_left₀ hc]
  · obtain ⟨hp, hn⟩ := htw.sigma_eq hε
    rw [normalisation, normalisation, hp, hn, hcdef]
    rcases hε with rfl | rfl <;> norm_num <;> ring

end SphereSurgery

end Canon

end
