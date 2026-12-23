import Canon.Other.Proofs.Lemmas.Manifold.Graph.MeridianUnique
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Transfer
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.BoxPush
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.DoubleModification
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationGraph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationImage
import Canon.Other.Proofs.Lemmas.Topology.FirstCohomologyExtension

/-!
# A modification in two boxes

Two modifications of a compatible triple in disjoint boxes have a common modification: in each
box it is the one made there, its class is glued from theirs, and it is compatible, as a meridian
can be taken outside one of the two boxes.

## Main results

* `Canon.ColouredTriple.IsCompatible.of_agree`
* `Canon.ColouredTriple.IsModificationIn.exists_double`
-/

noncomputable section

open CategoryTheory Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

open UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r}

/-- A triple is compatible when about every point it covers, outside some closed set, it covers
what a compatible triple covers and has the same class there. -/
theorem IsCompatible.of_agree
    (h : ∀ x : X.manifold.carrier, ∃ (B : Set X.manifold.carrier)
      (H : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (𝓡 3) X.manifold.carrier) (hH : H.numEnds = 0)
      (ω' : singularHomology 1 ↥H.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      IsClosed B ∧ x ∉ B ∧ IsCompatible ⟨X.manifold, H, hH, ω'⟩ ∧
        X.graph.strandsAlong (𝓡 3) id Bᶜ = H.strandsAlong (𝓡 3) id Bᶜ ∧
        X.graph.image \ B = H.image \ B ∧
        ∀ (γ : C(Circle, ↥X.graph.imageᶜ)) (γ' : C(Circle, ↥H.imageᶜ)),
          (∀ w, (γ' w : X.manifold.carrier) = γ w ∧ (γ w : X.manifold.carrier) ∉ B) →
            X.omega (loopHomologyClass γ) = ω' (loopHomologyClass γ')) :
    X.IsCompatible := by
  intro e γ hγ
  obtain ⟨φ₀, hl₀, hi₀, ho₀, hK₀, ⟨s, hs, hsc, ha⟩, hw₀⟩ := id hγ
  have hint : s 0 ∈ interior (X.graph.domain e) := by
    have : OrdConnected (X.graph.domain e) := by
      rcases e with i | i
      exacts [ordConnected_univ, ordConnected_Icc]
    exact interior_mono (Ioo_subset_Icc_self.trans (this.out (ha (-1)).1 (ha 1).1))
      (by rw [interior_Ioo]; exact ⟨hs (by norm_num), hs (by norm_num)⟩)
  obtain ⟨B, H, hH, ω', hB, hxB, hcomp, hstr, himg, hagree⟩ := h (X.graph.curve e (s 0))
  obtain ⟨φ, t, hφ, -, hrange, htint⟩ := X.graph.exists_meridianChart X.manifold.orientation hint
    (hB.isOpen_compl.mem_nhds hxB)
  have hoff : ∀ x, φ x ∉ B := fun x => hrange (mem_range_self x)
  obtain ⟨μ, -, hμw⟩ := hφ.exists_loop
  have hμ : IsMeridianLoop X.manifold.orientation X.graph.image (X.graph.curve e)
      (X.graph.domain e) μ :=
    ⟨φ, hφ.localDiffeomorph, hφ.injective, hφ.oriented, hφ.mem_iff,
      ⟨t, hφ.strictMono, hφ.continuous_param, fun z => ⟨interior_subset (htint z), hφ.axis z⟩⟩,
      hμw⟩
  rw [X.graph.loopHomologyClass_meridian_eq e hγ hμ]
  have hK : ∀ x, φ x ∈ H.image ↔ x 0 = 0 ∧ x 1 = 0 := fun x =>
    ⟨fun hx => (hφ.mem_iff x).1 (himg.superset ⟨hx, hoff x⟩).1,
      fun hx => (himg.subset ⟨(hφ.mem_iff x).2 hx, hoff x⟩).1⟩
  have hμB : ∀ w, (μ w : X.manifold.carrier) ∉ B := fun w => hμw w ▸ hoff _
  let μ' : C(Circle, ↥H.imageᶜ) :=
    ⟨fun w => ⟨μ w, fun hw => (μ w).2 (himg.superset ⟨hw, hμB w⟩).1⟩,
      (continuous_subtype_val.comp μ.continuous).subtype_mk _⟩
  let D : Set ℝ := {u | u ∈ X.graph.domain e ∧ X.graph.curve e u ∉ B}
  have hμ' : IsMeridianLoop X.manifold.orientation H.image (X.graph.curve e) D μ' :=
    ⟨φ, hφ.localDiffeomorph, hφ.injective, hφ.oriented, hK,
      ⟨t, hφ.strictMono, hφ.continuous_param, fun z =>
        ⟨⟨interior_subset (htint z), hφ.axis z ▸ hoff _⟩, hφ.axis z⟩⟩, hμw⟩
  obtain ⟨e', hcol, hμ''⟩ := hμ'.exists_strand_covering (G := X.graph) (T := H)
    (fun u hu => hu.1) fun u hu => by
      have hid : ∀ (p : X.manifold.carrier) (w : E3),
          differential (𝓡 3) (𝓡 3) id p w = w := fun p w => by
        rw [differential, mfderiv_id]
        rfl
      obtain ⟨e', u', hu', -, hq⟩ := hstr.subset ⟨e, u, hu.1, hu.2, rfl⟩
      simp only [hid, id_eq, Prod.mk.injEq] at hq
      obtain ⟨hcol, hband, hray⟩ := hq
      obtain ⟨a, ha, hav⟩ := hray.subset ⟨1, mem_Ioi.2 one_pos, rfl⟩
      exact ⟨e', u', hu', (congrArg (fun q : TangentBundle (𝓡 3) X.manifold.carrier => q.proj)
        hband :).symm, hcol.symm, a, ha, (one_smul ℝ _).symm.trans hav.symm⟩
  rw [hagree μ μ' fun w => ⟨rfl, hμB w⟩, ← hcol]
  exact hcomp e' μ' hμ''

variable {φ₁ φ₂ : E3 → X.manifold.carrier}
  {G₁ G₂ : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) X.manifold.carrier} {hG₁ : G₁.numEnds = 0} {hG₂ : G₂.numEnds = 0}
  {ω₁ : singularHomology 1 ↥G₁.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {ω₂ : singularHomology 1 ↥G₂.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- Two modifications in disjoint boxes have a common modification. -/
theorem IsModificationIn.exists_double (h₁ : X.IsModificationIn φ₁ G₁ ω₁)
    (h₂ : X.IsModificationIn φ₂ G₂ ω₂)
    (hd : Disjoint (φ₁ '' modificationBox) (φ₂ '' modificationBox)) :
    ∃ G ω', IsLocalModification ⟨X.manifold, G₁, hG₁, ω₁⟩ G ω' ∧
      IsLocalModification ⟨X.manifold, G₂, hG₂, ω₂⟩ G ω' := by
  obtain ⟨P₁, W₁, α₁, f₁, g₁, m₁⟩ := h₁
  obtain ⟨P₂, W₂, α₂, f₂, g₂, m₂⟩ := h₂
  set B₁ := φ₁ '' modificationBox
  set B₂ := φ₂ '' modificationBox
  have hc₁ : IsClosed B₁ := (isCompact_modificationBox.image
    (continuous_iff_continuousAt.2 fun x =>
      (m₁.isModificationBox.isLocalDiffeomorphAt x).contMDiffAt.continuousAt)).isClosed
  have hc₂ : IsClosed B₂ := (isCompact_modificationBox.image
    (continuous_iff_continuousAt.2 fun x =>
      (m₂.isModificationBox.isLocalDiffeomorphAt x).contMDiffAt.continuousAt)).isClosed
  have hb₂ := m₁.isModificationBox_of_disjoint (hG₁ := hG₁) m₂.isModificationBox hd
  have hb₁ := m₂.isModificationBox_of_disjoint (hG₁ := hG₂) m₁.isModificationBox hd.symm
  obtain ⟨e, a, b, η, c, w, hs⟩ := hb₂.exists_boxStrand
  obtain ⟨G, hG, hGbox, hGcompl, hGcp⟩ :=
    IsModificationBox.exists_graph hs hb₂ f₂ g₂
  -- the graph outside each box
  have hsplit : B₁ᶜ = B₂ ∪ (B₁ᶜ ∩ B₂ᶜ) := by
    ext x
    by_cases hx : x ∈ B₂
    · exact iff_of_true (disjoint_right.1 hd hx) (.inl hx)
    · simp [hx]
  have hstr₂ : G.strandsAlong (𝓡 3) id B₁ᶜ = G₂.strandsAlong (𝓡 3) id B₁ᶜ := by
    rw [hsplit, EmbeddedRibbonGraph.strandsAlong_union, EmbeddedRibbonGraph.strandsAlong_union,
      hGbox, m₂.strandsAlong_box,
      EmbeddedRibbonGraph.strandsAlong_eq_of_subset hGcompl inter_subset_right,
      EmbeddedRibbonGraph.strandsAlong_eq_of_subset m₁.strandsAlong_compl inter_subset_left,
      EmbeddedRibbonGraph.strandsAlong_eq_of_subset m₂.strandsAlong_compl inter_subset_right]
  have hbox₁ : G.strandsAlong (𝓡 3) id B₁ =
      placeStrand φ₁ '' (modificationDiagram f₁ g₁).drawnStrands :=
    (EmbeddedRibbonGraph.strandsAlong_eq_of_subset hGcompl
      (subset_compl_iff_disjoint_right.2 hd)).trans m₁.strandsAlong_box
  have hcp₂ : G.couponsAlong id = G₂.couponsAlong id ∪
      (fun q ↦ (q.1, φ₁ ∘ q.2)) '' (modificationDiagram f₁ g₁).drawnCoupons := by
    rw [hGcp, m₂.couponsAlong_eq]
    change G₁.couponsAlong id ∪ _ = _
    rw [m₁.couponsAlong_eq]
    exact union_right_comm _ _ _
  have himg₁ : G.image \ B₂ = G₁.image \ B₂ :=
    image_diff_of_eq (X := ⟨X.manifold, G₁, hG₁, ω₁⟩) hGcompl hGcp
  have himg₂ : G.image \ B₁ = G₂.image \ B₁ :=
    image_diff_of_eq (X := ⟨X.manifold, G₂, hG₂, ω₂⟩) hstr₂ hcp₂
  -- the glued class
  let O : Set X.manifold.carrier := G.imageᶜ
  let U : Set ↥O := Subtype.val ⁻¹' B₁ᶜ
  let V : Set ↥O := Subtype.val ⁻¹' B₂ᶜ
  let iU : C(↥U, ↥G₂.imageᶜ) :=
    ⟨fun p => ⟨p.1.1, fun hp => p.1.2 (himg₂.superset ⟨hp, p.2⟩).1⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let iV : C(↥V, ↥G₁.imageᶜ) :=
    ⟨fun p => ⟨p.1.1, fun hp => p.1.2 (himg₁.superset ⟨hp, p.2⟩).1⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hcov : U ∪ V = univ := eq_univ_of_forall fun p => by
    by_cases hp : (p : X.manifold.carrier) ∈ B₁
    · exact .inr (disjoint_left.1 hd hp)
    · exact .inl hp
  let : DivisibleBy (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ℤ := Function.Surjective.divisibleBy
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 : ℂ))) (QuotientAddGroup.mk'_surjective _)
    fun a n => map_zsmul _ n a
  obtain ⟨w', hwU, hwV⟩ := exists_singularHomology_hom_extension
    (hc₁.isOpen_compl.preimage continuous_subtype_val)
    (hc₂.isOpen_compl.preimage continuous_subtype_val) hcov
    (ω₂.comp (singularHomologyMap 1 iU)) (ω₁.comp (singularHomologyMap 1 iV)) fun x => by
      obtain ⟨j₁, j₁', hj₁, hj₁', hag₁⟩ := m₁.agreesOutside
      obtain ⟨j₂, j₂', hj₂, hj₂', hag₂⟩ := m₂.agreesOutside
      have hX : ∀ p : ↥(U ∩ V), (p.1.1 : X.manifold.carrier) ∉ X.graph.image := fun p hp =>
        p.1.2 (himg₁.superset ⟨((image_diff_of_eq m₁.strandsAlong_compl
          m₁.couponsAlong_eq).superset ⟨hp, p.2.1⟩).1, p.2.2⟩).1
      let k₁ : C(↥(U ∩ V), ↥(X.graph.image ∪ B₁)ᶜ) :=
        ⟨fun p => ⟨p.1.1, fun hp => hp.elim (hX p) p.2.1⟩,
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
      let k₂ : C(↥(U ∩ V), ↥(X.graph.image ∪ B₂)ᶜ) :=
        ⟨fun p => ⟨p.1.1, fun hp => hp.elim (hX p) p.2.2⟩,
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
      have e₂ : iU.comp (ContinuousMap.inclusion inter_subset_left) = j₂'.comp k₂ :=
        ContinuousMap.ext fun p => Subtype.ext (hj₂' (k₂ p)).symm
      have e₁ : iV.comp (ContinuousMap.inclusion inter_subset_right) = j₁'.comp k₁ :=
        ContinuousMap.ext fun p => Subtype.ext (hj₁' (k₁ p)).symm
      have e₀ : j₂.comp k₂ = j₁.comp k₁ :=
        ContinuousMap.ext fun p => Subtype.ext ((hj₂ (k₂ p)).trans (hj₁ (k₁ p)).symm)
      simp only [AddMonoidHom.comp_apply, ← singularHomologyMap_comp, e₁, e₂]
      rw [singularHomologyMap_comp, singularHomologyMap_comp, hag₁, hag₂,
        ← singularHomologyMap_comp, ← singularHomologyMap_comp, e₀]
  -- the modifications
  have hag : ∀ {T : EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier} {hT : T.numEnds = 0}
      {ωT : singularHomology 1 ↥T.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
      {B : Set X.manifold.carrier} (himg : G.image \ B = T.image \ B)
      (i : C(↥(Subtype.val ⁻¹' Bᶜ : Set ↥O), ↥T.imageᶜ)),
      (∀ p, (i p : X.manifold.carrier) = p.1.1) →
      (∀ x, w' (singularHomologyMap 1 (subtypeInclusion _) x) = ωT (singularHomologyMap 1 i x)) →
      AgreesOutside ⟨X.manifold, T, hT, ωT⟩ G w' B := by
    intro T hT ωT B himg i hi hw
    let j : C(↥(T.image ∪ B)ᶜ, ↥T.imageᶜ) :=
      ⟨fun p => ⟨p, fun hp => p.2 (.inl hp)⟩, continuous_subtype_val.subtype_mk _⟩
    let j' : C(↥(T.image ∪ B)ᶜ, ↥G.imageᶜ) :=
      ⟨fun p => ⟨p, fun hp => p.2 (.inl (himg.subset ⟨hp, fun hb => p.2 (.inr hb)⟩).1)⟩,
        continuous_subtype_val.subtype_mk _⟩
    refine ⟨j, j', fun _ => rfl, fun _ => rfl, fun z => ?_⟩
    let k : C(↥(T.image ∪ B)ᶜ, ↥(Subtype.val ⁻¹' Bᶜ : Set ↥O)) :=
      ⟨fun p => ⟨j' p, fun hb => p.2 (.inr hb)⟩, j'.continuous.subtype_mk _⟩
    have e₁ : j' = (subtypeInclusion (Subtype.val ⁻¹' Bᶜ : Set ↥O)).comp k :=
      ContinuousMap.ext fun p => rfl
    have e₂ : i.comp k = j := ContinuousMap.ext fun p => Subtype.ext (hi (k p))
    show w' (singularHomologyMap 1 j' z) = ωT (singularHomologyMap 1 j z)
    rw [e₁, singularHomologyMap_comp, hw, ← singularHomologyMap_comp, e₂]
  have hloop : ∀ {T : EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier}
      {ωT : singularHomology 1 ↥T.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
      {B : Set X.manifold.carrier} (i : C(↥(Subtype.val ⁻¹' Bᶜ : Set ↥O), ↥T.imageᶜ)),
      (∀ p, (i p : X.manifold.carrier) = p.1.1) →
      (∀ x, w' (singularHomologyMap 1 (subtypeInclusion _) x) = ωT (singularHomologyMap 1 i x)) →
      ∀ (γ : C(Circle, ↥O)) (γ' : C(Circle, ↥T.imageᶜ)),
        (∀ w, (γ' w : X.manifold.carrier) = γ w ∧ (γ w : X.manifold.carrier) ∉ B) →
          w' (loopHomologyClass γ) = ωT (loopHomologyClass γ') := by
    intro T ωT B i hi hw γ γ' hγ
    let k : C(Circle, ↥(Subtype.val ⁻¹' Bᶜ : Set ↥O)) :=
      ⟨fun w => ⟨γ w, (hγ w).2⟩, γ.continuous.subtype_mk _⟩
    have e₁ : γ = (subtypeInclusion (Subtype.val ⁻¹' Bᶜ : Set ↥O)).comp k :=
      ContinuousMap.ext fun w => rfl
    have e₂ : i.comp k = γ' :=
      ContinuousMap.ext fun w => Subtype.ext ((hi (k w)).trans (hγ w).1.symm)
    rw [e₁, ← e₂, ← singularHomologyMap_loopHomologyClass, ← singularHomologyMap_loopHomologyClass,
      hw]
  obtain ⟨_, hcomp₁⟩ := id m₁.isCompatible
  obtain ⟨_, hcomp₂⟩ := id m₂.isCompatible
  have hcomp : IsCompatible ⟨X.manifold, G, hG, w'⟩ := IsCompatible.of_agree fun x => by
    by_cases hx : x ∈ B₁
    · exact ⟨B₂, G₁, hG₁, ω₁, hc₂, disjoint_left.1 hd hx, hcomp₁, hGcompl, himg₁,
        hloop iV (fun _ => rfl) hwV⟩
    · exact ⟨B₁, G₂, hG₂, ω₂, hc₁, hx, hcomp₂, hstr₂, himg₂, hloop iU (fun _ => rfl) hwU⟩
  refine ⟨G, w', isLocalModification_iff.2 ⟨φ₂, P₂, W₂, α₂, f₂, g₂,
      ⟨hb₂, m₂.ne_int, m₂.comp_eq_id, hGbox, hGcompl, hGcp, ⟨hG, hcomp⟩,
        hag himg₁ iV (fun _ => rfl) hwV⟩⟩,
    isLocalModification_iff.2 ⟨φ₁, P₁, W₁, α₁, f₁, g₁,
      ⟨hb₁, m₁.ne_int, m₁.comp_eq_id, hbox₁, hstr₂, hcp₂, ⟨hG, hcomp⟩,
        hag himg₂ iU (fun _ => rfl) hwU⟩⟩⟩

end Canon.ColouredTriple

end
