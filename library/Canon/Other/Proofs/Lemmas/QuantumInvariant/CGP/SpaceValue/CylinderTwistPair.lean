import Canon.Other.Proofs.Lemmas.Manifold.CylinderTwist
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Embedding
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Carried
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.CylinderTwist
import Canon.Other.Proofs.Lemmas.Skein.Layers.VerticalCube

/-!
# Values of graphs with loops twisted along discs

A twist along a disc that meets a graph in one strand and misses some loops multiplies the value
with the loops by the twist scalar to the number of turns, and twists along two discs by the
product of the two factors.

## Main results

* `Canon.SpaceRibbonGraph.valueWithLoops_cylinderTwist`
* `Canon.SpaceRibbonGraph.valueWithLoops_pairTwist`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon.SpaceRibbonGraph

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- A strand runs along the axis of a copy of space, in either direction, the copy meets the graph
nowhere else, the strand has a projective colour, and on that colour the twist is the scalar
`θ`. -/
structure IsTwistAxis (T : SpaceRibbonGraph r) (φ : E3 → E3) (θ : ℂ) : Prop where
  isLocalDiffeomorphAt : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x
  injective : Injective φ
  isOrientationPreserving :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ
  mem_image_iff : ∀ x, φ x ∈ T.1.image ↔ x 0 = 0 ∧ x 1 = 0
  ne_zero : θ ≠ 0
  exists_strand : ∃ (e : T.1.Strand) (U : UnrolledWeightModule r) (s : ℝ → ℝ),
    T.1.strandColour e = U ∧ Projective U ∧ (RibbonCategory.twist U).hom = θ • 𝟙 U ∧
      (StrictMono s ∨ StrictAnti s) ∧ Continuous s ∧
        ∀ z, s z ∈ T.1.domain e ∧ φ !₂[0, 0, z] = T.1.curve e (s z)

namespace IsTwistAxis

variable {T : SpaceRibbonGraph r} {φ : E3 → E3} {θ : ℂ}

/-- The twist round the axis fixes the graph. -/
theorem cylinderTwist_of_mem_image (h : T.IsTwistAxis φ θ) (n : ℤ) {x : E3} (hx : x ∈ T.1.image) :
    cylinderTwist φ n x = x := by
  by_cases hr : x ∈ φ '' twistCylinder
  · obtain ⟨p, -, rfl⟩ := hr
    obtain ⟨h0, h1⟩ := (h.mem_image_iff p).1 hx
    rw [cylinderTwist_apply h.injective, fullTwist_of_axis n h0 h1]
  · exact cylinderTwist_of_notMem h.injective n hr

/-- The graph misses the wall round the axis. -/
theorem disjoint_image_twistWall (h : T.IsTwistAxis φ θ) :
    Disjoint T.1.image (φ '' twistWall) := by
  refine disjoint_right.2 ?_
  rintro _ ⟨p, hp, rfl⟩ hmem
  obtain ⟨h0, h1⟩ := (h.mem_image_iff p).1 hmem
  simpa [h0, h1] using hp.1

/-- A graph carried at the same points by a map that fixes the points has the same axes. -/
theorem of_isCarriedBy (h : T.IsTwistAxis φ θ) {T' : SpaceRibbonGraph r} {t : E3 → E3}
    (hc : EmbeddedRibbonGraph.IsCarriedBy t T.1 T'.1) (ht : ∀ x ∈ T.1.image, t x = x) :
    T'.IsTwistAxis φ θ := by
  have him : T'.1.image = T.1.image := hc.image_eq.symm.trans ((image_congr ht).trans (image_id' _))
  refine ⟨h.isLocalDiffeomorphAt, h.injective, h.isOrientationPreserving,
    fun x ↦ him ▸ h.mem_image_iff x, h.ne_zero, ?_⟩
  obtain ⟨e, U, s, he, hU, hθ, hs, hsc, hsd⟩ := h.exists_strand
  obtain ⟨e', ρ, hρ, hρc, hD, hcol, hcur⟩ := hc.exists_strand e
  refine ⟨e', U, ρ ∘ s, hcol.trans he, hU, hθ, hs.imp hρ.comp hρ.comp_strictAnti, hρc.comp hsc,
    fun z ↦ ⟨hD (hsd z).1, ?_⟩⟩
  rw [(hsd z).2, comp_apply, ← hcur _ (hsd z).1,
    ht _ (.inl (mem_iUnion.2 ⟨e, s z, (hsd z).1, rfl⟩))]

/-- With loops away from the copy added the axis is an axis. -/
theorem withLoops (h : T.IsTwistAxis φ θ) (L : FramedLink (𝓡 3) E3)
    (c : Fin L.numComponents → UnrolledWeightModule r) (hd : Disjoint L.image T.1.image)
    (hL : Disjoint L.image (range φ)) : (T.withLoops L c hd).IsTwistAxis φ θ := by
  refine ⟨h.isLocalDiffeomorphAt, h.injective, h.isOrientationPreserving, fun x ↦ ?_, h.ne_zero,
    ?_⟩
  · rw [show (T.withLoops L c hd).1.image = (L.toRibbonGraph c).1.image ∪ T.1.image from
      EmbeddedRibbonGraph.image_union _ _ (by rwa [FramedLink.image_toRibbonGraph]),
      FramedLink.image_toRibbonGraph, mem_union,
      or_iff_right (disjoint_right.1 hL ⟨x, rfl⟩), h.mem_image_iff]
  · obtain ⟨e, U, s, he, hU, hθ, hs, hsc, hsd⟩ := h.exists_strand
    rcases e with i | i
    · exact ⟨.inl (Fin.natAdd _ i), U, s, (Fin.append_right _ _ _).trans he, hU, hθ, hs, hsc,
        fun z ↦ ⟨trivial, (hsd z).2.trans (congrArg (fun b : ℝ → TangentBundle (𝓡 3) E3 ↦
          (b (s z)).proj) (Fin.append_right _ _ i).symm)⟩⟩
    · refine ⟨.inr (finSumFinEquiv (.inr i)), U, s, ?_, hU, hθ, hs, hsc,
        fun z ↦ ⟨(hsd z).1, (hsd z).2.trans ?_⟩⟩
      · exact (congrArg (Sum.elim _ _) (finSumFinEquiv.symm_apply_apply _)).trans he
      · exact congrArg (fun b : ℝ → TangentBundle (𝓡 3) E3 ↦ (b (s z)).proj)
          (show (T.withLoops L c hd).1.band (.inr (finSumFinEquiv (.inr i))) = T.1.band
            (.inr i) from
            congrArg (Sum.elim (L.toRibbonGraph c).1.edge T.1.edge)
              (finSumFinEquiv.symm_apply_apply (.inr i))).symm

end IsTwistAxis

/-- The full twists commute with the half turn about the first axis. -/
private lemma fullTwist_flipAxis (k : ℤ) (p : E3) :
    fullTwist k (Skein.flipAxis p) = Skein.flipAxis (fullTwist k p) := by
  have hs : Real.smoothTransition ((-p 2 + 1) / 2) = 1 - Real.smoothTransition ((p 2 + 1) / 2) := by
    have h := Band.step_neg (p 2 / 2)
    simp only [Band.step] at h
    convert h using 3 <;> ring
  unfold fullTwist
  simp only [Skein.flipAxis_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    neg_sq]
  by_cases h : p 0 ^ 2 + p 1 ^ 2 < 1
  · rw [if_pos h, if_pos h]
    have e : 2 * Real.pi * k * Real.smoothTransition ((-p 2 + 1) / 2) =
        (k : ℤ) * (2 * Real.pi) - 2 * Real.pi * k * Real.smoothTransition ((p 2 + 1) / 2) := by
      rw [hs]; ring
    ext i
    fin_cases i <;> simp [rotateVertical, e, Real.cos_int_mul_two_pi_sub,
      Real.sin_int_mul_two_pi_sub] <;> ring
  · rw [if_neg h, if_neg h]

/-- The twist of a copy of space turned by half a turn about the first axis is that of the copy. -/
private lemma cylinderTwist_comp_flipAxis {φ : E3 → E3} (hi : Injective φ) (k : ℤ) :
    cylinderTwist (φ ∘ Skein.flipAxis) k = cylinderTwist φ k := by
  have hi' : Injective (φ ∘ Skein.flipAxis) := hi.comp Skein.flipAxis.injective
  funext x
  by_cases hx : x ∈ range φ
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := Skein.flipAxis.surjective p
    rw [cylinderTwist_apply hi]
    refine (cylinderTwist_apply hi' k q).trans ?_
    rw [comp_apply, fullTwist_flipAxis]
  · rw [show cylinderTwist φ k x = x from extend_apply' _ _ _ hx]
    exact extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hx ⟨_, hq⟩

/-- The full twists round an axis multiply the value by that power of the twist scalar. -/
theorem IsTwistAxis.value_eq {T T' : SpaceRibbonGraph r} {φ : E3 → E3} {θ : ℂ}
    (h : T.IsTwistAxis φ θ) (n : ℤ)
    (hc : EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist φ n) T.1 T'.1) :
    T'.value = θ ^ n * T.value := by
  obtain ⟨e, U, s, he, hU, hθ, hs | hs, hsc, hsd⟩ := h.exists_strand
  · exact value_cylinderTwist h.isLocalDiffeomorphAt h.injective n e he h.isOrientationPreserving
      h.mem_image_iff ⟨s, hs, hsc, hsd⟩ hc hU hθ h.ne_zero
  · refine value_cylinderTwist (φ := φ ∘ Skein.flipAxis)
      (fun x ↦ (Skein.flipAxis.toDiffeomorph.isLocalDiffeomorph x).comp (K := 𝓡 3) (P := E3)
        (h.isLocalDiffeomorphAt _)) (h.injective.comp Skein.flipAxis.injective) n e he
      (fun x ↦ ?_) (fun x ↦ (h.mem_image_iff _).trans (by simp [Skein.flipAxis_apply]))
      ⟨fun z ↦ s (-z), fun a b hab ↦ hs (neg_lt_neg hab), hsc.comp continuous_neg, fun z ↦
        ⟨(hsd (-z)).1, Eq.trans (congrArg φ (by
          ext i; fin_cases i <;> simp [Skein.flipAxis_apply])) (hsd (-z)).2⟩⟩
      (by rw [cylinderTwist_comp_flipAxis h.injective]; exact hc) hU hθ h.ne_zero
    refine PreservesOrientationAt.comp (h.isOrientationPreserving _) ?_
      ((h.isLocalDiffeomorphAt _).contMDiffAt.mdifferentiableAt (by simp))
      (Skein.flipAxis.contDiff.contMDiff.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    rw [GraphSplitting.preservesOrientationAt_iff_det_pos, Skein.flipAxis.fderiv]
    refine zero_lt_one.trans_le (Eq.ge ?_)
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, Skein.flipAxis_apply]

/-- A twist along a disc that misses the loops multiplies the value with the loops by `θ ^ n`. -/
theorem valueWithLoops_cylinderTwist {T T' : SpaceRibbonGraph r} {φ : E3 → E3} {θ : ℂ} (n : ℤ)
    (h : T.IsTwistAxis φ θ) (hc : EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist φ n) T.1 T'.1)
    (L : FramedLink (𝓡 3) E3) (hL : Disjoint L.image (range φ))
    (Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ) :
    T'.valueWithLoops L Ω = θ ^ n * T.valueWithLoops L Ω := by
  have him : T'.1.image = T.1.image := hc.image_eq.symm.trans
    ((image_congr fun x hx ↦ h.cylinderTwist_of_mem_image n hx).trans (image_id' _))
  by_cases hd : Disjoint L.image T.1.image
  · have hd' : Disjoint L.image T'.1.image := him ▸ hd
    rw [valueWithLoops, valueWithLoops, dif_pos hd, dif_pos hd', Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [(h.withLoops L c hd hL).value_eq (T' := T'.withLoops L c hd') n ?_, mul_left_comm]
    refine EmbeddedRibbonGraph.IsCarriedBy.union ?_ hc
      (by rwa [FramedLink.image_toRibbonGraph]) (by rwa [FramedLink.image_toRibbonGraph])
    refine (EmbeddedRibbonGraph.IsCarriedBy.of_tangentMap_eq (T := (L.toRibbonGraph c).1)
      (T' := (L.toRibbonGraph c).1) (f := id) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ congrFun tangentMap_id _)
      (fun _ _ _ ↦ congrFun tangentMap_id _) fun _ _ _ ↦ rfl).congr fun x hx ↦ ?_
    rw [FramedLink.image_toRibbonGraph] at hx
    exact cylinderTwist_eventuallyEq_id
      (continuous_iff_continuousAt.2 fun p ↦ (h.isLocalDiffeomorphAt p).contMDiffAt.continuousAt)
      h.injective n fun hm ↦ disjoint_left.1 hL hx (image_subset_range _ _ hm)
  · rw [valueWithLoops, valueWithLoops, dif_neg hd, dif_neg (him ▸ hd), mul_zero]

/-- Twists along two discs that miss the loops multiply the value with the loops by the product of
the two powers of the twist scalars. -/
theorem valueWithLoops_pairTwist {T T₂ : SpaceRibbonGraph r} {φa φb : E3 → E3} {θa θb : ℂ}
    (m n : ℤ) (ha : T.IsTwistAxis φa θa) (hb : T.IsTwistAxis φb θb)
    (hc : EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist φa m ∘ cylinderTwist φb n) T.1 T₂.1)
    (L : FramedLink (𝓡 3) E3) (hLa : Disjoint L.image (range φa))
    (hLb : Disjoint L.image (range φb))
    (Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ) :
    T₂.valueWithLoops L Ω = θa ^ m * θb ^ n * T.valueWithLoops L Ω := by
  obtain ⟨G, hn, hG⟩ := exists_isCarriedBy_cylinderTwist hb.isLocalDiffeomorphAt hb.injective T.1
    hb.disjoint_image_twistWall n
  let T₁ : SpaceRibbonGraph r := ⟨G, hn.trans T.2⟩
  have him : G.image = T.1.image := hG.image_eq.symm.trans
    ((image_congr fun x hx ↦ hb.cylinderTwist_of_mem_image n hx).trans (image_id' _))
  have hWb := isOpen_compl_image_twistWall (φ := φb) hb.isLocalDiffeomorphAt
  have hTb : T.1.image ⊆ (φb '' twistWall)ᶜ :=
    fun x hx ↦ disjoint_left.1 hb.disjoint_image_twistWall hx
  have hb' : ∀ l, ∀ x ∈ (φb '' twistWall)ᶜ,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (cylinderTwist φb l) x := fun l x hx ↦
    isLocalDiffeomorphAt_cylinderTwist hb.isLocalDiffeomorphAt hb.injective l hx
  have hback : EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist φb (-n)) G T.1 :=
    hG.symm_of_leftInverse hWb (him ▸ hTb)
      (fun x hx ↦ (hb' _ x hx).contMDiffAt.contMDiffWithinAt)
      (fun x hx ↦ (bijective_differential (hb' _ x (hTb (him.subset hx))) (by simp)).injective)
      fun x hx ↦ ⟨(hb' n x (hTb hx)).mdifferentiableAt (by simp),
        .of_forall (leftInverse_cylinderTwist hb.injective n)⟩
  have hWa := isOpen_compl_image_twistWall (φ := φa) ha.isLocalDiffeomorphAt
  set V := (φb '' twistWall)ᶜ ∩ cylinderTwist φb n ⁻¹' (φa '' twistWall)ᶜ
  have hV : IsOpen V := ContinuousOn.isOpen_inter_preimage
    (fun x hx ↦ (hb' n x hx).contMDiffAt.continuousAt.continuousWithinAt) hWb hWa
  have hTV : T.1.image ⊆ V := fun x hx ↦ ⟨hTb hx, by
    show cylinderTwist φb n x ∈ (φa '' twistWall)ᶜ
    rw [hb.cylinderTwist_of_mem_image n hx]
    exact disjoint_left.1 ha.disjoint_image_twistWall hx⟩
  have hl : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (cylinderTwist φa m ∘ cylinderTwist φb n) x := fun x hx ↦
    (hb' n x hx.1).comp (K := 𝓡 3) (P := E3)
      (isLocalDiffeomorphAt_cylinderTwist ha.isLocalDiffeomorphAt ha.injective m hx.2)
  have hstep : EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist φa m) G T₂.1 :=
    (hback.trans_of_contMDiffOn (fun x hx ↦
        (hb' (-n) x (hTb (him.subset hx))).mdifferentiableAt (by simp)) hV hTV
      (fun x hx ↦ (hl x hx).contMDiffAt.contMDiffWithinAt)
      (fun x hx ↦ (bijective_differential (hl x (hTV hx)) (by simp)).injective) hc).congr
      fun x _ ↦ .of_eq (funext fun y ↦ by
        have := leftInverse_cylinderTwist hb.injective (-n) y
        rw [neg_neg] at this
        simp only [comp_apply, this])
  rw [valueWithLoops_cylinderTwist m (ha.of_isCarriedBy (T' := T₁) hG
      fun x hx ↦ hb.cylinderTwist_of_mem_image n hx) hstep L hLa Ω,
    valueWithLoops_cylinderTwist (T' := T₁) n hb hG L hLb Ω, mul_assoc]

end Canon.SpaceRibbonGraph

end
