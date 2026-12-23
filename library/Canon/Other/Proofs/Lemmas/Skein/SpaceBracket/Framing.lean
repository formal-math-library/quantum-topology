import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Vertical
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Triple

/-!
# The vertical versions of links that differ by local models

The writhe of a link exceeds that of the vertically framed link with the same curves by a number
that does not depend on the directions. Links that differ by a crossing and its smoothings in a
scaled chart have equal such numbers.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

/-- With one choice of curves the directions do not change by how much the framings change the
writhe. -/
lemma orientedWrithe_sub_of_curve_eq {n : ℕ} {b b' : Fin n → ℝ → TangentBundle (𝓡 3) E3}
    (hb : IsFramedLinkBand b) (hb' : IsFramedLinkBand b')
    (h : ∀ i t, (b' i t).proj = (b i t).proj) (σ : Fin n → ℤˣ) :
    orientedWrithe ⟨n, b, hb⟩ σ - orientedWrithe ⟨n, b', hb'⟩ σ =
      orientedWrithe ⟨n, b, hb⟩ 1 - orientedWrithe ⟨n, b', hb'⟩ 1 := by
  set F := toSpatial ⟨n, b, hb⟩
  set G := toSpatial ⟨n, b', hb'⟩
  have hoff : ∀ i j : Fin n, i ≠ j → F.linkingMatrix i j = G.linkingMatrix i j := fun i j hij => by
    rw [show F.linkingMatrix i j = F.toLink.linkingNumber hij from dif_neg hij,
      show G.linkingMatrix i j = G.toLink.linkingNumber hij from dif_neg hij]
    refine linkingNumber_eq_of_eq_intCast _ (Eq.trans ?_
      (linkingNumber_cast (G.toLink.areDisjointLoops hij)).symm)
    show gaussLinkingIntegral (fun t => (b i t).proj) (fun t => (b j t).proj) =
      gaussLinkingIntegral (fun t => (b' i t).proj) (fun t => (b' j t).proj)
    simp only [h]
  show (∑ i : Fin n, ∑ j : Fin n, (σ i : ℤ) * σ j * F.linkingMatrix i j) -
      (∑ i : Fin n, ∑ j : Fin n, (σ i : ℤ) * σ j * G.linkingMatrix i j) =
    (∑ i : Fin n, ∑ j : Fin n, (1 : ℤ) * 1 * F.linkingMatrix i j) -
      ∑ i : Fin n, ∑ j : Fin n, (1 : ℤ) * 1 * G.linkingMatrix i j
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_ne i j with rfl | hij
  · rw [← mul_sub, ← mul_sub, Int.units_coe_mul_self, one_mul]
    ring
  · rw [hoff i j hij, sub_self, sub_self]

/-- With one choice of curves the change of the writhe is the total change of the framing numbers
of the components. -/
lemma orientedWrithe_sub_eq_sum {n : ℕ} {b b' : Fin n → ℝ → TangentBundle (𝓡 3) E3}
    (hb : IsFramedLinkBand b) (hb' : IsFramedLinkBand b')
    (h : ∀ i t, (b' i t).proj = (b i t).proj) :
    orientedWrithe ⟨n, b, hb⟩ 1 - orientedWrithe ⟨n, b', hb'⟩ 1 =
      ∑ i, ((toSpatial ⟨n, b, hb⟩).linkingMatrix i i -
        (toSpatial ⟨n, b', hb'⟩).linkingMatrix i i) := by
  set F := toSpatial ⟨n, b, hb⟩
  set F' := toSpatial ⟨n, b', hb'⟩
  show (∑ i : Fin n, ∑ k : Fin n, (1 : ℤ) * 1 * F.linkingMatrix i k) -
    (∑ i : Fin n, ∑ k : Fin n, (1 : ℤ) * 1 * F'.linkingMatrix i k) = _
  simp only [one_mul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (Finset.sum_sub_distrib _ _).symm.trans
    (Finset.sum_eq_single i (fun k _ hk => ?_) (by simp))
  rw [show F.linkingMatrix i k = F.toLink.linkingNumber hk.symm from dif_neg hk.symm,
    show F'.linkingMatrix i k = F'.toLink.linkingNumber hk.symm from dif_neg hk.symm, sub_eq_zero]
  refine linkingNumber_eq_of_eq_intCast _ (Eq.trans ?_
    (linkingNumber_cast (F'.toLink.areDisjointLoops hk.symm)).symm)
  show gaussLinkingIntegral (fun t => (b i t).proj) (fun t => (b k t).proj) =
    gaussLinkingIntegral (fun t => (b' i t).proj) (fun t => (b' k t).proj)
  simp only [h]

variable {L : FramedLink (𝓡 3) E3} (h : ∀ i t, deriv ((toSpatial L).toLink.shadow i) t ≠ 0)
  {c : ℝ} (hc : c ≠ 0)

/-- The vertical link with the curves of a framed link. -/
def verticalVersion : FramedLink (𝓡 3) E3 := verticalLink (toSpatial L).toLink h hc

/-- By how much the framing of a link raises the writhe over the vertical framing. -/
def framingShift : ℤ := orientedWrithe L 1 - orientedWrithe (verticalVersion h hc) 1

lemma image_verticalVersion : (verticalVersion h hc).image = L.image := by
  ext x
  simp [FramedLink.mem_image, verticalVersion, verticalLink, verticalBand, toSpatial,
    FramedLink.curve]

/-- Each choice of directions gives the same shift of the writhe. -/
lemma orientedWrithe_eq_framingShift_add (σ : Fin L.numComponents → ℤˣ) :
    orientedWrithe L σ = framingShift h hc + orientedWrithe (verticalVersion h hc) σ := by
  have := orientedWrithe_sub_of_curve_eq L.isFramedLinkBand
    (isFramedLinkBand_vertical (L := (toSpatial L).toLink) h hc) (fun _ _ => rfl) σ
  show orientedWrithe L σ =
    (orientedWrithe L 1 - orientedWrithe (verticalVersion h hc) 1) + _
  rw [← show _ = orientedWrithe L 1 - orientedWrithe (verticalVersion h hc) 1 from this]
  exact (sub_add_cancel _ _).symm

/-- The shift of the writhe is the total change of the framing numbers of the components. -/
lemma framingShift_eq_sum :
    framingShift h hc = ∑ i : Fin L.numComponents, ((toSpatial L).linkingMatrix i i -
      (toSpatial (verticalVersion h hc)).linkingMatrix i i) :=
  orientedWrithe_sub_eq_sum L.isFramedLinkBand
    (isFramedLinkBand_vertical (L := (toSpatial L).toLink) h hc) fun _ _ => rfl

/-- The vertical version of a link that agrees with a model in a scaled chart agrees with it. -/
lemma agreesWith_verticalVersion {ε : ℝ} (hε : ε ≠ 0) {K : Set (TangentBundle (𝓡 3) E3)}
    {S : Set E3} (hL : AgreesWith (ε • · : E3 → E3) K S L) :
    AgreesWith (ε • · : E3 → E3)
      ((fun x => (⟨x, ε • vertical⟩ : TangentBundle (𝓡 3) E3)) '' (TotalSpace.proj '' K)) S
      (verticalVersion h hε) := by
  set f := fun x => (⟨x, ε • vertical⟩ : TangentBundle (𝓡 3) E3)
  refine ⟨by rw [image_image]; simpa [f] using hL.1, ?_⟩
  rw [verticalVersion, support_verticalLink, ← image_verticalLink (h := h) (hc := hε)]
  show f '' (verticalVersion h hε).image = _
  rw [image_verticalVersion, FramedLink.image, hL.2, image_union, image_union]
  refine congrArg (f '' (TotalSpace.proj '' K) ∪ ·) ?_
  rw [localPiece, image_image, image_image]
  refine image_congr fun q _ => TotalSpace.ext rfl (heq_of_eq ?_)
  show ε • vertical = mfderiv (𝓡 3) (𝓡 3) (ε • · : E3 → E3) q vertical
  have hd : HasFDerivAt (fun x : E3 => ε • x) (ε • ContinuousLinearMap.id ℝ E3) q :=
    (hasFDerivAt_id (𝕜 := ℝ) q).fun_const_smul ε
  rw [mfderiv_eq_fderiv, hd.fderiv]
  rfl

omit h hc in
/-- A linear scaling of space by a positive factor is a positive embedding. -/
lemma isPositiveEmbedding_smul {ε : ℝ} (hε : 0 < ε) :
    IsPositiveEmbedding (standardOrientation 3) (ε • · : E3 → E3) := by
  refine ⟨(Homeomorph.smulOfNeZero ε hε.ne').isOpenEmbedding, (contDiff_const_smul ε).contMDiff,
    finrank_euclideanSpace_fin, fun q => ?_⟩
  refine (Closure.isPositiveFrame_std (ε • q) (fun i => differential (𝓡 3) (𝓡 3)
    (ε • · : E3 → E3) q (EuclideanSpace.single i (1 : ℝ))) finrank_euclideanSpace_fin).2 ?_
  have hd : HasFDerivAt (fun x : E3 => ε • x) (ε • ContinuousLinearMap.id ℝ E3) q :=
    (hasFDerivAt_id (𝕜 := ℝ) q).fun_const_smul ε
  refine lt_of_lt_of_eq (pow_pos hε 3) ?_
  simp [Closure.differential_eq_fderiv, hd.fderiv, Matrix.det_fin_three]
  ring

variable {LA LB : FramedLink (𝓡 3) E3} (hA : ∀ i t, deriv ((toSpatial LA).toLink.shadow i) t ≠ 0)
  (hB : ∀ i t, deriv ((toSpatial LB).toLink.shadow i) t ≠ 0)

/-- A crossing and its smoothings in a scaled chart have one shift of the writhe. -/
theorem framingShift_eq_of_triple {ε : ℝ} (hε : 0 < ε) {K : Set (TangentBundle (𝓡 3) E3)}
    (hL : AgreesWith (ε • · : E3 → E3) K crossingModel L)
    (hLA : AgreesWith (ε • · : E3 → E3) K smoothingModelA LA)
    (hLB : AgreesWith (ε • · : E3 → E3) K smoothingModelB LB) :
    framingShift hA hε.ne' = framingShift h hε.ne' ∧
      framingShift hB hε.ne' = framingShift h hε.ne' := by
  have hφ := isPositiveEmbedding_smul hε
  have hcX := isArcPair_crossing
  have hcA := isArcPair_smoothingA
  have hcB := isArcPair_smoothingB
  have vL := agreesWith_verticalVersion h hε.ne' hL
  have vA := agreesWith_verticalVersion hA hε.ne' hLA
  have vB := agreesWith_verticalVersion hB hε.ne' hLB
  -- a crossing and a flat link with agreeing directions
  have cross : ∀ {S : Set E3} {N : FramedLink (𝓡 3) E3}
      (hN' : ∀ i t, deriv ((toSpatial N).toLink.shadow i) t ≠ 0) {k : Bool → ℤˣ → Fin 4}
      {ca : Bool → ℝ → E3}, IsArcPair S ca k → (∀ q ∈ S ∩ modelBox, q 2 = 0) →
      AgreesWith (ε • · : E3 → E3) K S N →
      ∀ σ τ, DirectionsAgree (ε • ·) L N σ τ → framingShift hN' hε.ne' = framingShift h hε.ne' := by
    intro S N hN' k ca hca hz hN σ τ hστ
    have vN := agreesWith_verticalVersion hN' hε.ne' hN
    have e₁ := orientedWrithe_crossing hφ hL hN hz (hcX.diff_slab_eq hca) hστ
      (arcSigns (ε • ·) crossingArcs L σ false) (arcSigns (ε • ·) crossingArcs L σ true)
      (fun x hx => hcX.arcSigns_pos hφ hL false hx) fun x hx => hcX.arcSigns_pos hφ hL true hx
    have e₂ := orientedWrithe_crossing (L := verticalVersion h hε.ne')
      (N := verticalVersion hN' hε.ne') (σ := σ) (σ' := τ) hφ vL vN hz (hcX.diff_slab_eq hca)
      (fun p hp => hστ p (image_verticalVersion hN' hε.ne' ▸ hp))
      (arcSigns (ε • ·) crossingArcs (verticalVersion h hε.ne') σ false)
      (arcSigns (ε • ·) crossingArcs (verticalVersion h hε.ne') σ true)
      (fun x hx => hcX.arcSigns_pos hφ vL false hx) fun x hx => hcX.arcSigns_pos hφ vL true hx
    rw [orientedWrithe_eq_framingShift_add h hε.ne', orientedWrithe_eq_framingShift_add hN' hε.ne',
      e₂] at e₁
    rw [show arcSigns (ε • ·) crossingArcs (verticalVersion h hε.ne') σ =
      arcSigns (ε • ·) crossingArcs L σ from rfl] at e₁
    linarith
  -- the two smoothings with agreeing directions
  have flat : ∀ τ τ', DirectionsAgree (ε • ·) LB LA τ τ' →
      framingShift hA hε.ne' = framingShift hB hε.ne' := fun τ τ' hττ => by
    have e₁ := orientedWrithe_eq_of_flat hφ hLB hLA flat_smoothingB flat_smoothingA
      (hcB.diff_slab_eq hcA) hττ
    have e₂ := orientedWrithe_eq_of_flat (L := verticalVersion hB hε.ne')
      (N := verticalVersion hA hε.ne') (σ := τ) (σ' := τ') hφ vB vA flat_smoothingB flat_smoothingA
      (hcB.diff_slab_eq hcA)
      (fun p hp => hττ p (image_verticalVersion hA hε.ne' ▸ hp))
    rw [orientedWrithe_eq_framingShift_add hB hε.ne', orientedWrithe_eq_framingShift_add hA hε.ne',
      e₂] at e₁
    linarith
  have fromA : ∀ τ : Fin LA.numComponents → ℤˣ,
      (∃ e, Compatible endsA crossingEnds (arcSigns (ε • ·) arcsA LA τ) e) →
        framingShift hA hε.ne' = framingShift h hε.ne' := fun τ ⟨e, he⟩ => by
    obtain ⟨σ, hσ, -⟩ := existsUnique_directionsAgree hφ hcA hLA hcX hL he
    exact cross hA hcA flat_smoothingA hLA σ τ (hσ.symm hcA hLA hcX hL)
  have fromB : ∀ τ : Fin LB.numComponents → ℤˣ,
      (∃ e, Compatible endsB crossingEnds (arcSigns (ε • ·) arcsB LB τ) e) →
        framingShift hB hε.ne' = framingShift h hε.ne' := fun τ ⟨e, he⟩ => by
    obtain ⟨σ, hσ, -⟩ := existsUnique_directionsAgree hφ hcB hLB hcX hL he
    exact cross hB hcB flat_smoothingB hLB σ τ (hσ.symm hcB hLB hcX hL)
  -- each link has directions that one of the others takes up
  have dX : ∀ e : Bool → ℤˣ, (∃ f, Compatible endsA crossingEnds f e) ∨
      ∃ f, Compatible endsB crossingEnds f e := by decide
  have dA : ∀ f : Bool → ℤˣ, (∃ e, Compatible endsA crossingEnds f e) ∨
      ∃ g, Compatible endsA endsB f g := by decide
  have dB : ∀ f : Bool → ℤˣ, (∃ e, Compatible endsB crossingEnds f e) ∨
      ∃ g, Compatible endsB endsA f g := by decide
  rcases dX (arcSigns (ε • ·) crossingArcs L 1) with ⟨f, hf⟩ | ⟨f, hf⟩
  · obtain ⟨τ, hτ, -⟩ := existsUnique_directionsAgree hφ hcX hL hcA hLA hf.symm
    have eA := cross hA hcA flat_smoothingA hLA 1 τ hτ
    refine ⟨eA, ?_⟩
    rcases dB (arcSigns (ε • ·) arcsB LB 1) with hg | ⟨g, hg⟩
    · exact fromB 1 hg
    · obtain ⟨τ', hτ', -⟩ := existsUnique_directionsAgree hφ hcB hLB hcA hLA hg
      exact (flat 1 τ' hτ').symm.trans eA
  · obtain ⟨τ, hτ, -⟩ := existsUnique_directionsAgree hφ hcX hL hcB hLB hf.symm
    have eB := cross hB hcB flat_smoothingB hLB 1 τ hτ
    refine ⟨?_, eB⟩
    rcases dA (arcSigns (ε • ·) arcsA LA 1) with hg | ⟨g, hg⟩
    · exact fromA 1 hg
    · obtain ⟨τ', hτ', -⟩ := existsUnique_directionsAgree hφ hcA hLA hcB hLB hg
      exact (flat τ' 1 (hτ'.symm hcA hLA hcB hLB)).trans eB

end Canon.Skein.SpaceBracket
