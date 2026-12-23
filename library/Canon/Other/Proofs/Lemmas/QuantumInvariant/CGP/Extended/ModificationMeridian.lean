import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalDegree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationHomExt
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationTurns

/-!
# The meridian of the new strand of a modification

The small circle round the short left arc of a modification is homologous to a meridian of a
strand of the colour `V_α`, so the class of the modification takes the value `α + r - 1` on it,
which is no integer.

## Main results

* `Canon.ColouredTriple.IsModificationWith.omega_shortLoop`
* `Canon.ColouredTriple.IsLocalModification.exists_omega_ne_int`
-/

noncomputable section

open CategoryTheory Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

open UnrolledWeightModule ModifiedStrand SlicedTangle

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The circle of radius `1 / 16` is a small turn. -/
private lemma isSmallTurn_circle :
    IsSmallTurn ⟨fun w => (w : ℂ).re / 16, by fun_prop⟩
      ⟨fun w => (w : ℂ).im / 16, by fun_prop⟩ := by
  refine ⟨fun w => ?_, fun w hw => ?_, fun w hw => ⟨by simp [hw], ?_⟩⟩
  · simp only [ContinuousMap.coe_mk, abs_div]
    have hre := (Complex.abs_re_le_norm (w : ℂ)).trans_eq (Circle.norm_coe w)
    have him := (Complex.abs_im_le_norm (w : ℂ)).trans_eq (Circle.norm_coe w)
    norm_num
    constructor <;> linarith
  · simp only [ContinuousMap.coe_mk]
    have := mul_self_pos.2 hw
    nlinarith
  · have h0 : (w : ℂ).re ≠ 0 := fun h0 => Circle.coe_ne_zero w (Complex.ext h0 hw)
    simp only [ContinuousMap.coe_mk]
    have := mul_self_pos.2 h0
    nlinarith

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r}
  {φ : E3 → X.manifold.carrier} {P W : UnrolledWeightModule r} {α : ℂ}
  {f : CouponColour (UnrolledWeightModule r) [(P, true)]
    [(highestWeightModule r α, true), (W, true)]}
  {g : CouponColour (UnrolledWeightModule r) [(highestWeightModule r α, true), (W, true)]
    [(P, true)]}
  {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) X.manifold.carrier}
  {ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

namespace IsModificationWith

variable (h : X.IsModificationWith φ f g G ω')
include h

/-- In the strip round the short left arc the modification covers the arc alone. -/
lemma mem_image_strip_iff {x : E3} (hx : x ∈ shortStrip) :
    boxCoordinates φ x ∈ G.image ↔ x 1 = 0 ∧ x 0 = shortLeft (x 2) := by
  have hb : x ∈ boxNear 0 := by
    obtain ⟨hz, hy, hl, hr⟩ := hx
    rw [abs_lt] at hy
    simp only [boxNear, neg_zero, add_zero, sub_zero]
    exact ⟨⟨by linarith [shortLeft_ge (x 2)], by linarith [shortRight_le_two (x 2)]⟩,
      ⟨by linarith, by linarith⟩, by linarith [hz.1], by linarith [hz.2]⟩
  rw [h.mem_image_iff hb]
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨k, p, hp, rfl⟩)
    · exact ⟨(legs_mem hq).1.1, (legs_mem hq).2 hx⟩
    · exact absurd hx (box_mem_brokenPlane k hp).2
  · rintro ⟨h1, h0⟩
    obtain ⟨⟨q, hq, e⟩, -⟩ := exists_mem_legs_short P (highestWeightModule r α) W
      (Ioo_subset_Icc_self hx.1)
    exact .inl ⟨q, hq, e.trans (by ext i; fin_cases i <;> simp [h0, h1])⟩

/-- The class of a modification takes the value `α + r - 1` on the small circle round the short
left arc. -/
theorem omega_shortLoop {γ : C(Circle, ↥G.imageᶜ)}
    (hγ : ∀ w : Circle, (γ w : X.manifold.carrier) =
      boxCoordinates φ !₂[1 + (w : ℂ).re / 16, (w : ℂ).im / 16, 2]) :
    ω' (loopHomologyClass γ) = QuotientAddGroup.mk (α + r - 1) := by
  obtain ⟨hG, hcomp⟩ := id h.isCompatible
  have hB := h.isModificationBox
  have hmid : (!₂[1, 0, 2] : E3) ∈ shortStrip :=
    ⟨by simp; norm_num, by simp, by simp [shortLeft_two], by simp [shortRight_two]⟩
  have hbox : (!₂[1, 0, 2] : E3) ∈ boxNear 0 := by simp [boxNear]; norm_num
  obtain ⟨⟨q, hq, hqe⟩, -⟩ :=
    exists_mem_legs_short P (highestWeightModule r α) W (z := 2) (by norm_num)
  rw [raise_legs] at hq
  obtain ⟨q, hq, rfl⟩ := hq
  obtain ⟨e, t, ht, -, hqe'⟩ := h.strandsAlong_box.superset (mem_image_of_mem _
    (show q ∈ (modificationDiagram f g).drawnStrands from (drawnStrands_inserted f g).symm ▸ hq))
  have hcx : G.curve e t = boxCoordinates φ !₂[1, 0, 2] := by
    rw [← shortLeft_two, ← hqe,
      show boxCoordinates φ (raise q).2.1 = φ q.2.1 by simp [raise, boxCoordinates]]
    exact (congrArg (fun q => q.2.1.proj) hqe').symm
  have hti : t ∈ interior (G.domain e) := by
    rcases e with i | i
    · simp [EmbeddedRibbonGraph.domain]
    · show t ∈ interior (Icc (0 : ℝ) 1)
      rw [interior_Icc]
      by_contra hn
      obtain ⟨j, rfl⟩ : ∃ j : Fin 2, ((j : ℕ) : ℝ) = t := by
        rcases ht.1.eq_or_lt with h0 | h0
        · exact ⟨0, by simpa using h0⟩
        · exact ⟨1, by simpa using le_antisymm (not_lt.1 fun h' => hn ⟨h0, h'⟩) ht.2⟩
      have h2 := hB.height_of_end h.couponsAlong_eq hG i j hbox hcx
      simp at h2
      rcases h2 with h2 | h2 <;> norm_num at h2
  obtain ⟨m, hm, hm0, A, B, μ, hAB, hμ, hμe⟩ :=
    hB.exists_middle_meridian h.strandsAlong_box h.couponsAlong_eq hti hbox hcx (by simp)
  obtain rfl : m = 1 := by simpa using hm0.symm
  have hcol : G.strandColour e = highestWeightModule r α := by
    rcases hm with ⟨-, hV⟩ | ⟨h12, -⟩
    · exact hV
    · norm_num at h12
  rw [show loopHomologyClass γ = loopHomologyClass μ from loopHomologyClass_eq_of_smallTurn
    (ψ := boxCoordinates φ) (S := G.imageᶜ) (m := 1)
    hB.isLocalDiffeomorph_coordinates.contMDiff.continuous
    (fun a b ha hb hab hG' => ?_) isSmallTurn_circle hAB hγ hμe]
  · exact weightDegree_highestWeightModule_iff.1 (hcol ▸ hcomp e μ hμ)
  · obtain ⟨a1, a2⟩ := abs_lt.1 ha
    obtain ⟨b1, b2⟩ := abs_lt.1 hb
    have hst : (!₂[1 + a, b, 2] : E3) ∈ shortStrip :=
      ⟨by simp; norm_num, by simp; rw [abs_lt]; constructor <;> linarith,
        by simp [shortLeft_two]; linarith, by simp [shortRight_two]; linarith⟩
    obtain ⟨h1, h0⟩ := (h.mem_image_strip_iff hst).1 hG'
    simp [shortLeft_two] at h0 h1
    exact hab ⟨h0, h1⟩

end IsModificationWith

/-- The class of a local modification is non-integral on a loop. -/
theorem IsLocalModification.exists_omega_ne_int
    (hl : X.IsLocalModification G ω') :
    ∃ γ : C(Circle, ↥G.imageᶜ), ∀ m : ℤ,
      ω' (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ) := by
  obtain ⟨φ, P, W, α, f, g, h⟩ := isLocalModification_iff.1 hl
  have hsub : ∀ w : Circle,
      boxCoordinates φ !₂[1 + (w : ℂ).re / 16, (w : ℂ).im / 16, 2] ∈ G.imageᶜ := fun w hG => by
    have := (h.mem_image_strip_iff (shortLoop w).2.1).1 hG
    exact (shortLoop w).2.2 this
  let γ : C(Circle, ↥G.imageᶜ) := ⟨fun w => ⟨_, hsub w⟩, by
    refine Continuous.subtype_mk
      (h.isModificationBox.isLocalDiffeomorph_coordinates.contMDiff.continuous.comp ?_) _
    exact continuous_subtype_val.comp shortLoop.continuous⟩
  refine ⟨γ, fun m e => ?_⟩
  rw [h.omega_shortLoop (γ := γ) fun w => rfl] at e
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq).1 e)
  refine h.ne_int (m - 2 * k + 1 - r) ?_
  push_cast
  rw [zsmul_eq_mul] at hk
  linear_combination hk

end Canon.ColouredTriple

end
