import Canon.Other.Proofs.Lemmas.Skein.FramingParity.Relation
import Canon.Other.Proofs.Skein.SkeinAlgebra

/-!
# The framing sign of a stack

The framing sign of a link in space is the product over its components, and pushing a link
vertically in a thickened surface is an isotopy. So the sign is multiplicative under stacking.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Skein.FrameParity

variable {L L₁ L₂ : FramedLink (𝓡 3) E3}

/-- Isotopic links in space have the same framing sign. -/
theorem frameSign_of_isIsotopic (h : L₁.IsIsotopic L₂) : frameSign L₁ = frameSign L₂ := by
  induction h with
  | rel x y hxy => rw [frameSign, frameSign, linkTrace_liftLink_of_isotopyStep hxy]
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The lift of a component depends on its band alone. -/
lemma curveMap_liftLink_congr {i : Fin L₁.numComponents} {j : Fin L₂.numComponents}
    (h : L₁.band i = L₂.band j) : curveMap (liftLink L₁) i = curveMap (liftLink L₂) j := by
  refine ContinuousMap.ext fun t => ?_
  show (liftLink L₁).curve i t = (liftLink L₂).curve j t
  refine (curve_liftLink L₁ i t).trans (Eq.trans ?_ (curve_liftLink L₂ j t).symm)
  refine Subtype.ext ?_
  have hc : L₁.curve i = L₂.curve j :=
    funext fun s => congrArg Bundle.TotalSpace.proj (congrFun h s)
  have hv : framing L₁ i t = framing L₂ j t :=
    congrArg (fun p : TangentBundle (𝓡 3) E3 => (p.2 : E3)) (congrFun h t)
  simp only [framedLine, tangent, hc, hv]

/-- A link made of the components of two links has the product of their signs. -/
theorem frameSign_of_components (e : Fin L₁.numComponents ⊕ Fin L₂.numComponents ≃
      Fin L.numComponents) (h₁ : ∀ i, L.band (e (.inl i)) = L₁.band i)
    (h₂ : ∀ i, L.band (e (.inr i)) = L₂.band i) :
    frameSign L = frameSign L₁ * frameSign L₂ := by
  have htr : linkTrace frameRep (liftLink L) =
      linkTrace frameRep (liftLink L₁) * linkTrace frameRep (liftLink L₂) := by
    refine (Fintype.prod_equiv e _ _ fun _ => rfl).symm.trans ?_
    rw [Fintype.prod_sum_type]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i _ => by rw [curveMap_liftLink_congr (h₁ i)])
      (Finset.prod_congr rfl fun i _ => by rw [curveMap_liftLink_congr (h₂ i)])
  obtain ⟨r₁, hr₁, e₁⟩ := exists_linkTrace_liftLink L₁
  obtain ⟨r₂, hr₂, e₂⟩ := exists_linkTrace_liftLink L₂
  simp only [frameSign, htr, e₁, e₂, ← Complex.ofReal_mul, Complex.ofReal_re]
  rcases lt_or_gt_of_ne hr₁ with a | a <;> rcases lt_or_gt_of_ne hr₂ with b | b
  · simp [a.not_gt, b.not_gt, mul_pos_of_neg_of_neg a b]
  · simp [a.not_gt, b, (mul_neg_of_neg_of_pos a b).not_gt]
  · simp [a, b.not_gt, (mul_neg_of_pos_of_neg a b).not_gt]
  · simp [a, b, mul_pos a b]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The sign of the image of a stack in space is the product of the signs. -/
theorem frameSign_map_stack (L K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    {e : F × openUnitInterval → E3} (he : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ e)
    (hinj : Function.Injective e)
    (himm : ∀ x, Function.Injective (mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) e x)) :
    frameSign ((L.stack K).map he hinj himm) =
      frameSign (L.map he hinj himm) * frameSign (K.map he hinj himm) := by
  rw [← frameSign_of_isIsotopic ((FramedLink.isIsotopic_map_vmap upperHalf L).map he hinj himm),
    ← frameSign_of_isIsotopic ((FramedLink.isIsotopic_map_vmap lowerHalf K).map he hinj himm)]
  refine frameSign_of_components finSumFinEquiv (fun i => funext fun t => ?_)
    (fun i => funext fun t => ?_)
  · show tangentMap (I.prod 𝓘(ℝ)) (𝓡 3) e ((L.stack K).band (Fin.castAdd K.numComponents i) t) = _
    refine (congrArg (tangentMap (I.prod 𝓘(ℝ)) (𝓡 3) e)
      (congrFun (FramedLink.stack_band_left L K i) t)).trans ?_
    rw [raise_eq_vmap]
    rfl
  · show tangentMap (I.prod 𝓘(ℝ)) (𝓡 3) e ((L.stack K).band (Fin.natAdd L.numComponents i) t) = _
    refine (congrArg (tangentMap (I.prod 𝓘(ℝ)) (𝓡 3) e)
      (congrFun (FramedLink.stack_band_right L K i) t)).trans ?_
    rw [lower_eq_vmap]
    rfl

end Canon.Skein.FrameParity

end
