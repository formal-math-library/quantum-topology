import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingFree
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.Reversal
import Canon.Other.Proofs.Skein.CurveLift

/-!
# Turning the thickening upside down

The flip of the heights reverses the orientation of a thickened surface. It sends a flat lift to
the same curve framed downwards, and turning a framing by half a turn keeps the class, so it
fixes the classes of flat lifts.
-/

noncomputable section

open Module Function
open scoped Manifold ContDiff Real

namespace Canon.Skein

section HalfTurn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}

/-- Reversing the framing of a knot keeps its class. -/
theorem mk_eq_of_framing_neg (hE : finrank ℝ E = 3) {L L' : FramedLink I M}
    (hL : L.numComponents = 1) (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (h : ∀ i t, L'.band (e i) t = (⟨(L.band i t).proj, -(L.band i t).2⟩ : TangentBundle I M)) :
    SkeinModule.mk o R A L' = SkeinModule.mk o R A L := by
  classical
  let i : Fin L.numComponents := ⟨0, hL ▸ Nat.zero_lt_one⟩
  have hi : ∀ j, j = i := fun j => Fin.ext (by simp [i]; omega)
  obtain ⟨u, hu, hup, huproj, hpos⟩ := exists_positive_normal hE o
    (L.isFramedLinkBand.smooth i) (L.isFramedLinkBand.periodic i)
    (L.isFramedLinkBand.independent i)
  have huN : IsNormalField L i u := ⟨hu, hup, huproj, fun t => by
    obtain ⟨f, -, -, hf⟩ := hpos t
    refine (linearIndependent_triple_iff hE).1 (Decidable.by_contra fun hdep => hf.ne' ?_)
    exact f.map_linearDependent _ hdep⟩
  have h0 : IsAngle (fun _ => (0 : ℝ)) 0 := ⟨contDiff_const, fun t => by simp⟩
  have hπ : IsAngle (fun _ => π) 0 := ⟨contDiff_const, fun t => by simp⟩
  have hkey := mk_rotatedLink_eq (o := o) (R := R) (A := A) huN hπ h0
  rw [SkeinModule.mk_eq_mk_of_isIsotopic (L := rotatedLink huN hπ) (L' := L')
      (FramedLink.isIsotopic_of_band_eq e fun j => ?_),
    SkeinModule.mk_eq_mk_of_isIsotopic (L := rotatedLink huN h0) (L' := L)
      (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun j => ?_)] at hkey
  · exact hkey
  · rw [hi j]
    funext t
    show (L.band i t) = update L.band i (fun t => rotatedPoint (L.band i t) (u t) 0) i t
    rw [update_self]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show modelVec (I := I) (L.band i t).2 =
      Real.cos 0 • modelVec (I := I) (L.band i t).2 + Real.sin 0 • modelVec (I := I) (u t).2
    simp
  · rw [hi j]
    funext t
    show L'.band (e i) t = update L.band i (fun t => rotatedPoint (L.band i t) (u t) π) i t
    rw [update_self, h]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show -modelVec (I := I) (L.band i t).2 =
      Real.cos π • modelVec (I := I) (L.band i t).2 + Real.sin π • modelVec (I := I) (u t).2
    simp

end HalfTurn

/-- The flip of the heights, `h ↦ 1 - h`. -/
def flipHeight (h : openUnitInterval) : openUnitInterval :=
  ⟨1 - h, by linarith [h.2.2], by linarith [h.2.1]⟩

lemma flipHeight_middleHeight : flipHeight middleHeight = middleHeight :=
  Subtype.ext (by norm_num [flipHeight, middleHeight])

lemma contMDiff_flipHeight : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ flipHeight :=
  (ContMDiff.subtypeVal_comp_iff openUnitInterval _).1
    (contDiff_const.sub contDiff_id |>.contMDiff.comp contMDiff_subtype_val)

lemma mfderiv_flipHeight (t : openUnitInterval) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) flipHeight t = -ContinuousLinearMap.id ℝ ℝ := by
  have hv : ∀ u : openUnitInterval,
      MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) u := fun u =>
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have haff : HasFDerivAt (fun x : ℝ => 1 - x) (-ContinuousLinearMap.id ℝ ℝ) (t : ℝ) :=
    (hasFDerivAt_id (t : ℝ)).const_sub 1
  have h1 := mfderiv_comp t (hv (flipHeight t)) (contMDiff_flipHeight.mdifferentiableAt (by simp))
  have h2 := mfderiv_comp (g := fun x : ℝ => 1 - x) t
    haff.differentiableAt.mdifferentiableAt (hv t)
  rw [show (fun x : ℝ => 1 - x) ∘ (Subtype.val : openUnitInterval → ℝ) =
    Subtype.val ∘ flipHeight from rfl, h1, mfderiv_opens_val, mfderiv_opens_val,
    mfderiv_eq_fderiv, haff.fderiv] at h2
  exact h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The thickening turned upside down. -/
def flipMap (p : F × openUnitInterval) : F × openUnitInterval := (p.1, flipHeight p.2)

lemma contMDiff_flipMap :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (flipMap : F × openUnitInterval → _) :=
  contMDiff_fst.prodMk (contMDiff_flipHeight.comp contMDiff_snd)

lemma flipMap_injective : Injective (flipMap : F × openUnitInterval → _) := fun p q h => by
  simp only [flipMap, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Subtype.ext (sub_right_injective (congrArg Subtype.val h.2)))

lemma isOrientationReversing_flipHeight :
    IsOrientationReversing heightOrientation heightOrientation flipHeight := fun t => by
  have ht : heightOrientation.orient (flipHeight t) = heightOrientation.orient t := by
    simp only [heightOrientation, ManifoldOrientation.real,
      ManifoldOrientation.restrict_ofVectorSpace_orient]
  rw [ManifoldOrientation.neg_orient, ht]
  show PreservesOrientation (mfderiv 𝓘(ℝ) 𝓘(ℝ) flipHeight t).toLinearMap _ _
  rw [mfderiv_flipHeight]
  refine (preservesOrientation_or_neg ⟨fun a b hab => neg_injective hab, fun a => ⟨-a, neg_neg a⟩⟩
    (heightOrientation.orient t) (heightOrientation.orient t)).resolve_left fun h => ?_
  have := (preservesOrientation_self_iff_det_pos _ _).1 h
  simp at this
  linarith

/-- The flip reverses the orientation of the thickening. -/
lemma isOrientationReversing_flipMap (o : ManifoldOrientation I F) :
    IsOrientationReversing (thickeningOrientation o) (thickeningOrientation o)
      (flipMap : F × openUnitInterval → _) := by
  rw [IsOrientationReversing, show -thickeningOrientation o = o.prod (-heightOrientation) from
    ManifoldOrientation.neg_prod_right _ _]
  exact (isOrientationPreserving_id o).prodMap isOrientationReversing_flipHeight
    mdifferentiable_id (contMDiff_flipHeight.mdifferentiable (by simp))

/-- The flip fixes the class of a flat lift, at every parameter. -/
theorem mk_map_flipMap_flatLift [T2Space F] (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F)
    (R : Type*) [CommRing R] (A : Rˣ) (γ : SimpleClosedCurve I F) :
    SkeinModule.mk (thickeningOrientation o) R A (γ.flatLift.map contMDiff_flipMap
        flipMap_injective (isOrientationReversing_flipMap o).injective_mfderiv) =
      SkeinModule.mk (thickeningOrientation o) R A γ.flatLift := by
  refine mk_eq_of_framing_neg (by simp [finrank_prod, hE]) rfl (Equiv.refl _) fun i t => ?_
  show tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) flipMap (γ.flatBand t) = _
  refine Bundle.TotalSpace.ext (Prod.ext rfl flipHeight_middleHeight) (heq_of_eq ?_)
  show mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Prod.map id flipHeight) (γ t, middleHeight)
    ((0, 1) : E × ℝ) = -((0, 1) : E × ℝ)
  rw [(((hasMFDerivAt_id (I := I) (γ t))).prodMap
    (contMDiff_flipHeight.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv, mfderiv_flipHeight]
  refine Prod.ext ?_ rfl
  show mfderiv I I id (γ t) 0 = -(0 : E)
  rw [neg_zero]
  exact ContinuousLinearMap.map_zero _

end Canon.Skein

end
