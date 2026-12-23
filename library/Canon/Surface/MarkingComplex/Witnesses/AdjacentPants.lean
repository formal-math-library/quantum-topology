/-
Two adjacent pairs of pants in the four-holed sphere, each with two systems of seams.
-/
import Canon.Surface.MarkingComplex
import Canon.Surface.LegoGraph.Witnesses.FusionMove
import Canon.Lemmas.BordismPresentation.GenusZero.ImageMarking
import Canon.Lemmas.BordismPresentation.Markings.Nonstandard
import Canon.Lemmas.BordismPresentation.Markings.Transport
import Canon.Lemmas.Surface.EncirclingSeams

/-!
# Two adjacent pairs of pants

The circle `|z + 1| = 2` cuts the four-holed sphere into two pairs of pants which share it.  In
each of them the seams are either standard or encircling, which gives four markings with four
different classes.

* `Surface.AdjacentPants.marking`, `Surface.AdjacentPants.piece`.
* `Surface.AdjacentPants.not_disjoint_closure_piece`: the two pieces touch along the curve.
* `Surface.AdjacentPants.toClass_ne`: a change in one piece changes the class.
-/

open scoped Manifold ContDiff
open Set Surface Surface.Planar Surface.FusionWitness BordismPresentation.Markings

noncomputable section

namespace Surface.AdjacentPants

/-- The seams of a piece: encircling for `true`, standard for `false`. -/
def template : Bool → Set (Set ℂ)
  | true => encirclingSeams
  | false => standardSeams

/-- Both are systems of seams. -/
theorem isPantsSeams_template : ∀ t, Planar.IsPantsSeams (template t)
  | true => isPantsSeams_encirclingSeams
  | false => isPantsSeams_standardSeams

/-- The marking with the common curve and seams `t` inside and `u` outside. -/
def marking (t u : Bool) : Marking FusionWitness.eSurface :=
  markingOf isCut_fusion isPiece_inner isPiece_outer (isPantsSeams_template t)
    (isPantsSeams_template u)

/-- The inner pair of pants for `false`, the outer for `true`. -/
def piece : Bool → Set Sphere4
  | true => (FusionWitness.lift ∘ outerChart) '' openHoledDisc 2 pantsHoles
  | false => (FusionWitness.lift ∘ innerChart) '' openHoledDisc 2 pantsHoles

/-- The chart of the inner pair of pants. -/
theorem isPieceChart_inner (t u : Bool) : IsPieceChart FusionWitness.eSurface (marking t u).curves
    ((marking t u).points ∪ FusionWitness.eSurface.markedPoints) 2 pantsHoles
    (FusionWitness.lift ∘ innerChart) :=
  FusionWitness.isPieceChart isCut_fusion isPiece_inner

/-- The chart of the outer pair of pants. -/
theorem isPieceChart_outer (t u : Bool) : IsPieceChart FusionWitness.eSurface (marking t u).curves
    ((marking t u).points ∪ FusionWitness.eSurface.markedPoints) 2 pantsHoles
    (FusionWitness.lift ∘ outerChart) :=
  FusionWitness.isPieceChart (isCut_symm isCut_fusion) isPiece_outer

/-- Each piece is a pair of pants of each of the markings. -/
theorem isPants_piece (t u : Bool) : ∀ b, IsPants (marking t u) (piece b)
  | true => (isPieceChart_outer t u).2.2.1
  | false => (isPieceChart_inner t u).2.2.1

/-- The pieces as preimages of the two sides of the curve. -/
theorem piece_eq : piece false = Subtype.val ⁻¹' innerPiece ∧
    piece true = Subtype.val ⁻¹' outerPiece := by
  refine ⟨?_, ?_⟩
  · rw [piece, image_comp, image_open isPiece_inner, FusionWitness.lift_image (subset_carrier isCut_fusion)]
  · rw [piece, image_comp, image_open isPiece_outer,
      FusionWitness.lift_image (subset_carrier (isCut_symm isCut_fusion))]

/-- The pieces are disjoint. -/
theorem disjoint_piece : Disjoint (piece false) (piece true) := by
  rw [piece_eq.1, piece_eq.2]
  exact isCut_fusion.2.2.2.2.2.2.1.preimage _

/-- The point of the curve is in the closure of both pieces. -/
theorem lift_fusionPoint_mem_closure (b : Bool) :
    FusionWitness.lift fusionPoint ∈ closure (piece b) := by
  have key : ∀ {ψ : ℂ ≃ₜ ℂ} {W W' : Set ℂ}, IsCut fusionCurve fusionPoint W W' →
      IsPiece ψ W fusionCurve fusionPoint →
      FusionWitness.lift fusionPoint ∈ closure (Subtype.val ⁻¹' W) := by
    intro ψ W W' hc h
    obtain ⟨v, hv, e⟩ := h.2.2.2.2
    have h1 := image_closure_subset_closure_image continuous_subtype_val
      (mem_image_of_mem _ (PantsModel.vertex_mem_closure hv))
    rw [PantsModel.val_lift (PantsModel.vertices_subset hv).1,
      PantsModel.lift_image PantsModel.pants.inner_subset_carrier, Subtype.image_preimage_coe,
      inter_eq_right.2 PantsModel.pants.inner_subset_carrier, PantsModel.inner_eq] at h1
    have h2 := image_closure_subset_closure_image ψ.continuous (mem_image_of_mem ψ h1)
    rw [image_open h, e] at h2
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage,
      Subtype.image_preimage_coe, inter_eq_right.2 (subset_carrier hc),
      FusionWitness.val_lift (sphere4.inner_subset_carrier (hc.1 hc.2.1))]
    exact h2
  cases b
  · exact piece_eq.1 ▸ key isCut_fusion isPiece_inner
  · exact piece_eq.2 ▸ key (isCut_symm isCut_fusion) isPiece_outer

/-- The pieces touch: their closures share a point of the curve. -/
theorem not_disjoint_closure_piece : ¬ Disjoint (closure (piece false)) (closure (piece true)) :=
  not_disjoint_iff.2 ⟨_, lift_fusionPoint_mem_closure false, lift_fusionPoint_mem_closure true⟩

/-- The seams of the inner piece. -/
theorem seamsIn_inner (t u : Bool) : seamsIn (marking t u).seams (piece false) =
    (fun s => (FusionWitness.lift ∘ innerChart) '' s) '' template t :=
  seamsIn_eq isCut_fusion isPiece_inner isPiece_outer (isPantsSeams_template t)
    (isPantsSeams_template u)

/-- The seams of the outer piece. -/
theorem seamsIn_outer (t u : Bool) : seamsIn (marking t u).seams (piece true) =
    (fun s => (FusionWitness.lift ∘ outerChart) '' s) '' template u := by
  change seamsIn (seams _ _ _ _) _ = _
  rw [seams_comm]
  exact seamsIn_eq (isCut_symm isCut_fusion) isPiece_outer isPiece_inner
    (isPantsSeams_template u) (isPantsSeams_template t)

/-- Each seam lies in exactly one piece. -/
theorem seams_eq (t u : Bool) :
    (marking t u).seams \ seamsIn (marking t u).seams (piece false) =
        seamsIn (marking t u).seams (piece true) ∧
      (marking t u).seams \ seamsIn (marking t u).seams (piece true) =
        seamsIn (marking t u).seams (piece false) := by
  have meet : ∀ A ∈ (marking t u).seams,
      (A ∩ piece false).Nonempty ↔ ¬ (A ∩ piece true).Nonempty := by
    rw [piece_eq.1, piece_eq.2]
    rintro _ ⟨_, ⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩, rfl⟩
    · obtain ⟨h1, h2⟩ := seam_meets_only isCut_fusion isPiece_inner (isPantsSeams_template t) hA
      exact iff_of_true h1 fun h => h.ne_empty h2.inter_eq
    · obtain ⟨h1, h2⟩ :=
        seam_meets_only (isCut_symm isCut_fusion) isPiece_outer (isPantsSeams_template u) hA
      exact iff_of_false (fun h => h.ne_empty h2.inter_eq) (not_not.2 h1)
  constructor <;> ext A
  · exact ⟨fun h => ⟨h.1, by_contra fun h' => h.2 ⟨h.1, (meet A h.1).2 h'⟩⟩,
      fun h => ⟨h.1, fun h' => (meet A h.1).1 h'.2 h.2⟩⟩
  · exact ⟨fun h => ⟨h.1, (meet A h.1).2 fun h' => h.2 ⟨h.1, h'⟩⟩,
      fun h => ⟨h.1, fun h' => (meet A h.1).1 h.2 h'.2⟩⟩

/-- A change of the inner seams changes nothing outside the inner piece. -/
theorem agreeOutside_inner (t t' u : Bool) :
    Marking.AgreeOutside (piece false) (marking t u) (marking t' u) :=
  ⟨⟨_, subset_rfl, isPants_piece t u false⟩, ⟨_, subset_rfl, isPants_piece t' u false⟩, rfl, rfl,
    by rw [(seams_eq t u).1, (seams_eq t' u).1, seamsIn_outer, seamsIn_outer]⟩

/-- A change of the outer seams changes nothing outside the outer piece. -/
theorem agreeOutside_outer (t u u' : Bool) :
    Marking.AgreeOutside (piece true) (marking t u) (marking t u') :=
  ⟨⟨_, subset_rfl, isPants_piece t u true⟩, ⟨_, subset_rfl, isPants_piece t u' true⟩, rfl, rfl,
    by rw [(seams_eq t u).2, (seams_eq t u').2, seamsIn_inner, seamsIn_inner]⟩

/-- The markings have these two pairs of pants and no others. -/
theorem exists_eq_piece {t u : Bool} {P : Set Sphere4} (h : IsPants (marking t u) P) :
    ∃ b, P = piece b := by
  obtain ⟨x, hx, rfl⟩ := h
  have hx' : x ∈ piece false ∪ piece true := by
    have h := hx
    change x ∈ ((𝓡∂ 2).boundary Sphere4 ∪ ⋃₀ {FusionWitness.lift '' fusionCurve})ᶜ at h
    rw [cut_complement isCut_fusion.1, isCut_fusion.2.2.2.2.2.2.2, preimage_union, ← piece_eq.1,
      ← piece_eq.2] at h
    exact h
  have key : ∀ b, x ∈ piece b →
      connectedComponentIn ((𝓡∂ 2).boundary Sphere4 ∪ ⋃₀ (marking t u).curves)ᶜ x = piece b := by
    intro b hb
    obtain ⟨y, -, e⟩ := isPants_piece t u b
    rw [e] at hb ⊢
    exact (connectedComponentIn_eq hb).symm
  exact hx'.elim (fun h => ⟨false, key false h⟩) fun h => ⟨true, key true h⟩

/-- The seams of the choice `false` are standard and those of `true` are not. -/
theorem isStandardPants_piece_iff (t u : Bool) :
    (IsStandardPants (marking t u) (piece false) ↔ t = false) ∧
      (IsStandardPants (marking t u) (piece true) ↔ u = false) := by
  constructor
  · cases t
    · exact iff_of_true ⟨_, ⟨isPieceChart_inner false u, seamsIn_inner false u⟩, rfl⟩ rfl
    · exact iff_of_false
        (not_isStandardPants_of_encircling (isPieceChart_inner true u) rfl (seamsIn_inner true u))
        (by simp)
  · cases u
    · exact iff_of_true ⟨_, ⟨isPieceChart_outer t false, seamsIn_outer t false⟩, rfl⟩ rfl
    · exact iff_of_false
        (not_isStandardPants_of_encircling (isPieceChart_outer t true) rfl (seamsIn_outer t true))
        (by simp)

/-- An isotopy takes standard pairs of pants to standard ones, different ones to different ones. -/
theorem standard_of_toClass_eq {t u t' u' : Bool}
    (e : (marking t u).toClass = (marking t' u').toClass) :
    (t = false ∨ u = false → t' = false ∨ u' = false) ∧
      (t = false ∧ u = false → t' = false ∧ u' = false) := by
  obtain ⟨g, -, hg⟩ := exists_imageMarking_eq e
  have key : ∀ b, IsStandardPants (marking t u) (piece b) →
      ∃ b', piece b' = (g : Sphere4 ≃ₜ Sphere4) '' piece b ∧
        IsStandardPants (marking t' u') (piece b') := by
    intro b ⟨φ, hφ, hφb⟩
    have hP : IsPants (BordismPresentation.imageMarking g (marking t u))
        ((g : Sphere4 ≃ₜ Sphere4) '' piece b) :=
      BordismPresentation.isCutComponent_image g (isPants_piece t u b)
    rw [hg] at hP
    obtain ⟨b', hb'⟩ := exists_eq_piece hP
    refine ⟨b', hb'.symm, ?_⟩
    rw [← hb', ← hg]
    exact ⟨_, BordismPresentation.isStandardChart_comp g hφ, by rw [image_comp, hφb]⟩
  obtain ⟨s0, s1⟩ := isStandardPants_piece_iff t u
  obtain ⟨s0', s1'⟩ := isStandardPants_piece_iff t' u'
  refine ⟨fun h => ?_, fun ⟨ht, hu⟩ => ?_⟩
  · obtain ⟨b, hb⟩ : ∃ b, IsStandardPants (marking t u) (piece b) :=
      h.elim (fun ht => ⟨false, s0.2 ht⟩) fun hu => ⟨true, s1.2 hu⟩
    obtain ⟨b', -, hb'⟩ := key b hb
    cases b'
    exacts [Or.inl (s0'.1 hb'), Or.inr (s1'.1 hb')]
  · obtain ⟨b, hb, hbs⟩ := key false (s0.2 ht)
    obtain ⟨c, hc, hcs⟩ := key true (s1.2 hu)
    have hne : b ≠ c := by
      rintro rfl
      have h := image_injective.2 (g : Sphere4 ≃ₜ Sphere4).injective (hb.symm.trans hc)
      obtain ⟨y, hy⟩ := (BordismPresentation.Markings.isConnected_of_isCutComponent
        (isPants_piece t u false)).nonempty
      exact disjoint_left.1 disjoint_piece hy (h ▸ hy)
    cases b <;> cases c
    exacts [absurd rfl hne, ⟨s0'.1 hbs, s1'.1 hcs⟩, ⟨s0'.1 hcs, s1'.1 hbs⟩, absurd rfl hne]

/-- A change in one piece changes the class. -/
theorem toClass_ne (u : Bool) : (marking false u).toClass ≠ (marking true u).toClass ∧
    (marking u false).toClass ≠ (marking u true).toClass := by
  cases u
  · exact ⟨fun e => by simpa using (standard_of_toClass_eq e).2, fun e => by
      simpa using (standard_of_toClass_eq e).2⟩
  · exact ⟨fun e => by simpa using (standard_of_toClass_eq e).1, fun e => by
      simpa using (standard_of_toClass_eq e).1⟩

end Surface.AdjacentPants
