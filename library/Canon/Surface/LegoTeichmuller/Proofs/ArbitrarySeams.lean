/-
Markings with seams which are not standard are out of reach of the elementary moves.
-/
import Canon.Surface.LegoGraph
import Canon.Lemmas.Surface.PantsType
import Canon.Lemmas.BordismPresentation.GenusZero.ChartMarking
import Canon.Lemmas.BordismPresentation.GenusZero.HalfTwistChart
import Canon.Lemmas.BordismPresentation.Markings.Reseam
import Canon.Lemmas.BordismPresentation.Markings.Transport

/-!
# Arbitrary seams

The connectedness of the graph of the Lego–Teichmüller game is stated for standard markings.
For markings with arbitrary seams it is false: on the pair of pants, a surface of genus zero with
three boundary circles, the marking with seams around both holes is joined to no standard one by
twist, braiding, fusion and S-moves taken in either direction, on any representatives of the
classes on the way.

## Main results

* `BordismPresentation.ArbitrarySeams.exists_not_joined`: the marking.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar Surface.PantsModel

namespace BordismPresentation.ArbitrarySeams

/-- Without curves, a marking at which a braiding ends is standard, and so is the marking where
it starts. -/
theorem isStandard_of_isBraidingMove {M M' : Marking eSurface} (hc : M.curves = ∅)
    (h : M'.IsBraidingMove M) : M.IsStandard ∧ M'.IsStandard := by
  obtain ⟨φ, ⟨hφ, hs⟩, hc', hp', hs'⟩ := h
  have hU : φ '' openHoledDisc 2 pantsHoles = lift '' pants.inner :=
    eq_of_isCutComponent (hc ▸ hφ.2.2.1)
  have hmem : ∀ x ∈ ((𝓡∂ 2).boundary Pants ∪ ⋃₀ M.curves)ᶜ,
      x ∈ φ '' openHoledDisc 2 pantsHoles := fun x hx => by
    rw [hU, lift_image pants.inner_subset_carrier]
    rwa [hc, sdiff_boundary] at hx
  have hall : seamsIn M.seams (φ '' openHoledDisc 2 pantsHoles) = M.seams :=
    subset_antisymm (fun _ hA => hA.1) fun A hA => ⟨hA, by
      obtain ⟨y, hyA, hy⟩ := M.seam_meets A hA
      exact ⟨y, hyA, hmem y hy⟩⟩
  refine ⟨fun x hx => ⟨φ, ⟨hφ, hs⟩, hmem x hx⟩, fun x hx => ?_⟩
  rw [hall, sdiff_self, empty_union] at hs'
  have hopen : (φ ∘ halfTwist) '' openHoledDisc 2 pantsHoles =
      φ '' openHoledDisc 2 pantsHoles := by rw [image_comp, halfTwist_image_open]
  refine ⟨φ ∘ halfTwist, ⟨hc'.symm ▸ hp'.symm ▸ isPieceChart_comp_halfTwist hφ, ?_⟩,
    hopen ▸ hmem x (hc' ▸ hx)⟩
  have hall' : seamsIn M'.seams (φ '' openHoledDisc 2 pantsHoles) = M'.seams :=
    subset_antisymm (fun _ hA => hA.1) fun A hA => ⟨hA, by
      obtain ⟨y, hyA, hy⟩ := M'.seam_meets A hA
      exact ⟨y, hyA, hmem y (hc' ▸ hy)⟩⟩
  rw [hopen, hall', hs']
  exact image_congr fun s _ => (image_comp _ _ _).symm

/-- Markings of one class are images of each other, so one is standard if the other is. -/
theorem isStandard_of_toClass_eq {M N : Marking eSurface} (h : M.toClass = N.toClass)
    (hM : M.IsStandard) : N.IsStandard := by
  obtain ⟨g, -, rfl⟩ := Markings.exists_imageMarking_eq h
  exact isStandard_imageMarking g hM

/-- Some elementary move leads from the one class to the other. -/
def IsMoveClass (a b : MarkingClass eSurface) : Prop :=
  ∃ M M' : Marking eSurface, M.toClass = a ∧ M'.toClass = b ∧
    (M.IsTwistMove M' ∨ M.IsBraidingMove M' ∨ M.IsFusionMove M' ∨ M.IsSMove M')

/-- Among markings of the pair of pants without curves, a move joins standard classes only to
standard ones. -/
theorem isStandard_iff_of_isMoveClass {a b : MarkingClass eSurface} (h : IsMoveClass a b) :
    (∃ A : Marking eSurface, A.toClass = a ∧ A.curves = ∅ ∧ ¬ A.IsStandard) ↔
      ∃ B : Marking eSurface, B.toClass = b ∧ B.curves = ∅ ∧ ¬ B.IsStandard := by
  obtain ⟨M, M', rfl, rfl, hm⟩ := h
  have hclass : ∀ {A B : Marking eSurface}, A.toClass = B.toClass →
      A.curves = ∅ → ¬ A.IsStandard → B.curves = ∅ ∧ ¬ B.IsStandard := by
    intro A B e hA hA'
    obtain ⟨k, -, hk, -, -⟩ := Quotient.exact e
    exact ⟨by rw [hk, hA, image_empty], fun hB => hA' (isStandard_of_toClass_eq e.symm hB)⟩
  have himg : ∀ {h : homeoGroup eSurface.orientation (∅ : Set Pants)},
      Marking.IsImage (h : Pants ≃ₜ Pants) M M' →
      ((M.curves = ∅ ↔ M'.curves = ∅) ∧ (M.IsStandard ↔ M'.IsStandard)) := by
    intro h hi
    obtain rfl := eq_imageMarking h hi
    refine ⟨image_eq_empty.symm, fun hM => isStandard_imageMarking h hM, fun hM => ?_⟩
    have := isStandard_imageMarking h⁻¹ hM
    rwa [← imageMarking_mul, inv_mul_cancel, imageMarking_one] at this
  have hiff : (M.curves = ∅ ∧ ¬ M.IsStandard) ↔ (M'.curves = ∅ ∧ ¬ M'.IsStandard) := by
    rcases hm with ⟨c, t, -, -, hi⟩ | hb | hf | hS
    · rw [(himg hi).1, (himg hi).2]
    · have hc' : M.curves = M'.curves := hb.elim fun φ h => h.2.1
      refine ⟨fun h => absurd (isStandard_of_isBraidingMove (hc' ▸ h.1) hb).2 h.2,
        fun h => absurd (isStandard_of_isBraidingMove h.1 hb).1 h.2⟩
    · obtain ⟨c, hc, φ, -, -, -, -, hc', -⟩ := hf
      constructor <;> rintro ⟨h, -⟩
      · simp [h] at hc
      · exact absurd (hc' ▸ h) (insert_nonempty _ _).ne_empty
    · obtain ⟨c, hc, φ, -, -, tc, tb, t, -, -, -, hi⟩ := hS
      rw [(himg (h := t⁻¹) hi.symm).1, (himg (h := t⁻¹) hi.symm).2]
  constructor
  · rintro ⟨A, hA, h1, h2⟩
    exact ⟨M', rfl, hiff.1 (hclass hA h1 h2)⟩
  · rintro ⟨B, hB, h1, h2⟩
    exact ⟨M, rfl, hiff.2 (hclass hB h1 h2)⟩

/-- Some marking of the pair of pants has no curves and no standard seams. -/
theorem exists_not_isStandard : ∃ M : Marking eSurface, M.curves = ∅ ∧ ¬ M.IsStandard := by
  have hcover : ∀ x ∈ ((𝓡∂ 2).boundary Pants ∪ ⋃₀ (∅ : Set (Set Pants)))ᶜ,
      x ∈ lift '' openHoledDisc 2 pantsHoles := fun x hx => by
    rw [sdiff_boundary] at hx
    exact ⟨x, inner_eq ▸ hx, lift_val x⟩
  let P : PantsChartData eSurface :=
    { curves := ∅
      points := ∅
      charts := {lift}
      finite_curves := finite_empty
      isSimpleClosedCurve := fun c hc => absurd hc (notMem_empty c)
      pairwise_disjoint := pairwise_empty _
      disjoint_boundary := fun c hc => absurd hc (notMem_empty c)
      points_subset := empty_subset _
      existsUnique_point := fun c hc => absurd hc (notMem_empty c)
      isPieceChart := fun _ h => mem_singleton_iff.1 h ▸ isPieceChart_lift
      eq_of_inter_nonempty := fun _ h _ h' _ => h.trans h'.symm
      cover := fun x hx => ⟨lift, rfl, hcover x hx⟩ }
  obtain ⟨N, hc, -, hN⟩ := Markings.exists_forall_not_isStandardPants P.marking
  refine ⟨N, hc, fun hstd => ?_⟩
  have h0 : (0 : ℂ) ∈ pants.inner := by
    rw [inner_eq, mem_openHoledDisc_pants]
    norm_num
  obtain ⟨φ, hφ, -⟩ := hstd (lift 0) (by
    rw [hc, show P.marking.curves = ∅ from rfl, sdiff_boundary, mem_preimage,
      val_lift (pants.inner_subset_carrier h0)]
    exact h0)
  exact hN _ hφ.1.2.2.1 ⟨φ, hφ, rfl⟩

/-- **Arbitrary seams break connectedness.**  The pair of pants, of genus zero with three
boundary circles, has a marking whose class no sequence of moves, in either direction, joins to
the class of a standard marking. -/
theorem exists_not_joined : IsOfType Pants 0 3 0 ∧
    ∃ M : Marking eSurface, ∀ N : Marking eSurface, N.IsStandard →
      ¬ Relation.EqvGen IsMoveClass M.toClass N.toClass := by
  obtain ⟨M₀, hM₀, hM₀'⟩ := exists_not_isStandard
  refine ⟨isOfType_pantsSurface, M₀, fun N hN h => ?_⟩
  have key : ∀ {a b}, Relation.EqvGen IsMoveClass a b →
      ((∃ A : Marking eSurface, A.toClass = a ∧ A.curves = ∅ ∧ ¬ A.IsStandard) ↔
        ∃ B : Marking eSurface, B.toClass = b ∧ B.curves = ∅ ∧ ¬ B.IsStandard) := fun h => by
    induction h with
    | rel a b h => exact isStandard_iff_of_isMoveClass h
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨B, hB, -, hB'⟩ := (key h).1 ⟨_, rfl, hM₀, hM₀'⟩
  exact hB' (isStandard_of_toClass_eq hB.symm hN)

end BordismPresentation.ArbitrarySeams
