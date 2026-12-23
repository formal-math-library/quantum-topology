import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Approximation
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnTurningEnds
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ShelledFamily
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurningFamily
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurningWord
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Existence
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.VertexMoves
import Canon.Other.Proofs.Lemmas.Knot.Tangle.WordIsotopy

/-!
# Isotopic drawings of ribbon graphs between rows have isotopic words

A turning family leads from one drawing through the isotopy to the other one with turned coupons
and carries the word of the polygons along; taking the turns out gives the word of the second
drawing.
-/

noncomputable section

open CategoryTheory Set Filter
open scoped Manifold

namespace Canon.Skein.RibbonLevel

open SlicedTangle RibbonGraphCategory

universe u v

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V (𝓡 2) Plane} {T T' : SkeinDiagram X Y}

/-- Regular layouts near a layout round which all are admissible and fine have one word. -/
lemma sameWord_of_isNear {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    {S : Shape κ Coupon} (L : Layout S) (η : ℝ)
    (hgood : ∀ L', L.IsNear L' η → L'.IsAdmissible ∧ L'.IsFine) (L₁ L₂ : Layout S)
    (h₁ : L.IsNear L₁ η) (h₂ : L.IsNear L₂ η) (r₁ : L₁.IsRegular) (r₂ : L₂.IsRegular) :
    SameWord L₁ L₂ :=
  ⟨h₂.1.trans h₁.1.symm, h₂.2.1.trans h₁.2.1.symm,
    (Layout.wordIsotopic_word_of_isNear hgood h₁ h₂ r₁ r₂).cast (by rw [h₁.1]) (by rw [h₁.2.1])⟩

/-- Isotopic drawings between rows are diagrams of one class. -/
theorem wordIsotopic_of_isIsotopic (hX : IsRow X) (hY : IsRow Y)
    {d d' : SlicedTangle V (CouponColour V) (rowEnds X) (rowEnds Y)}
    (hd : IsDrawing (T.picture.map cubePoint) d) (hd' : IsDrawing (T'.picture.map cubePoint) d')
    (h : T.IsIsotopic T') : WordIsotopic (rowEnds X) (rowEnds Y) d.slices d'.slices := by
  obtain ⟨F⟩ := nonempty_turningFamily hd hd' h
  obtain ⟨S⟩ := F.graph.nonempty_shelling
  let g : ℝ → TurningTime := fun u => .inl (projIcc 0 1 zero_le_one u)
  have hg : Continuous g := continuous_inl.comp continuous_projIcc
  let g' : ℝ → TurningTime := fun _ => .inr ()
  have hg' : Continuous g' := continuous_const
  have hR : ∀ s ∈ Icc (0 : ℝ) 1, (S.family g hg).IsRibbon s := fun s _ => S.isRibbon_family hg s
  have hg0 : g 0 = .inl 0 := by simp [g, projIcc_left]
  have hg1 : g 1 = .inl 1 := by simp [g, projIcc_right]
  obtain ⟨N, hchain, hturn, hT, hT'⟩ := ((Strands.Family.eventually_rel_zero_one hR).and
    ((TurningFamily.eventually_sameWord_turned F S (fun L η _ => sameWord_of_isNear L η) hg hg'
        (s := 1) (s' := 0) hg1 rfl hd').and
      ((TurningFamily.exists_isNear_start F S hg hX hY hg0 hd).and
        (TurningFamily.exists_isNear_straight F S hg' hX hY (s := 0) rfl hd')))).exists
  obtain ⟨η, hη, hchain⟩ := hchain SameWord (fun _ _ _ => SameWord.trans)
    fun L η _ => sameWord_of_isNear L η
  obtain ⟨η', hη', hturn⟩ := hturn
  obtain ⟨L, hL, hLr, hLw⟩ := hT η hη
  obtain ⟨L', hL', hLr', hLw'⟩ := hT' η' hη'
  obtain ⟨M, hMr, hM⟩ := ((S.family g hg).polygon N 1).exists_isRegular_isNear (lt_min hη hη')
  have hLM : SameWord L L' := (hchain L M hL (hM.mono (min_le_left _ _)) hLr hMr).trans
    (hturn M L' (hM.mono (min_le_right _ _)) hL' hMr hLr')
  have h₀ : levelEnds ((diagramStrands T).shape N).bottom L.bottom = rowEnds X := by
    rw [hL.1]; exact levelEnds_objectLevel hX
  have h₁ : levelEnds ((diagramStrands T).shape N).top L.top = rowEnds Y := by
    rw [hL.2.1]; exact levelEnds_objectLevel hY
  exact hLw.symm.trans ((hLM.2.2.cast h₀ h₁).trans hLw')

/-- A diagram between rows has one class. -/
theorem eq_of_isClassOf (hX : IsRow X) (hY : IsRow Y)
    {c c' : (⟨rowEnds X⟩ : DiagramCategory V (CouponColour V)) ⟶ ⟨rowEnds Y⟩}
    (h : IsClassOf c T) (h' : IsClassOf c' T) : c = c' := by
  obtain ⟨U, d, hU, hd, rfl⟩ := h
  obtain ⟨U', d', hU', hd', rfl⟩ := h'
  exact DiagramCategory.homMk_eq_of_wordIsotopic
    (wordIsotopic_of_isIsotopic hX hY hd hd'
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hU) hU'))

/-- Every diagram between rows has exactly one class. -/
theorem existsUnique_isClassOf (hX : IsRow X) (hY : IsRow Y) (T : SkeinDiagram X Y) :
    ∃! c, IsClassOf c T :=
  let ⟨c, hc⟩ := exists_isClassOf hX hY T
  ⟨c, hc, fun _ h => eq_of_isClassOf hX hY h hc⟩

end Canon.Skein.RibbonLevel

end
