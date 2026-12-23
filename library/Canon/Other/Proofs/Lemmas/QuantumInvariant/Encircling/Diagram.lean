import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRibbon
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationTurn
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.HalfTurn

/-!
# Circles round bundles of strands

Closing the last strand of a diagram on its right evaluates to the partial trace over its colour.
In particular a circle round a bundle evaluates to the partial trace of a double braiding, and a
full turn of a bundle evaluates to the twist or its inverse.

## Main definitions

* `Canon.SlicedTangle.closeStrand`: the last strand of a diagram closed up on the right.
* `Canon.SlicedTangle.encircling`: a circle round a bundle, drawn by its two arms.

## Main results

* `Canon.SlicedTangle.eval_closeStrand`
* `Canon.SlicedTangle.eval_encircling`
* `Canon.SlicedTangle.eval_fullTurn_pos`, `Canon.SlicedTangle.eval_fullTurn_neg`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.SlicedTangle

universe v u w w'

open Generator

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

/-- The last, upward strand of a diagram closed up on the right. -/
def closeStrand (s : List (TangleEnd κ)) (δ : κ)
    (M : SlicedTangle κ Coupon (s ++ [(δ, true)]) (s ++ [(δ, true)])) :
    SlicedTangle κ Coupon s s :=
  (((ofGenerator (cup (δ, true))).whiskerLeft s).copy (by simp [Generator.src])
      (t' := (s ++ [(δ, true)]) ++ [(δ, false)]) (by simp [Generator.tgt, TangleEnd.flip])).comp
    ((M.whiskerRight [(δ, false)]).comp
      (((ofGenerator (cap (δ, true))).whiskerLeft s).copy
        (by simp [Generator.src, TangleEnd.flip]) (by simp [Generator.tgt])))

/-- A diagram whose last strand is closed up on the right evaluates to the partial trace over the
colour of that strand. -/
theorem eval_closeStrand (s : List (TangleEnd κ)) (δ : κ)
    (M : SlicedTangle κ Coupon (s ++ [(δ, true)]) (s ++ [(δ, true)])) :
    (closeStrand s δ M).eval F G = rightPartialTrace (F δ)
      ((endsSnocIso F s (δ, true)).inv ≫ M.eval F G ≫ (endsSnocIso F s (δ, true)).hom) := by
  rw [closeStrand, eval_comp, eval_comp, eval_copy, eval_copy, eval_whiskerLeft,
    eval_whiskerLeft, eval_whiskerRight, eval_ofGenerator, eval_ofGenerator]
  simp only [padLeft, padRight, Category.assoc]
  have k : ∀ {X W W' A B B' S₀ : C} (i : A ≅ X ⊗ (W ⊗ 𝟙_ C)) (j : B ≅ A ⊗ (W' ⊗ 𝟙_ C))
      (m : B' ≅ X ⊗ (W ⊗ (W' ⊗ 𝟙_ C))) (e : B' = B) (n : S₀ ≅ X ⊗ 𝟙_ C) (q : X = S₀)
      (η : 𝟙_ C ⟶ W ⊗ W') (ε : W ⊗ W' ⟶ 𝟙_ C) (g : A ⟶ A),
      j.hom ≫ i.hom ▷ (W' ⊗ 𝟙_ C) = eqToHom e.symm ≫ m.hom ≫
          X ◁ (W ◁ (λ_ (W' ⊗ 𝟙_ C)).inv ≫ (α_ W (𝟙_ C) (W' ⊗ 𝟙_ C)).inv) ≫ (α_ _ _ _).inv →
      eqToHom q ≫ n.hom = (ρ_ X).inv →
      eqToHom q ≫ n.hom ≫ X ◁ (η ≫ W ◁ (ρ_ W').inv) ≫ m.inv ≫ eqToHom e ≫ j.hom ≫
          g ▷ _ ≫ j.inv ≫ eqToHom e.symm ≫ m.hom ≫
            X ◁ (W ◁ (ρ_ W').hom ≫ ε) ≫ n.inv ≫ eqToHom q.symm =
        (ρ_ X).inv ≫ X ◁ η ≫ (α_ X W W').inv ≫
          ((X ◁ (ρ_ W).inv ≫ i.inv) ≫ g ≫ i.hom ≫ X ◁ (ρ_ W).hom) ▷ W' ≫ (α_ X W W').hom ≫
            X ◁ ε ≫ (ρ_ X).hom := by
    intro X W W' A B B' S₀ i j m e n q η ε g h₁ h₂
    subst e q
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₁ h₂ ⊢
    obtain rfl : n = (ρ_ X).symm := Iso.ext h₂
    have h₃ : i.inv ▷ (W' ⊗ 𝟙_ C) ≫ j.inv = (α_ _ _ _).hom ≫
        X ◁ ((α_ W (𝟙_ C) (W' ⊗ 𝟙_ C)).hom ≫ W ◁ (λ_ (W' ⊗ 𝟙_ C)).hom) ≫ m.inv := by
      have := congrArg Iso.inv (Iso.ext h₁ : j ≪≫ whiskerRightIso i _ =
        m ≪≫ whiskerLeftIso X (whiskerLeftIso W (λ_ (W' ⊗ 𝟙_ C)).symm ≪≫ (α_ _ _ _).symm) ≪≫
          (α_ _ _ _).symm)
      simpa only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv,
        whiskerLeft_comp, Category.assoc] using this
    have hg : g ▷ (W' ⊗ 𝟙_ C) =
        i.hom ▷ _ ≫ (i.inv ≫ g ≫ i.hom) ▷ _ ≫ i.inv ▷ _ := by
      simp
    rw [hg]
    simp only [Category.assoc]
    rw [reassoc_of% h₁, reassoc_of% h₃]
    simp only [Iso.inv_hom_id_assoc, Iso.symm_hom, Iso.symm_inv]
    monoidal
  refine (k (tensorListAppendIso _ s [(δ, true)]) _
    (tensorListAppendIso _ s [(δ, true), (δ, false)])
    (congrArg (endsObject F) (by simp)) (tensorListAppendIso _ s [])
    (congrArg (endsObject F) (List.append_nil s).symm) (η_ (F δ) (F δ)ᘁ)
    (RibbonCategory.leftEvaluation (F δ)) _ ?_ ?_).trans ?_
  · exact tensorListAppendIso_assoc (endObject F) s [(δ, true)] [(δ, false)]
  · rw [tensorListAppendIso_nil_right]
    simp
  · rw [rightPartialTrace, pivotalEvaluation_eq_leftEvaluation]
    rfl

/-- The word of a circle of colour `δ` round the bundle `s`: from a minimum on the left of the
bundle the downward arm and then the upward arm pass to the right, where they meet in a maximum.
The upward arm lies on top exactly if `o` holds, the downward one if it does not. -/
def encirclingWord (o : Bool) (s : List (TangleEnd κ)) (δ : κ) : List (Slice κ Coupon) :=
  ⟨[], .cup (δ, true), s⟩ ::
    ((braidWord (!o) [(δ, false)] s).map (Slice.whisker · [(δ, true)] []) ++
      ((braidWord o [(δ, true)] s).map (Slice.whisker · [] [(δ, false)]) ++
        [⟨s, .cap (δ, true), []⟩]))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [RibbonCategory C] in
theorem isPath_encirclingWord (o : Bool) (s : List (TangleEnd κ)) (δ : κ) :
    IsPath (Coupon := Coupon) s (encirclingWord o s δ) s := by
  refine ⟨rfl, IsPath.append (t := (δ, true) :: (s ++ [(δ, false)])) ?_
    (IsPath.append (t := s ++ [(δ, true), (δ, false)]) ?_ ?_)⟩
  · simpa [Slice.tgt, Generator.tgt, TangleEnd.flip] using
      (isPath_braidWord (Coupon := Coupon) (!o) [(δ, false)] s).whisker [(δ, true)] []
  · simpa using (isPath_braidWord (Coupon := Coupon) o [(δ, true)] s).whisker [] [(δ, false)]
  · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]

/-- A circle of colour `δ` round the bundle `s`. When `o` holds, the linking number of the circle
with an upward strand is positive, otherwise negative. -/
def encircling (o : Bool) (s : List (TangleEnd κ)) (δ : κ) : SlicedTangle κ Coupon s s :=
  ⟨encirclingWord o s δ, isPath_encirclingWord o s δ⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [RibbonCategory C] in
/-- The circle round a bundle is a strand beside it that passes the bundle twice and is closed. -/
theorem wordIsotopic_encirclingWord (o : Bool) (s : List (TangleEnd κ)) (δ : κ) :
    WordIsotopic (Coupon := Coupon) s s (encirclingWord o s δ)
      (⟨s, .cup (δ, true), []⟩ ::
        (((braidWord o s [(δ, true)]).map (Slice.whisker · [] [(δ, false)]) ++
          (braidWord o [(δ, true)] s).map (Slice.whisker · [] [(δ, false)])) ++
            [⟨s, .cap (δ, true), []⟩])) := by
  have hc : IsPath (Coupon := Coupon) [] [⟨[], .cup (δ, true), []⟩] [(δ, true), (δ, false)] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
  have hC : IsPath (Coupon := Coupon) ((δ, true) :: (δ, false) :: s)
      ((braidWord (!o) [(δ, false)] s).map (Slice.whisker · [(δ, true)] []))
      ((δ, true) :: (s ++ [(δ, false)])) := by
    simpa using (isPath_braidWord (Coupon := Coupon) (!o) [(δ, false)] s).whisker [(δ, true)] []
  have hD : IsPath (Coupon := Coupon) ((δ, true) :: (s ++ [(δ, false)]))
      ((braidWord o [(δ, true)] s).map (Slice.whisker · [] [(δ, false)]) ++
        [⟨s, .cap (δ, true), []⟩]) s := by
    refine IsPath.append (t := s ++ [(δ, true), (δ, false)]) ?_ ?_
    · simpa using (isPath_braidWord (Coupon := Coupon) o [(δ, true)] s).whisker [] [(δ, false)]
    · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
  have h₁ := ((wordIsotopic_braidWord_natural_right o s hc).cast (s' := s)
    (t' := (δ, true) :: (δ, false) :: s) (by simp) (by simp)).symm.appendRight (hC.append hD)
  have p₁ : IsPath (Coupon := Coupon) s [⟨s, .cup (δ, true), []⟩]
      (s ++ [(δ, true), (δ, false)]) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
  have p₂ : IsPath (Coupon := Coupon) (s ++ [(δ, true), (δ, false)])
      ((braidWord o s [(δ, true)]).map (Slice.whisker · [] [(δ, false)]))
      ((δ, true) :: (s ++ [(δ, false)])) := by
    simpa using (isPath_braidWord (Coupon := Coupon) o s [(δ, true)]).whisker [] [(δ, false)]
  have h₂ := ((wordIsotopic_braidWord_append_right (Coupon := Coupon) o s [(δ, true)]
    [(δ, false)]).cast (s' := s ++ [(δ, true), (δ, false)])
      (t' := (δ, true) :: (δ, false) :: s) (by simp) (by simp)).appendRight (hC.append hD)
      |>.appendLeft p₁
  have h₃ := (((wordIsotopic_braidWord_back (Coupon := Coupon) o s [(δ, false)]).whisker
    [(δ, true)] []).cast (s' := (δ, true) :: (s ++ [(δ, false)]))
      (t' := (δ, true) :: (s ++ [(δ, false)])) (by simp) (by simp)).appendRight hD
      |>.appendLeft (p₁.append p₂)
  have hb : braidWord (Coupon := Coupon) o s [] = [] := by
    induction s <;> simp [braidWord, passRight, *]
  simp only [encirclingWord, hb, List.map_cons, List.map_nil, List.map_append,
    Slice.whisker, List.nil_append, List.append_nil, List.append_assoc,
    List.cons_append] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] [MonoidalCategory C] in
/-- Two conjugated morphisms composed. -/
lemma cancel_conjugation {A B P Q R : C} (i : A ≅ P) (j : B ≅ Q) (a : P ≅ R) (f : P ⟶ Q)
    (g : Q ⟶ P) :
    (i ≪≫ a).inv ≫ ((i.hom ≫ f ≫ j.inv) ≫ j.hom ≫ g ≫ i.inv) ≫ (i ≪≫ a).hom =
      a.inv ≫ f ≫ g ≫ a.hom := by
  simp

omit [RightRigidCategory C] [RibbonCategory C] in
/-- The unit carried by a bundle of one strand drops out of two crossings. -/
lemma overUnder_singleton (X U : C) (o : Bool) :
    X ◁ (ρ_ U).inv ≫ overUnder X (U ⊗ 𝟙_ C) o ≫ overUnder (U ⊗ 𝟙_ C) X o ≫ X ◁ (ρ_ U).hom =
      overUnder X U o ≫ overUnder U X o := by
  cases o
  · simp only [overUnder, BraidedCategory.braiding_inv_naturality_right_assoc]
    rw [BraidedCategory.braiding_inv_naturality_left_assoc, whiskerLeft_inv_hom,
      Category.comp_id]
  · simp only [overUnder, BraidedCategory.braiding_naturality_right_assoc]
    rw [BraidedCategory.braiding_naturality_left_assoc, whiskerLeft_inv_hom, Category.comp_id]

/-- A circle round a bundle evaluates to the partial trace of a double braiding. -/
theorem eval_encircling (o : Bool) (s : List (TangleEnd κ)) (δ : κ) :
    (encircling o s δ : SlicedTangle κ Coupon s s).eval F G =
      rightPartialTrace (F δ)
        (overUnder (endsObject F s) (F δ) o ≫ overUnder (F δ) (endsObject F s) o) := by
  set M : SlicedTangle κ Coupon (s ++ [(δ, true)]) (s ++ [(δ, true)]) :=
    (⟨braidWord o s [(δ, true)], isPath_braidWord o s [(δ, true)]⟩ :
      SlicedTangle κ Coupon _ _).comp ⟨braidWord o [(δ, true)] s, isPath_braidWord o [(δ, true)] s⟩
  rw [eval_eq_of_equivalent (respectsCouponMoves (F := F) (G := G))
    (d' := closeStrand s δ M) ?_, eval_closeStrand, eval_comp, eval_crossingDiagram,
    eval_crossingDiagram]
  · refine congrArg _ (Eq.trans ?_ (overUnder_singleton (endsObject F s) (F δ) o))
    exact cancel_conjugation (tensorListAppendIso (endObject F) s [(δ, true)])
      (tensorListAppendIso (endObject F) [(δ, true)] s)
      (whiskerLeftIso (endsObject F s) (ρ_ (F δ))) _ _
  · obtain ⟨_, _, h⟩ := wordIsotopic_encirclingWord (Coupon := Coupon) o s δ
    simpa [encircling, closeStrand, M, SlicedTangle.comp, SlicedTangle.copy,
      SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, ofGenerator, Slice.whisker] using h

open DiagramCategory Skein.RibbonLevel in
/-- The positive full turn of a bundle evaluates to the twist. -/
theorem eval_fullTurn_pos (s : List (TangleEnd κ)) :
    (⟨fullTurnWord true s, isPath_fullTurnWord true s⟩ : SlicedTangle κ Coupon s s).eval F G =
      (RibbonCategory.twist (endsObject F s)).hom := by
  have h := evaluation_map_twist (respectsCouponMoves (F := F) (G := G)) (⟨s⟩ : DiagramCategory κ Coupon)
  rw [← evaluation_map_homMk (respectsCouponMoves (F := F) (G := G)) (X := ⟨s⟩) (Y := ⟨s⟩)]
  exact (congrArg (evaluation (respectsCouponMoves (F := F) (G := G))).map
    (homMk_eq_of_wordIsotopic (wordIsotopic_fullTurnWord_true s))).trans h

open DiagramCategory Skein.RibbonLevel in
/-- The negative full turn of a bundle evaluates to the inverse twist. -/
theorem eval_fullTurn_neg (s : List (TangleEnd κ)) :
    (⟨fullTurnWord false s, isPath_fullTurnWord false s⟩ : SlicedTangle κ Coupon s s).eval F G =
      (RibbonCategory.twist (endsObject F s)).inv := by
  refine (Iso.eq_inv_comp _).2 ?_ |>.trans (Category.comp_id _)
  rw [← eval_fullTurn_pos F G s, ← eval_comp, ← eval_id F G s]
  refine congrArg (evaluation (respectsCouponMoves (F := F) (G := G))).map (homMk_eq_of_wordIsotopic (X := ⟨s⟩) (Y := ⟨s⟩)
    (d := (⟨_, isPath_fullTurnWord true s⟩ : SlicedTangle κ Coupon s s).comp
      ⟨_, isPath_fullTurnWord false s⟩) (e := SlicedTangle.id s) ?_)
  exact wordIsotopic_fullTurnWord_cancel true s

end Canon.SlicedTangle

end
