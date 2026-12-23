import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRibbon

/-!
# Evaluation is invariant under turning a coupon round

Nested extrema evaluate alike whatever the coupons are, hence as in the category of diagrams
without coupons, where they pair a bundle with its reverse and where the two pairings differ by
the braiding and the twist. The twist being natural, both half turns of a morphism agree.
-/

open CategoryTheory MonoidalCategory ExactPairing Functor.LaxMonoidal

namespace Canon

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

namespace SlicedTangle

/-- An elementary tangle without coupons as one with coupons from any family. -/
def Generator.liftNoCoupon : Generator κ (NoCoupon κ) → Generator κ Coupon
  | .crossing a b o => .crossing a b o
  | .cup a => .cup a
  | .cap a => .cap a
  | .coupon box => box.elim

/-- A slice without coupons as one with coupons from any family. -/
abbrev Slice.liftNoCoupon (x : Slice κ (NoCoupon κ)) : Slice κ Coupon :=
  ⟨x.left, x.gen.liftNoCoupon, x.right⟩

omit [BraidedCategory C] [RibbonCategory C] in
lemma map_liftNoCoupon_whisker (w : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) :
    (w.map (Slice.whisker · l r)).map (Slice.liftNoCoupon (Coupon := Coupon)) =
      (w.map Slice.liftNoCoupon).map (Slice.whisker · l r) := by
  simp [List.map_map, Function.comp_def, Slice.whisker]

lemma evalPath_liftNoCoupon : ∀ {s t : List (TangleEnd κ)} {w : List (Slice κ (NoCoupon κ))}
    (h : IsPath s w t) (h' : IsPath s (w.map (Slice.liftNoCoupon (Coupon := Coupon))) t),
    evalPath F G _ h' = evalPath F (noCouponMap F) w h
  | _, _, [], _, _ => rfl
  | _, _, ⟨l, .crossing a b o, r⟩ :: w, h, h' => by
    simp only [List.map_cons, evalPath]
    exact congrArg (fun f => _ ≫ _ ≫ f) (evalPath_liftNoCoupon h.2 h'.2)
  | _, _, ⟨l, .cup a, r⟩ :: w, h, h' => by
    simp only [List.map_cons, evalPath]
    exact congrArg (fun f => _ ≫ _ ≫ f) (evalPath_liftNoCoupon h.2 h'.2)
  | _, _, ⟨l, .cap a, r⟩ :: w, h, h' => by
    simp only [List.map_cons, evalPath]
    exact congrArg (fun f => _ ≫ _ ≫ f) (evalPath_liftNoCoupon h.2 h'.2)
  | _, _, ⟨_, .coupon box, _⟩ :: _, _, _ => box.elim

lemma map_liftNoCoupon_cupsWord : ∀ s : List (TangleEnd κ),
    (cupsWord s).map (Slice.liftNoCoupon (Coupon := Coupon)) = cupsWord s
  | [] => rfl
  | a :: s => by
    simp only [cupsWord, List.map_cons, map_liftNoCoupon_whisker, map_liftNoCoupon_cupsWord s]
    rfl

lemma map_liftNoCoupon_capsWord : ∀ s : List (TangleEnd κ),
    (capsWord s).map (Slice.liftNoCoupon (Coupon := Coupon)) = capsWord s
  | [] => rfl
  | a :: s => by
    simp only [capsWord, List.map_append, map_liftNoCoupon_whisker, map_liftNoCoupon_capsWord s]
    rfl

lemma evalPath_heq_eq {s t : List (TangleEnd κ)} {w w' : List (Slice κ Coupon)} (hw : w = w')
    (h : IsPath s w t) :
    evalPath F G w' (hw ▸ h) = evalPath F G w h := by
  subst hw; rfl

lemma eval_eq_of_liftNoCoupon {s t : List (TangleEnd κ)} (d : SlicedTangle κ Coupon s t)
    (d₀ : SlicedTangle κ (NoCoupon κ) s t) (h : d₀.slices.map Slice.liftNoCoupon = d.slices) :
    d.eval F G = d₀.eval F (noCouponMap F) := by
  obtain ⟨w, p⟩ := d
  obtain rfl : _ = w := h
  exact evalPath_liftNoCoupon F G d₀.isPath p

/-- The morphism that a diagram with empty top and a morphism of lines give as a half turn to the
right. -/
lemma eval_rightTurn {s s' t t' : List (TangleEnd κ)} (u : SlicedTangle κ Coupon [] (s ++ s'))
    (f : SlicedTangle κ Coupon s t) (e : SlicedTangle κ Coupon (t' ++ t) []) :
    (((u.whiskerLeft t').copy (List.append_nil t') rfl).comp
      (((f.whiskerRight s').whiskerLeft t').comp
        ((e.whiskerRight s').copy (List.append_assoc t' t s') rfl))).eval F G =
      (ρ_ (endsObject F t')).inv ≫
        endsObject F t' ◁ ((u.eval F G ≫ (tensorListAppendIso (endObject F) s s').hom) ≫
          f.eval F G ▷ endsObject F s') ≫
        (α_ _ _ _).inv ≫
          ((tensorListAppendIso (endObject F) t' t).inv ≫ e.eval F G) ▷ endsObject F s' ≫
            (λ_ (endsObject F s')).hom := by
  rw [eval_comp, eval_comp, eval_copy, eval_copy, eval_whiskerLeft, eval_whiskerLeft,
    eval_whiskerRight, eval_whiskerRight]
  have ht := tensorListAppendIso_assoc (endObject F) t' t s'
  have h₀ : eqToHom (congrArg (endsObject F) (List.append_nil t').symm) ≫
      (tensorListAppendIso (endObject F) t' []).hom = (ρ_ (endsObject F t')).inv := by
    have e : tensorListAppendIso (endObject F) t' [] =
        eqToIso (congrArg (endsObject F) (List.append_nil t')) ≪≫ (ρ_ (endsObject F t')).symm :=
      Iso.ext (tensorListAppendIso_nil_right (endObject F) t')
    rw [e]
    simp
  have hA : eqToHom (congrArg (endsObject F) (List.append_assoc t' t s').symm) ≫
      (tensorListAppendIso (endObject F) (t' ++ t) s').hom =
      (tensorListAppendIso (endObject F) t' (t ++ s')).hom ≫
        endsObject F t' ◁ (tensorListAppendIso (endObject F) t s').hom ≫ (α_ _ _ _).inv ≫
          (tensorListAppendIso (endObject F) t' t).inv ▷ endsObject F s' := by
    rw [← cancel_mono ((tensorListAppendIso (endObject F) t' t).hom ▷ endsObject F s')]
    simp only [Category.assoc, inv_hom_whiskerRight, Category.comp_id]
    rw [ht, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  simp only [padLeft, padRight, eqToHom_refl, Category.comp_id, Category.assoc]
  rw [reassoc_of% h₀, reassoc_of% hA]
  simp only [Iso.inv_hom_id_assoc, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    whiskerLeft_inv_hom_assoc]
  have k : ∀ {A P Q R U W Z V B X : C} (a : A ⟶ X ⊗ P) (p : P ⟶ Q) (q : Q ⟶ R) (r : R ⟶ U)
      (b : X ⊗ U ⟶ W) (c : W ⟶ Z) (d : Z ⟶ V) (g : V ⟶ B),
      a ≫ X ◁ p ≫ X ◁ q ≫ X ◁ r ≫ b ≫ c ≫ d ≫ g =
        a ≫ X ◁ (p ≫ q) ≫ X ◁ r ≫ b ≫ (c ≫ d) ≫ g := by
    intros; simp
  exact k _ _ _ _ _ _ _ _

/-- The morphism that a diagram with empty top and a morphism of lines give as a half turn to the
left. -/
lemma eval_leftTurn {s s' t t' : List (TangleEnd κ)} (u : SlicedTangle κ Coupon [] (s' ++ s))
    (f : SlicedTangle κ Coupon s t) (e : SlicedTangle κ Coupon (t ++ t') []) :
    (((u.whiskerRight t').copy rfl (List.append_assoc s' s t')).comp
      (((f.whiskerRight t').whiskerLeft s').comp
        ((e.whiskerLeft s').copy rfl (List.append_nil s')))).eval F G =
      (λ_ (endsObject F t')).inv ≫
        (u.eval F G ≫ (tensorListAppendIso (endObject F) s' s).hom) ▷ endsObject F t' ≫
        (α_ _ _ _).hom ≫
          endsObject F s' ◁ (f.eval F G ▷ endsObject F t' ≫
            (tensorListAppendIso (endObject F) t t').inv ≫ e.eval F G) ≫
            (ρ_ (endsObject F s')).hom := by
  rw [eval_comp, eval_comp, eval_copy, eval_copy, eval_whiskerLeft, eval_whiskerLeft,
    eval_whiskerRight, eval_whiskerRight]
  have hs := tensorListAppendIso_assoc (endObject F) s' s t'
  have h₀ : (tensorListAppendIso (endObject F) s' []).inv ≫
      eqToHom (congrArg (endsObject F) (List.append_nil s')) = (ρ_ (endsObject F s')).hom := by
    have e : tensorListAppendIso (endObject F) s' [] =
        eqToIso (congrArg (endsObject F) (List.append_nil s')) ≪≫ (ρ_ (endsObject F s')).symm :=
      Iso.ext (tensorListAppendIso_nil_right (endObject F) s')
    rw [e]
    simp
  have hA : (tensorListAppendIso (endObject F) (s' ++ s) t').inv ≫
      eqToHom (congrArg (endsObject F) (List.append_assoc s' s t')) ≫
      (tensorListAppendIso (endObject F) s' (s ++ t')).hom ≫
        endsObject F s' ◁ (tensorListAppendIso (endObject F) s t').hom =
      (tensorListAppendIso (endObject F) s' s).hom ▷ endsObject F t' ≫ (α_ _ _ _).hom := by
    rw [← cancel_epi (tensorListAppendIso (endObject F) (s' ++ s) t').hom,
      Iso.hom_inv_id_assoc, reassoc_of% hs, Iso.inv_hom_id, Category.comp_id]
  simp only [padLeft, padRight, eqToHom_refl, Category.id_comp, Category.assoc, whiskerLeft_comp]
  rw [h₀, reassoc_of% hA]
  simp only [Iso.inv_hom_id_assoc, comp_whiskerRight]
  have k : ∀ {A P Q W R U Z B X : C} (a : A ⟶ P) (p : P ⟶ Q) (q : Q ⟶ W) (b : W ⟶ X ⊗ R)
      (f : R ⟶ U) {V : C} (c : U ⟶ V) (d : V ⟶ Z) (g : X ⊗ Z ⟶ B),
      a ≫ p ≫ q ≫ b ≫ X ◁ f ≫ X ◁ c ≫ X ◁ d ≫ g =
        a ≫ (p ≫ q) ≫ b ≫ (X ◁ f ≫ X ◁ c ≫ X ◁ d) ≫ g := by
    intros; simp
  exact k _ _ _ _ _ _ _ _

end SlicedTangle

/-- In a ribbon category the two half turns of a morphism agree when the pairings on the two
sides differ by the twist and the braiding. -/
lemma RibbonCategory.halfTurn_eq {S S' T T' : C} (f : S ⟶ T)
    (ηS : 𝟙_ C ⟶ S ⊗ S') (εS : S' ⊗ S ⟶ 𝟙_ C) (εT : T' ⊗ T ⟶ 𝟙_ C) (ηS' : 𝟙_ C ⟶ S' ⊗ S)
    (zig : ηS ▷ S ≫ (α_ _ _ _).hom ≫ S ◁ εS = (λ_ S).hom ≫ (ρ_ S).inv)
    (zag : ηS' ▷ S' ≫ (α_ _ _ _).hom ≫ S' ◁ RibbonCategory.twistedPairing εS =
      (λ_ S').hom ≫ (ρ_ S').inv) :
    (ρ_ T').inv ≫ T' ◁ (ηS ≫ f ▷ S') ≫ (α_ _ _ _).inv ≫ εT ▷ S' ≫ (λ_ S').hom =
      (λ_ T').inv ≫ ηS' ▷ T' ≫ (α_ _ _ _).hom ≫
        S' ◁ (f ▷ T' ≫ RibbonCategory.twistedPairing εT) ≫ (ρ_ S').hom := by
  set R := (ρ_ T').inv ≫ T' ◁ (ηS ≫ f ▷ S') ≫ (α_ _ _ _).inv ≫ εT ▷ S' ≫ (λ_ S').hom with hR
  have mate : R ▷ S ≫ εS = T' ◁ f ≫ εT := by
    calc
      _ = 𝟙 _ ⊗≫ T' ◁ (ηS ▷ S ≫ f ▷ S' ▷ S) ⊗≫ (εT ▷ (S' ⊗ S) ≫ 𝟙_ C ◁ εS) ⊗≫ 𝟙 _ := by
        rw [hR]; monoidal
      _ = 𝟙 _ ⊗≫ T' ◁ (ηS ▷ S ≫ (α_ _ _ _).hom ≫ S ◁ εS) ⊗≫ T' ◁ f ⊗≫ εT ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        calc
          _ = 𝟙 _ ⊗≫ T' ◁ ηS ▷ S ⊗≫ T' ◁ (f ▷ (S' ⊗ S) ≫ T ◁ εS) ⊗≫ εT ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [← whisker_exchange]; monoidal
      _ = _ := by rw [zig]; monoidal
  rw [RibbonCategory.twistedPairing_naturality f R mate]
  calc
    R = 𝟙 _ ⊗≫ R ⊗≫ ((λ_ S').hom ≫ (ρ_ S').inv) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ R ≫ ηS' ▷ S') ⊗≫ S' ◁ RibbonCategory.twistedPairing εS ⊗≫ 𝟙 _ := by
      rw [← zag]; monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

namespace SlicedTangle

open RibbonCategory DiagramCategory

/-- Nested minima and maxima pair the dual of a line with the line. -/
@[instance_reducible]
def swappedPairing (X : DiagramCategory κ Coupon) : ExactPairing (dualObj X) X where
  coevaluation' := homMk ⟨cupsWord (dualEnds X.ends), by
    simpa using isPath_cupsWord (Coupon := Coupon) (dualEnds X.ends)⟩
  evaluation' := homMk ⟨capsWord X.ends, isPath_capsWord X.ends⟩
  coevaluation_evaluation' := by
    simp only [associator_inv_eq, rightUnitor_hom_eq, leftUnitor_inv_eq, eqToHom_eq_homMk,
      whiskerLeft_homMk, homMk_whiskerRight, homMk_comp]
    refine homMk_eq_of_wordIsotopic ?_
    simpa [SlicedTangle.copy, SlicedTangle.id] using
      (wordIsotopic_cups_caps_left (Coupon := Coupon) (dualEnds X.ends)).cast (by simp) (by simp)
  evaluation_coevaluation' := by
    simp only [associator_hom_eq, leftUnitor_hom_eq, rightUnitor_inv_eq, eqToHom_eq_homMk,
      whiskerLeft_homMk, homMk_whiskerRight, homMk_comp]
    refine homMk_eq_of_wordIsotopic ?_
    simpa [SlicedTangle.copy, SlicedTangle.id] using
      (wordIsotopic_cups_caps_right (Coupon := Coupon) (dualEnds X.ends)).cast (by simp) (by simp)

omit [BraidedCategory C] [RibbonCategory C] in
/-- Nested maxima over a line are the twisted partner of those that pair it with its dual. -/
lemma capsWord_eq_twistedPairing (X : DiagramCategory κ Coupon) :
    (homMk ⟨capsWord X.ends, isPath_capsWord X.ends⟩ : X ⊗ dualObj X ⟶ 𝟙_ _) =
      twistedPairing (homMk ⟨capsWord (dualEnds X.ends), isPath_capsWord_dual X.ends⟩ :
        dualObj X ⊗ X ⟶ 𝟙_ _) := by
  change _ = (twist X).hom ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ
  rw [← drinfeldMorphism_whiskerRight_comp_evaluation, ← comp_whiskerRight_assoc]
  have e : (twist X).hom ≫ drinfeldMorphism X = eqToHom (rightDual_rightDual X).symm := by
    rw [← cancel_mono (eqToHom (rightDual_rightDual X)), Category.assoc, eqToHom_trans,
      eqToHom_refl]
    exact twistHom_comp_drinfeldMorphism X
  rw [e]
  simp only [rightDual_eq, eqToHom_eq_homMk, homMk_whiskerRight]
  exact homMk_eq_of_slices (by simp [SlicedTangle.copy, SlicedTangle.id, rightDual_eq])

section

variable (X : DiagramCategory κ (NoCoupon κ))

/-- The value of nested minima over a line, as a morphism to the product of the line and its
dual. -/
abbrev lineCoevaluation : 𝟙_ C ⟶ endsObject F X.ends ⊗ endsObject F (dualEnds X.ends) :=
  (⟨cupsWord X.ends, isPath_cupsWord X.ends⟩ : SlicedTangle κ (NoCoupon κ) _ _).eval F
      (noCouponMap F) ≫ (tensorListAppendIso (endObject F) X.ends (dualEnds X.ends)).hom

/-- The value of nested maxima closing the dual of a line with the line. -/
abbrev lineEvaluation : endsObject F (dualEnds X.ends) ⊗ endsObject F X.ends ⟶ 𝟙_ C :=
  (tensorListAppendIso (endObject F) (dualEnds X.ends) X.ends).inv ≫
    (⟨capsWord (dualEnds X.ends), isPath_capsWord_dual X.ends⟩ :
      SlicedTangle κ (NoCoupon κ) _ _).eval F (noCouponMap F)

/-- The value of nested minima over the dual of a line. -/
abbrev lineSwappedCoevaluation :
    𝟙_ C ⟶ endsObject F (dualEnds X.ends) ⊗ endsObject F X.ends :=
  (⟨cupsWord (dualEnds X.ends), by
      simpa using isPath_cupsWord (Coupon := NoCoupon κ) (dualEnds X.ends)⟩ :
    SlicedTangle κ (NoCoupon κ) [] (dualEnds X.ends ++ X.ends)).eval F (noCouponMap F) ≫
      (tensorListAppendIso (endObject F) (dualEnds X.ends) X.ends).hom

/-- Evaluation of tangles without coupons. -/
abbrev tangleEvaluation : DiagramCategory κ (NoCoupon κ) ⥤ C :=
  DiagramCategory.evaluation (respectsCouponMoves_noCoupon F)

lemma lineEvaluation_twisted :
    (tensorListAppendIso (endObject F) X.ends (dualEnds X.ends)).inv ≫
      (⟨capsWord X.ends, isPath_capsWord X.ends⟩ : SlicedTangle κ (NoCoupon κ) _ _).eval F
        (noCouponMap F) = twistedPairing (lineEvaluation F X) := by
  have h := congrArg (fun m => μ (tangleEvaluation F) X (dualObj X) ≫ (tangleEvaluation F).map m)
      (capsWord_eq_twistedPairing X)
  simp only [twistedPairing, Functor.map_comp, ← μ_natural_left_assoc] at h
  rw [(isRibbonFunctor_evaluation (respectsCouponMoves_noCoupon F)).map_twist,
    reassoc_of% (isRibbonFunctor_evaluation (respectsCouponMoves_noCoupon F)).map_braiding X
      (dualObj X)] at h
  exact h

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] in
lemma of_unit_comp {A B U : C} (a : 𝟙_ C ⟶ U) (b : U ⟶ A ⊗ B) {W : C} (c : B ⊗ A ⟶ W)
    (d : W ⟶ 𝟙_ C) (r : 𝟙_ C ⊗ A ⟶ A ⊗ 𝟙_ C)
    (h : (𝟙 _ ≫ a ≫ b) ▷ A ≫ (α_ A B A).hom ≫ A ◁ (c ≫ d ≫ 𝟙 _) = r) :
    (a ≫ b) ▷ A ≫ (α_ A B A).hom ≫ A ◁ (c ≫ d) = r := by
  simpa using h

lemma line_zigzag :
    lineCoevaluation F X ▷ endsObject F X.ends ≫ (α_ _ _ _).hom ≫
      endsObject F X.ends ◁ lineEvaluation F X =
      (λ_ (endsObject F X.ends)).hom ≫ (ρ_ (endsObject F X.ends)).inv := by
  have h := @evaluation_coevaluation _ _ _ ((tangleEvaluation F).obj X) ((tangleEvaluation F).obj
      (dualObj X))
    (@mapExactPairing _ _ _ _ _ _ (tangleEvaluation F) _ X (dualObj X) (DiagramCategory.pairing X))
  change (ε (tangleEvaluation F) ≫ (tangleEvaluation F).map _ ≫
      Functor.OplaxMonoidal.δ (tangleEvaluation F) X (dualObj X)) ▷ _ ≫ _ ≫
    _ ◁ (μ (tangleEvaluation F) (dualObj X) X ≫ (tangleEvaluation F).map _ ≫
        Functor.OplaxMonoidal.η (tangleEvaluation F)) = _ at h
  exact of_unit_comp _ _ _ _ _ h

lemma line_swapped_zigzag :
    lineSwappedCoevaluation F X ▷ endsObject F (dualEnds X.ends) ≫ (α_ _ _ _).hom ≫
      endsObject F (dualEnds X.ends) ◁ twistedPairing (lineEvaluation F X) =
      (λ_ (endsObject F (dualEnds X.ends))).hom ≫
        (ρ_ (endsObject F (dualEnds X.ends))).inv := by
  rw [← lineEvaluation_twisted]
  have h := @evaluation_coevaluation _ _ _ ((tangleEvaluation F).obj (dualObj X))
      ((tangleEvaluation F).obj X)
    (@mapExactPairing _ _ _ _ _ _ (tangleEvaluation F) _ (dualObj X) X (swappedPairing X))
  change (ε (tangleEvaluation F) ≫ (tangleEvaluation F).map _ ≫
      Functor.OplaxMonoidal.δ (tangleEvaluation F) (dualObj X) X) ▷ _ ≫ _ ≫
    _ ◁ (μ (tangleEvaluation F) X (dualObj X) ≫ (tangleEvaluation F).map _ ≫
        Functor.OplaxMonoidal.η (tangleEvaluation F)) = _ at h
  exact of_unit_comp _ _ _ _ _ h

end

/-- A coupon turned half round to the right is evaluated as one turned half round to the left. -/
lemma evalEq_turn {s t : List (TangleEnd κ)} (box : Coupon s t) :
    EvalEq F G
      ((cupsWord s).map (Slice.whisker · (dualEnds t) []) ++
        ⟨dualEnds t, .coupon box, dualEnds s⟩ ::
          (capsWord (dualEnds t)).map (Slice.whisker · [] (dualEnds s)))
      ((cupsWord (dualEnds s)).map (Slice.whisker · [] (dualEnds t)) ++
        ⟨dualEnds s, .coupon box, dualEnds t⟩ ::
          (capsWord t).map (Slice.whisker · (dualEnds s) [])) := by
  let f : SlicedTangle κ Coupon s t := ⟨[⟨[], .coupon box, []⟩], (couponDiagram box).isPath⟩
  let u : SlicedTangle κ Coupon [] (s ++ dualEnds s) := ⟨cupsWord s, isPath_cupsWord s⟩
  let e : SlicedTangle κ Coupon (dualEnds t ++ t) [] :=
    ⟨capsWord (dualEnds t), isPath_capsWord_dual t⟩
  let u' : SlicedTangle κ Coupon [] (dualEnds s ++ s) :=
    ⟨cupsWord (dualEnds s), by simpa using isPath_cupsWord (Coupon := Coupon) (dualEnds s)⟩
  let e' : SlicedTangle κ Coupon (t ++ dualEnds t) [] := ⟨capsWord t, isPath_capsWord t⟩
  let d : SlicedTangle κ Coupon (dualEnds t) (dualEnds s) :=
    ((u.whiskerLeft (dualEnds t)).copy (List.append_nil _) rfl).comp
      (((f.whiskerRight (dualEnds s)).whiskerLeft (dualEnds t)).comp
        ((e.whiskerRight (dualEnds s)).copy (List.append_assoc _ _ _) rfl))
  let d' : SlicedTangle κ Coupon (dualEnds t) (dualEnds s) :=
    ((u'.whiskerRight (dualEnds t)).copy rfl (List.append_assoc _ _ _)).comp
      (((f.whiskerRight (dualEnds t)).whiskerLeft (dualEnds s)).comp
        ((e'.whiskerLeft (dualEnds s)).copy rfl (List.append_nil _)))
  have hd : d.slices = (cupsWord s).map (Slice.whisker · (dualEnds t) []) ++
      ⟨dualEnds t, .coupon box, dualEnds s⟩ ::
        (capsWord (dualEnds t)).map (Slice.whisker · [] (dualEnds s)) := by
    simp [d, u, e, f, Slice.whisker]
  have hd' : d'.slices = (cupsWord (dualEnds s)).map (Slice.whisker · [] (dualEnds t)) ++
      ⟨dualEnds s, .coupon box, dualEnds t⟩ ::
        (capsWord t).map (Slice.whisker · (dualEnds s) []) := by
    simp [d', u', e', f, Slice.whisker]
  refine ⟨dualEnds t, dualEnds s, hd ▸ d.isPath, hd' ▸ d'.isPath, ?_⟩
  rw [evalPath_heq_eq F G hd d.isPath, evalPath_heq_eq F G hd' d'.isPath]
  change d.eval F G = d'.eval F G
  rw [eval_rightTurn, eval_leftTurn, show f.eval F G = G box from eval_couponDiagram F G box,
    eval_eq_of_liftNoCoupon F G u ⟨cupsWord s, isPath_cupsWord s⟩ (map_liftNoCoupon_cupsWord s),
    eval_eq_of_liftNoCoupon F G e ⟨capsWord (dualEnds t), isPath_capsWord_dual t⟩
      (map_liftNoCoupon_capsWord _),
    eval_eq_of_liftNoCoupon F G u' ⟨cupsWord (dualEnds s), by
      simpa using isPath_cupsWord (Coupon := NoCoupon κ) (dualEnds s)⟩
      (map_liftNoCoupon_cupsWord _),
    eval_eq_of_liftNoCoupon F G e' ⟨capsWord t, isPath_capsWord t⟩ (map_liftNoCoupon_capsWord t)]
  rw [lineEvaluation_twisted F ⟨t⟩]
  exact RibbonCategory.halfTurn_eq (G box) (lineCoevaluation F ⟨s⟩) (lineEvaluation F ⟨s⟩)
    (lineEvaluation F ⟨t⟩) (lineSwappedCoevaluation F ⟨s⟩) (line_zigzag F ⟨s⟩)
    (line_swapped_zigzag F ⟨s⟩)

/-- Evaluation respects the coupon moves, whatever the coupons stand for. -/
lemma respectsCouponMoves : RespectsCouponMoves F G := fun _ _ h => by
  obtain ⟨_, _, box, x, o, rfl, rfl⟩ | ⟨_, _, box, rfl, rfl⟩ := h
  · exact evalEq_slide F G box x o
  · exact evalEq_turn F G box

end SlicedTangle

end Canon
