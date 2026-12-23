import Canon.Other.Proofs.Lemmas.Knot.Tangle.Braiding
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationFunctor

/-!
# Evaluation of crossing bundles

A strand or a bundle carried over or under a bundle evaluates to the braiding of the tensor
products of the lines of ends, or to its inverse.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

/-- The braiding of two objects, or the inverse of the braiding of the opposite order. -/
abbrev overUnder (X Y : C) : Bool → (X ⊗ Y ⟶ Y ⊗ X)
  | true => (β_ X Y).hom
  | false => (β_ Y X).inv

omit [RightRigidCategory C] [RibbonCategory C] in
lemma overUnder_naturality_right (X : C) {S T : C} (f : S ⟶ T) (o : Bool) :
    X ◁ f ≫ overUnder X T o = overUnder X S o ≫ f ▷ X := by
  cases o
  · exact BraidedCategory.braiding_inv_naturality_right X f
  · exact BraidedCategory.braiding_naturality_right X f

omit [RightRigidCategory C] [RibbonCategory C] in
lemma overUnder_slide {X S T A B : C} (f : S ⟶ T) (o : Bool) (i : A ≅ S ⊗ X) (j : T ⊗ X ⟶ B) :
    X ◁ f ≫ overUnder X T o ≫ j = (overUnder X S o ≫ i.inv) ≫ i.hom ≫ f ▷ X ≫ j := by
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, overUnder_naturality_right,
    Category.assoc]

namespace SlicedTangle

lemma eval_ofGenerator (g : Generator κ Coupon) : (ofGenerator g).eval F G = g.eval F G := by
  have h : HEq (padEnds F [] [] (g.eval F G)) (g.eval F G) := by
    rw [padEnds_nil_left]
    exact endsHom_heq F (List.append_nil _) (List.append_nil _) <| by
      have ha : ∀ l : List (TangleEnd κ), tensorListAppendIso (endObject F) l [] =
          eqToIso (congrArg (endsObject F) (List.append_nil l)) ≪≫ (ρ_ (endsObject F l)).symm :=
        fun l => Iso.ext (tensorListAppendIso_nil_right (endObject F) l)
      simp [padRight, ha]
  change eqToHom _ ≫ padEnds F [] [] (g.eval F G) ≫ eqToHom _ = _
  exact eq_of_heq (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans h)

/-- The object of a line with one more end at its back, with that end split off. -/
def endsSnocIso (s : List (TangleEnd κ)) (x : TangleEnd κ) :
    endsObject F (s ++ [x]) ≅ endsObject F s ⊗ endObject F x :=
  tensorListAppendIso (endObject F) s [x] ≪≫
    whiskerLeftIso (endsObject F s) (tensorListSingletonIso (endObject F) x)

omit [BraidedCategory C] [RibbonCategory C] in
lemma endsSnocIso_nil (x : TangleEnd κ) :
    (endsSnocIso F [] x).inv = (λ_ (endObject F x)).hom ≫ (ρ_ (endObject F x)).inv :=
  by
    change 𝟙_ C ◁ (ρ_ (endObject F x)).inv ≫ (λ_ (endObject F x ⊗ 𝟙_ C)).hom = _
    monoidal

omit [BraidedCategory C] [RibbonCategory C] in
lemma endsSnocIso_cons (a : TangleEnd κ) (s : List (TangleEnd κ)) (x : TangleEnd κ) :
    (endsSnocIso F (a :: s) x).inv =
      (α_ (endObject F a) (endsObject F s) (endObject F x)).hom ≫
        endObject F a ◁ (endsSnocIso F s x).inv := by
  have k : ∀ (A S X : C) {T : C} (g : S ⊗ (X ⊗ 𝟙_ C) ⟶ T),
      (A ⊗ S) ◁ (ρ_ X).inv ≫ (α_ A S (X ⊗ 𝟙_ C)).hom ≫ A ◁ g =
        (α_ A S X).hom ≫ A ◁ (S ◁ (ρ_ X).inv ≫ g) := by
    intros; monoidal
  exact k _ _ _ (tensorListAppendIso (endObject F) s [x]).inv

omit [BraidedCategory C] [RibbonCategory C] in
lemma padRight_singleton {s t : List (TangleEnd κ)} (f : endsObject F s ⟶ endsObject F t)
    (x : TangleEnd κ) :
    padRight F f [x] = (endsSnocIso F s x).hom ≫ f ▷ endObject F x ≫ (endsSnocIso F t x).inv := by
  simp only [endsSnocIso, padRight, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Category.assoc]
  rw [← whisker_exchange_assoc, whiskerLeft_hom_inv_assoc]

omit [BraidedCategory C] [RibbonCategory C] in
lemma padLeft_singleton {s t : List (TangleEnd κ)} (x : TangleEnd κ)
    (f : endsObject F s ⟶ endsObject F t) :
    padLeft F [x] f = endObject F x ◁ f := by
  change (endObject F x ◁ (λ_ (endsObject F s)).inv ≫ (α_ _ _ _).inv) ≫
    (endObject F x ⊗ 𝟙_ C) ◁ f ≫ (α_ _ _ _).hom ≫ endObject F x ◁ (λ_ (endsObject F t)).hom = _
  monoidal

/-- The diagram that carries the strand `x` from the left of the ends `s` to their right. -/
abbrev passDiagram (x : TangleEnd κ) (o : Bool) (s : List (TangleEnd κ)) :
    SlicedTangle κ Coupon (x :: s) (s ++ [x]) :=
  ⟨passRight x o s, isPath_passRight x o s⟩

lemma eval_crossing_whiskerRight (x a : TangleEnd κ) (o : Bool) (s : List (TangleEnd κ)) :
    ((ofGenerator (.crossing x a o) : SlicedTangle κ Coupon _ _).whiskerRight s).eval F G =
      (α_ (endObject F x) (endObject F a) (endsObject F s)).inv ≫
        overUnder (endObject F x) (endObject F a) o ▷ endsObject F s ≫
          (α_ (endObject F a) (endObject F x) (endsObject F s)).hom := by
  have e : crossingMap F x a o = overUnder (endObject F x) (endObject F a) o := by cases o <;> rfl
  rw [eval_whiskerRight, eval_ofGenerator]
  change (endObject F x ◁ (endObject F a ◁ (λ_ _).inv ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫
    (endObject F x ◁ (ρ_ (endObject F a)).hom ≫ crossingMap F x a o ≫
      endObject F a ◁ (ρ_ (endObject F x)).inv) ▷ endsObject F s ≫
    (α_ _ _ _).hom ≫ endObject F a ◁ ((α_ _ _ _).hom ≫ endObject F x ◁ (λ_ _).hom) = _
  rw [e]
  monoidal

lemma eval_passDiagram (x : TangleEnd κ) (o : Bool) : ∀ s : List (TangleEnd κ),
    (passDiagram x o s).eval F G = overUnder (endObject F x) (endsObject F s) o ≫
      (endsSnocIso F s x).inv
  | [] => by
    rw [endsSnocIso_nil]
    change 𝟙 (endObject F x ⊗ 𝟙_ C) =
      overUnder (endObject F x) (𝟙_ C) o ≫ (λ_ (endObject F x)).hom ≫ (ρ_ (endObject F x)).inv
    cases o <;> simp [overUnder, braiding_tensorUnit_right, braiding_inv_tensorUnit_left]
  | a :: s => by
    rw [endsSnocIso_cons]
    have e : ((passDiagram x o s).whiskerLeft [a]).eval F G = endObject F a ◁
        (overUnder (endObject F x) (endsObject F s) o ≫ (endsSnocIso F s x).inv) := by
      rw [eval_whiskerLeft, eval_passDiagram x o s]
      exact padLeft_singleton F a _
    refine (eval_comp F G ((ofGenerator (.crossing x a o)).whiskerRight s)
      ((passDiagram x o s).whiskerLeft [a])).trans
      ((congrArg₂ CategoryStruct.comp (eval_crossing_whiskerRight F G x a o s) e).trans ?_)
    have h : overUnder (endObject F x) (endObject F a ⊗ endsObject F s) o =
        (α_ _ _ _).inv ≫ overUnder (endObject F x) (endObject F a) o ▷ endsObject F s ≫
          (α_ _ _ _).hom ≫ endObject F a ◁ overUnder (endObject F x) (endsObject F s) o ≫
            (α_ _ _ _).inv := by
      cases o
      · exact BraidedCategory.braiding_tensor_left_inv _ _ _
      · exact BraidedCategory.braiding_tensor_right_hom _ _ _
    change _ = overUnder (endObject F x) (endObject F a ⊗ endsObject F s) o ≫ _
    rw [h, whiskerLeft_comp]
    have k : ∀ {A B D E H K L : C} (p : A ⟶ B) (q : B ⟶ D) (r : D ⟶ E) (w : E ⟶ H) (i : K ≅ H)
        (v : H ⟶ L), (p ≫ q ≫ r) ≫ w ≫ v = (p ≫ q ≫ r ≫ w ≫ i.inv) ≫ i.hom ≫ v := by
      intros; simp
    exact k _ _ _ _ _ _

/-- The diagram of one coupon. -/
abbrev couponDiagram {s t : List (TangleEnd κ)} (box : Coupon s t) : SlicedTangle κ Coupon s t :=
  ofGenerator (.coupon box)

lemma eval_couponDiagram {s t : List (TangleEnd κ)} (box : Coupon s t) :
    (couponDiagram box).eval F G = G box :=
  eval_ofGenerator F G (.coupon box)

/-- A strand passes over or under a coupon. -/
lemma evalEq_slide {s t : List (TangleEnd κ)} (box : Coupon s t) (x : TangleEnd κ) (o : Bool) :
    EvalEq F G (⟨[x], .coupon box, []⟩ :: passRight x o t)
      (passRight x o s ++ [⟨[], .coupon box, [x]⟩]) := by
  refine ⟨x :: s, t ++ [x],
    (((couponDiagram box).whiskerLeft [x]).comp (passDiagram x o t)).isPath,
    ((passDiagram x o s).comp ((couponDiagram box).whiskerRight [x])).isPath, ?_⟩
  change (((couponDiagram box).whiskerLeft [x]).comp (passDiagram x o t)).eval F G =
    ((passDiagram x o s).comp ((couponDiagram box).whiskerRight [x])).eval F G
  refine (eval_comp F G ((couponDiagram box).whiskerLeft [x]) (passDiagram x o t)).trans
    (Eq.trans ?_ (eval_comp F G (passDiagram x o s) ((couponDiagram box).whiskerRight [x])).symm)
  rw [eval_whiskerLeft, eval_whiskerRight, eval_couponDiagram, eval_passDiagram, eval_passDiagram,
    padLeft_singleton, padRight_singleton]
  exact overUnder_slide (G box) o (endsSnocIso F s x) (endsSnocIso F t x).inv

omit [BraidedCategory C] [RibbonCategory C] in
lemma endsSnocIso_append (t : List (TangleEnd κ)) (a : TangleEnd κ) (s : List (TangleEnd κ)) :
    (endsSnocIso F t a).inv ▷ endsObject F s ≫
        (tensorListAppendIso (endObject F) (t ++ [a]) s).inv ≫
          eqToHom (congrArg (endsObject F) (List.append_assoc t [a] s)) =
      (α_ (endsObject F t) (endObject F a) (endsObject F s)).hom ≫
        (tensorListAppendIso (endObject F) t (a :: s)).inv := by
  have k : ∀ {Z W : C} (T X S : C) (A : Z ≅ T ⊗ (X ⊗ 𝟙_ C)) (B : W ≅ T ⊗ X ⊗ S) {V : C}
      (P : V ≅ Z ⊗ S) (q : V ⟶ W),
      P.hom ≫ A.hom ▷ S = q ≫ B.hom ≫
          T ◁ (X ◁ (λ_ S).inv ≫ (α_ X (𝟙_ C) S).inv) ≫ (α_ T (X ⊗ 𝟙_ C) S).inv →
      (T ◁ (ρ_ X).inv ≫ A.inv) ▷ S ≫ P.inv ≫ q = (α_ T X S).hom ≫ B.inv := by
    intro Z W T X S A B V P q h
    have e : q = P.hom ≫ A.hom ▷ S ≫ (α_ T (X ⊗ 𝟙_ C) S).hom ≫
        T ◁ ((α_ X (𝟙_ C) S).hom ≫ X ◁ (λ_ S).hom) ≫ B.inv := by
      rw [← Category.assoc P.hom, h]; simp
    rw [e]
    simp only [comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc,
      inv_hom_whiskerRight_assoc]
    monoidal
  exact k (endsObject F t) (endObject F a) (endsObject F s)
    (tensorListAppendIso (endObject F) t [a]) (tensorListAppendIso (endObject F) t (a :: s))
    (tensorListAppendIso (endObject F) (t ++ [a]) s) _
    (tensorListAppendIso_assoc (endObject F) t [a] s)

lemma eval_crossingDiagram (o : Bool) : ∀ s t : List (TangleEnd κ),
    (⟨braidWord o s t, isPath_braidWord o s t⟩ : SlicedTangle κ Coupon (s ++ t) (t ++ s)).eval F G
      = (tensorListAppendIso (endObject F) s t).hom ≫
        overUnder (endsObject F s) (endsObject F t) o ≫
          (tensorListAppendIso (endObject F) t s).inv
  | [], t => by
    have e : tensorListAppendIso (endObject F) t [] =
        eqToIso (congrArg (endsObject F) (List.append_nil t)) ≪≫ (ρ_ (endsObject F t)).symm :=
      Iso.ext (tensorListAppendIso_nil_right (endObject F) t)
    change eqToHom (congrArg (endsObject F) (List.append_nil t).symm) = (λ_ (endsObject F t)).inv ≫
      overUnder (𝟙_ C) (endsObject F t) o ≫ (tensorListAppendIso (endObject F) t []).inv
    rw [e]
    cases o <;> simp [overUnder, braiding_tensorUnit_left, braiding_inv_tensorUnit_right]
  | a :: s, t => by
    let d : SlicedTangle κ Coupon ((a :: t) ++ s) (t ++ (a :: s)) :=
      ((passDiagram a o t).whiskerRight s).copy rfl (List.append_assoc t [a] s)
    let c : SlicedTangle κ Coupon (a :: (s ++ t)) (a :: (t ++ s)) :=
      (⟨braidWord o s t, isPath_braidWord o s t⟩ : SlicedTangle κ Coupon _ _).whiskerLeft [a]
    have ec : c.eval F G = endObject F a ◁ ((tensorListAppendIso (endObject F) s t).hom ≫
        overUnder (endsObject F s) (endsObject F t) o ≫
          (tensorListAppendIso (endObject F) t s).inv) := by
      rw [eval_whiskerLeft, eval_crossingDiagram o s t]
      exact padLeft_singleton F a _
    have ed : d.eval F G =
        endObject F a ◁ (tensorListAppendIso (endObject F) t s).hom ≫ (α_ _ _ _).inv ≫
          overUnder (endObject F a) (endsObject F t) o ▷ endsObject F s ≫
            (α_ (endsObject F t) (endObject F a) (endsObject F s)).hom ≫
              (tensorListAppendIso (endObject F) t (a :: s)).inv := by
      rw [eval_copy, eval_whiskerRight, eval_passDiagram, ← endsSnocIso_append]
      change 𝟙 _ ≫ (((endObject F a ◁ (tensorListAppendIso (endObject F) t s).hom) ≫
        (α_ _ _ _).inv) ≫ (overUnder (endObject F a) (endsObject F t) o ≫
          (endsSnocIso F t a).inv) ▷ endsObject F s ≫ _) ≫ _ = _
      simp only [comp_whiskerRight, Category.assoc, Category.id_comp]
    refine (eval_comp F G c d).trans ((congrArg₂ CategoryStruct.comp ec ed).trans ?_)
    have h : overUnder (endObject F a ⊗ endsObject F s) (endsObject F t) o =
        (α_ _ _ _).hom ≫ endObject F a ◁ overUnder (endsObject F s) (endsObject F t) o ≫
          (α_ _ _ _).inv ≫ overUnder (endObject F a) (endsObject F t) o ▷ endsObject F s ≫
            (α_ _ _ _).hom := by
      cases o
      · exact BraidedCategory.braiding_tensor_right_inv _ _ _
      · exact BraidedCategory.braiding_tensor_left_hom _ _ _
    change _ = (endObject F a ◁ (tensorListAppendIso (endObject F) s t).hom ≫ (α_ _ _ _).inv) ≫
      overUnder (endObject F a ⊗ endsObject F s) (endsObject F t) o ≫ _
    rw [h]
    have k : ∀ {W T' Z : C} (X S T : C) (A : W ⟶ S ⊗ T) (u : S ⊗ T ⟶ T ⊗ S) (B : T' ≅ T ⊗ S)
        (v : (X ⊗ T) ⊗ S ⟶ (T ⊗ X) ⊗ S) (w : T ⊗ (X ⊗ S) ⟶ Z),
        X ◁ (A ≫ u ≫ B.inv) ≫ X ◁ B.hom ≫ (α_ X T S).inv ≫ v ≫ (α_ T X S).hom ≫ w =
          (X ◁ A ≫ (α_ X S T).inv) ≫ ((α_ X S T).hom ≫ X ◁ u ≫ (α_ X T S).inv ≫ v ≫
            (α_ T X S).hom) ≫ w := by
      intros; simp
    exact k _ _ _ _ _ _ _ _

end SlicedTangle

end Canon
