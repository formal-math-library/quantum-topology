/-
Tests of the evaluation of sliced diagrams of coloured tangles.
-/
import Canon.Published3.Tangle.Evaluation
import Canon.Published3.Tangle.SlicedTangleOperations
import Canon.Lemmas.ModifiedTrace.PointedExample
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.TensorCat.VecTrace

/-!
# Tests for the evaluation of sliced diagrams

* The evaluation sends vertical strands to identities, a diagram on top of another to the composite,
  and the diagram of one elementary tangle to the value of this tangle.  The two crossings of two
  strands have inverse values.
* A sliced diagram is written as an expression in elementary ribbon graphs, and
  `RibbonDiagramB.eval` gives the expression the value of the diagram.  For a ribbon twist, diagrams
  whose ribbon graphs are isotopic therefore have the same value.
* In the pointed category of the bicharacter `2 ^ (x * y)` on `ℤ/4`, with values in `ℤ/5`, the
  braiding is not symmetric and the ribbon twist `signTwist` is not trivial.  There the values of
  crossings, zigzags, circles, curls, of the Hopf link, of a trefoil and of a theta graph with two
  coupons are computed.
* In finite-dimensional vector spaces, a circle through a coupon has the trace of the colour of the
  coupon for value.
-/

namespace Published3.EvaluationSanity

universe u v w w'

open CategoryTheory MonoidalCategory Diagram.Layered TensorCat TensorCat.Pointed
  ModifiedTrace.Example

/-! ### Stacks and single elementary tangles -/

section General

variable {I : Type w} {K : Type w'} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] (F : I → C)

/-- Without strands on the right the object of a row is unchanged, by the right unitor. -/
theorem endsObjectAppend_nil : ∀ s : List (TangleEnd I), endsObjectAppend F s [] =
    eqToIso (congrArg (endsObject F) (List.append_nil s)) ≪≫ (ρ_ (endsObject F s)).symm
  | [] => Iso.ext ((Category.id_comp _).trans unitors_inv_equal.symm).symm
  | a :: s => by
    refine (congrArg (fun e : endsObject F (s ++ []) ≅ endsObject F s ⊗ 𝟙_ C =>
      whiskerLeftIso (a.toObject F) e ≪≫ (α_ (a.toObject F) (endsObject F s) (𝟙_ C)).symm)
      (endsObjectAppend_nil s)).trans (Iso.ext ?_)
    simp [whiskerLeft_eqToHom, endsObject]
    rfl

/-- Tensoring with two empty rows changes nothing. -/
theorem endsWhisker_nil {s t : List (TangleEnd I)} (f : endsObject F s ⟶ endsObject F t) :
    endsWhisker F [] [] f = eqToHom (congrArg (endsObject F) (List.append_nil s)) ≫ f ≫
      eqToHom (congrArg (endsObject F) (List.append_nil t)).symm := by
  have aux : ∀ {X Y X' Y' : C} (hX : X' = X) (hY : Y' = Y) (f : X ⟶ Y) (e : X' ≅ X ⊗ 𝟙_ C)
      (e' : Y' ≅ Y ⊗ 𝟙_ C), e = eqToIso hX ≪≫ (ρ_ X).symm → e' = eqToIso hY ≪≫ (ρ_ Y).symm →
      e.hom ≫ ((λ_ X).inv ≫ 𝟙_ C ◁ f ≫ (λ_ Y).hom) ▷ 𝟙_ C ≫ e'.inv =
        eqToHom hX ≫ f ≫ eqToHom hY.symm := by
    intro X Y X' Y' hX hY f e e' he he'
    subst hX hY he he'
    simp
  exact aux _ _ f _ _ (endsObjectAppend_nil F s) (endsObjectAppend_nil F t)

variable [BraidedCategory C] {bot top : K → List (TangleEnd I)} (θ : 𝟭 C ≅ 𝟭 C)
  (G : ∀ k, endsObject F (bot k) ⟶ endsObject F (top k)) {s t r : List (TangleEnd I)}

/-- The value of a word followed by another is the composite of their values. -/
theorem wordEvaluation_append {w w' : List (SimpleTangle I K)}
    (h : IsPath TangleEnd.flip bot top s w t) (h' : IsPath TangleEnd.flip bot top t w' r) :
    wordEvaluation θ F G (w ++ w') (SlicedTangle.isPath_append h h') =
      wordEvaluation θ F G w h ≫ wordEvaluation θ F G w' h' := by
  induction w generalizing s with
  | nil => cases h; exact (Category.id_comp _).symm
  | cons l w ih =>
    refine (congrArg (fun f => eqToHom (congrArg (endsObject F) h.1) ≫
      endsWhisker F l.1 l.2.2 (ElementaryTangle.evaluation θ F G l.2.1) ≫ f) (ih h.2)).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- Vertical strands have the identity for value. -/
theorem evaluation_id : (SlicedTangle.id s : SlicedTangle bot top s s).evaluation θ F G = 𝟙 _ :=
  rfl

/-- The value of a diagram on top of another is the composite of their values. -/
theorem evaluation_comp (T : SlicedTangle bot top s t) (T' : SlicedTangle bot top t r) :
    (T.comp T').evaluation θ F G = T.evaluation θ F G ≫ T'.evaluation θ F G :=
  wordEvaluation_append F θ G T.2 T'.2

/-- The diagram of one elementary tangle has the value of the elementary tangle. -/
theorem evaluation_ofElementary (g : ElementaryTangle I K) :
    (SlicedTangle.ofElementary g : SlicedTangle bot top _ _).evaluation θ F G =
      ElementaryTangle.evaluation θ F G g := by
  have key : ∀ {s t : List (TangleEnd I)} (f : endsObject F s ⟶ endsObject F t)
      (h : s = [] ++ s ++ []) (h' : [] ++ t ++ [] = t),
      eqToHom (congrArg (endsObject F) h) ≫ endsWhisker F [] [] f ≫
        eqToHom (congrArg (endsObject F) h') = f := by
    intro s t f h h'
    rw [endsWhisker_nil]
    simp
  exact key (ElementaryTangle.evaluation θ F G g) (List.append_nil _).symm (List.append_nil _)

/-- A crossing followed by the crossing back, in which the same strand is over, has the identity for
value. -/
theorem evaluation_cross_cross (a b : TangleEnd I) (over : Bool) :
    ElementaryTangle.evaluation θ F G (.inr (.inr (.inr (a, b, over)))) ≫
      ElementaryTangle.evaluation θ F G (.inr (.inr (.inr (b, a, !over)))) =
        𝟙 (endsObject F [a, b]) := by
  have key : ∀ {X Y Z W : C} (e : X ≅ Y) (f : Y ≅ Z) (g : W ≅ Z),
      (e.hom ≫ f.hom ≫ g.inv) ≫ g.hom ≫ f.inv ≫ e.inv = 𝟙 X := by
    intro X Y Z W e f g
    simp
  cases over
  · exact key (endsObjectPair F a b) (β_ (b.toObject F) (a.toObject F)).symm (endsObjectPair F b a)
  · exact key (endsObjectPair F a b) (β_ (a.toObject F) (b.toObject F)) (endsObjectPair F b a)

end General

/-! ### Agreement with the evaluation of ribbon graphs -/

section RibbonGraph

variable {I : Type w} {K : Type w'} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] (F : I → C)

/-- The signed colour of an end, as a row. -/
abbrev signed (a : TangleEnd I) : FreeMonoidalCategory (C × Bool) :=
  .of (F a.1, a.2)

/-- The row of signed colours of a row of ends, bracketed to the right. -/
def row : List (TangleEnd I) → FreeMonoidalCategory (C × Bool)
  | [] => .unit
  | a :: s => (signed F a).tensor (row s)

/-- The identity between the two objects of a row. -/
def rowIso : (s : List (TangleEnd I)) → (RibbonDiagramB.obj (row F s) ≅ endsObject F s)
  | [] => Iso.refl (𝟙_ C)
  | a :: s => whiskerLeftIso (a.toObject F) (rowIso s)

/-- The rebracketing of a row that consists of two parts. -/
def rowAppend : (s t : List (TangleEnd I)) → (row F (s ++ t) ≅ (row F s).tensor (row F t))
  | [], t => (λ_ (row F t)).symm
  | a :: s, t => whiskerLeftIso (signed F a) (rowAppend s t) ≪≫
      (α_ (signed F a) (row F s) (row F t)).symm

/-- The rebracketing of a row of two ends. -/
def rowPair (a b : TangleEnd I) : row F [a, b] ≅ (signed F a).tensor (signed F b) :=
  whiskerLeftIso (signed F a) (ρ_ (signed F b))

/-- The ribbon graph `D` with parallel strands on both sides. -/
def whiskerGraph (p q : List (TangleEnd I)) {s t : List (TangleEnd I)}
    (D : RibbonDiagramB C (row F s) (row F t)) :
    RibbonDiagramB C (row F (p ++ s ++ q)) (row F (p ++ t ++ q)) :=
  .comp (.struct (rowAppend F (p ++ s) q).hom) (.comp
    (.tensor (.comp (.struct (rowAppend F p s).hom)
      (.comp (.tensor (.id (row F p)) D) (.struct (rowAppend F p t).inv))) (.id (row F q)))
    (.struct (rowAppend F (p ++ t) q).inv))

variable {bot top : K → List (TangleEnd I)} (G : ∀ k, endsObject F (bot k) ⟶ endsObject F (top k))

/-- The ribbon graph of an elementary tangle. -/
def elementaryGraph : (g : ElementaryTangle I K) →
    RibbonDiagramB C (row F (g.bottom bot)) (row F (g.top top))
  | .inl k => .coupon _ _ ((rowIso F (bot k)).hom ≫ G k ≫ (rowIso F (top k)).inv)
  | .inr (.inl (i, true)) => (.comp (.struct (rowPair F (i, false) (i, true)).hom) (.cap (F i)))
  | .inr (.inl (i, false)) => .comp (.struct (rowPair F (i, true) (i, false)).hom)
      (.comp (.tensor (.twist (signed F (i, true))) (.id (signed F (i, false))))
        (.comp (.crossing (signed F (i, true)) (signed F (i, false))) (.cap (F i))))
  | .inr (.inr (.inl (i, true))) =>
      .comp (.cup (F i)) (.struct (rowPair F (i, true) (i, false)).inv)
  | .inr (.inr (.inl (i, false))) => .comp (.cup (F i))
      (.comp (.crossing (signed F (i, true)) (signed F (i, false)))
        (.comp (.tensor (.id (signed F (i, false))) (.twist (signed F (i, true))))
          (.struct (rowPair F (i, false) (i, true)).inv)))
  | .inr (.inr (.inr (a, b, true))) => .comp (.struct (rowPair F a b).hom)
      (.comp (.crossing (signed F a) (signed F b)) (.struct (rowPair F b a).inv))
  | .inr (.inr (.inr (a, b, false))) => .comp (.struct (rowPair F a b).hom)
      (.comp (.crossingInv (signed F b) (signed F a)) (.struct (rowPair F b a).inv))

/-- The ribbon graph of a word of simple tangles. -/
def wordGraph {t : List (TangleEnd I)} : (w : List (SimpleTangle I K)) → {s : List (TangleEnd I)} →
    IsPath TangleEnd.flip bot top s w t → RibbonDiagramB C (row F s) (row F t)
  | [], _, h => .struct (eqToHom (congrArg (row F) h))
  | l :: w, _, h => .comp (.struct (eqToHom (congrArg (row F) h.1)))
      (.comp (whiskerGraph F l.1 l.2.2 (elementaryGraph F G l.2.1)) (wordGraph w h.2))

/-- Identities make a commutative square with any morphism. -/
theorem commSq_id {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : CommSq (𝟙 X) f f (𝟙 Y) :=
  ⟨(Category.id_comp f).trans (Category.comp_id f).symm⟩

/-- The tensor product of two commutative squares commutes. -/
theorem commSq_tensor {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X Y X' Y' Z W Z' W' : C} {f : X ⟶ Y} {x : X ⟶ X'} {y : Y ⟶ Y'} {f' : X' ⟶ Y'} {g : Z ⟶ W}
    {z : Z ⟶ Z'} {w : W ⟶ W'} {g' : Z' ⟶ W'} (h : CommSq f x y f') (h' : CommSq g z w g') :
    CommSq (f ⊗ₘ g) (x ⊗ₘ z) (y ⊗ₘ w) (f' ⊗ₘ g') :=
  ⟨by rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h.w, h'.w]⟩

/-- The objects of a row of two ends are the same. -/
theorem rowIso_pair_hom (a b : TangleEnd I) : (rowIso F [a, b]).hom = 𝟙 (endsObject F [a, b]) :=
  (congrArg (a.toObject F ◁ ·) (whiskerLeft_id (b.toObject F) (𝟙_ C))).trans (whiskerLeft_id _ _)

/-- The rebracketings of equal rows have equal values. -/
theorem commSq_cast {s t : List (TangleEnd I)} (h : s = t) :
    CommSq ((FreeMonoidalCategory.project RibbonDiagramB.signedObj).map
      (eqToHom (congrArg (row F) h))) (rowIso F s).hom (rowIso F t).hom
      (eqToHom (congrArg (endsObject F) h)) := by
  subst h
  exact commSq_id _

/-- The value of a rebracketing beside one strand. -/
theorem project_map_whiskerLeft (X : FreeMonoidalCategory (C × Bool))
    {Y Z : FreeMonoidalCategory (C × Bool)} (s : Y ⟶ Z) :
    (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map (X ◁ s) =
      (RibbonDiagramB.obj X ◁ (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map s :
        RibbonDiagramB.obj X ⊗ RibbonDiagramB.obj Y ⟶
          RibbonDiagramB.obj X ⊗ RibbonDiagramB.obj Z) := by
  induction s using Quotient.inductionOn
  rfl

/-- The two rebracketings of a row that consists of two parts agree. -/
theorem commSq_append : ∀ s t : List (TangleEnd I),
    CommSq ((FreeMonoidalCategory.project RibbonDiagramB.signedObj).mapIso (rowAppend F s t)).hom
      (rowIso F (s ++ t)).hom ((rowIso F s).hom ⊗ₘ (rowIso F t).hom) (endsObjectAppend F s t).hom
  | [], t => ⟨(congrArg ((λ_ (RibbonDiagramB.obj (row F t))).inv ≫ ·)
      (id_tensorHom (𝟙_ C) (rowIso F t).hom)).trans
        (leftUnitor_inv_naturality (rowIso F t).hom).symm⟩
  | a :: s, t => by
    have key : ∀ {A X S T X' S' T' : C} {P : X ⟶ S ⊗ T} {e : X ⟶ X'} {f : S ⟶ S'} {g : T ⟶ T'}
        {P' : X' ⟶ S' ⊗ T'}, CommSq P e (f ⊗ₘ g) P' →
        CommSq (A ◁ P ≫ (α_ A S T).inv) (A ◁ e) (A ◁ f ⊗ₘ g) (A ◁ P' ≫ (α_ A S' T').inv) := by
      intro A X S T X' S' T' P e f g P' h
      refine ⟨?_⟩
      rw [← id_tensorHom A f, Category.assoc, ← associator_inv_naturality, id_tensorHom,
        ← whiskerLeft_comp_assoc, h.w, whiskerLeft_comp_assoc]
    have h := key (A := a.toObject F) (commSq_append s t)
    have e : ((FreeMonoidalCategory.project RibbonDiagramB.signedObj).mapIso
        (rowAppend F (a :: s) t)).hom = a.toObject F ◁
          ((FreeMonoidalCategory.project RibbonDiagramB.signedObj).mapIso (rowAppend F s t)).hom ≫
            (α_ (a.toObject F) (RibbonDiagramB.obj (row F s)) (RibbonDiagramB.obj (row F t))).inv :=
      ((FreeMonoidalCategory.project RibbonDiagramB.signedObj).map_comp _ _).trans
        (congrArg (· ≫ (α_ (a.toObject F) (RibbonDiagramB.obj (row F s))
          (RibbonDiagramB.obj (row F t))).inv)
            (project_map_whiskerLeft (signed F a) (rowAppend F s t).hom))
    rw [e]
    exact h

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The ribbon graph of an elementary tangle has the value of the elementary tangle. -/
theorem commSq_elementaryGraph (g : ElementaryTangle I K) :
    CommSq (RibbonDiagramB.eval θ (elementaryGraph F G g)) (rowIso F (g.bottom bot)).hom
      (rowIso F (g.top top)).hom (ElementaryTangle.evaluation θ F G g) := by
  have key : ∀ {X Y : C} {f f' : X ⟶ Y} {i : X ⟶ X} {j : Y ⟶ Y}, i = 𝟙 X → j = 𝟙 Y → f = f' →
      CommSq f i j f' := by
    rintro X Y f f' i j rfl rfl rfl
    exact ⟨(Category.comp_id f).trans (Category.id_comp f).symm⟩
  match g with
  | .inl k =>
    exact ⟨show ((rowIso F (bot k)).hom ≫ G k ≫ (rowIso F (top k)).inv) ≫ (rowIso F (top k)).hom =
      (rowIso F (bot k)).hom ≫ G k by simp⟩
  | .inr (.inl (i, true)) => exact key (rowIso_pair_hom F _ _) rfl rfl
  | .inr (.inl (i, false)) =>
    exact key (rowIso_pair_hom F _ _) rfl (congrArg (fun f => (endsObjectPair F (i, true)
      (i, false)).hom ≫ f ≫ (β_ (F i) (F i)ᘁ).hom ≫ ε_ (F i) (F i)ᘁ)
        (tensorHom_id (θ.hom.app (F i)) (F i)ᘁ))
  | .inr (.inr (.inl (i, true))) => exact key rfl (rowIso_pair_hom F _ _) rfl
  | .inr (.inr (.inl (i, false))) =>
    refine key rfl (rowIso_pair_hom F _ _) ?_
    refine (congrArg (fun f => η_ (F i) (F i)ᘁ ≫ (β_ (F i) (F i)ᘁ).hom ≫ f ≫
      (endsObjectPair F (i, false) (i, true)).inv) (id_tensorHom (F i)ᘁ (θ.hom.app (F i)))).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  | .inr (.inr (.inr (a, b, true))) => exact key (rowIso_pair_hom F _ _) (rowIso_pair_hom F _ _) rfl
  | .inr (.inr (.inr (a, b, false))) =>
    exact key (rowIso_pair_hom F _ _) (rowIso_pair_hom F _ _) rfl

/-- Parallel strands beside a ribbon graph give tensor products with identities. -/
theorem commSq_whiskerGraph (p q : List (TangleEnd I)) {s t : List (TangleEnd I)}
    {D : RibbonDiagramB C (row F s) (row F t)} {f : endsObject F s ⟶ endsObject F t}
    (h : CommSq (RibbonDiagramB.eval θ D) (rowIso F s).hom (rowIso F t).hom f) :
    CommSq (RibbonDiagramB.eval θ (whiskerGraph F p q D)) (rowIso F (p ++ s ++ q)).hom
      (rowIso F (p ++ t ++ q)).hom (endsWhisker F p q f) := by
  have h₁ := commSq_tensor (commSq_id (rowIso F p).hom) h
  have h₂ := commSq_tensor ((commSq_append F p s).horiz_comp (h₁.horiz_comp
    (commSq_append F p t).horiz_inv)) (commSq_id (rowIso F q).hom)
  rw [id_tensorHom (endsObject F p), tensorHom_id _ (endsObject F q)] at h₂
  exact (commSq_append F (p ++ s) q).horiz_comp
    (h₂.horiz_comp (commSq_append F (p ++ t) q).horiz_inv)

/-- The ribbon graph of a word of simple tangles has the value of the word. -/
theorem commSq_wordGraph {t : List (TangleEnd I)} : ∀ (w : List (SimpleTangle I K))
    {s : List (TangleEnd I)} (h : IsPath TangleEnd.flip bot top s w t),
    CommSq (RibbonDiagramB.eval θ (wordGraph F G w h)) (rowIso F s).hom (rowIso F t).hom
      (wordEvaluation θ F G w h)
  | [], _, h => commSq_cast F h
  | l :: w, _, h => (commSq_cast F h.1).horiz_comp ((commSq_whiskerGraph F θ l.1 l.2.2
      (commSq_elementaryGraph F G θ l.2.1)).horiz_comp (commSq_wordGraph w h.2))

/-- The Reshetikhin–Turaev functor on ribbon graphs gives the ribbon graph of a sliced diagram the
value of the diagram. -/
theorem evaluation_eq_eval {s t : List (TangleEnd I)} (T : SlicedTangle bot top s t) :
    T.evaluation θ F G = (rowIso F s).inv ≫ RibbonDiagramB.eval θ (wordGraph F G T.1 T.2) ≫
      (rowIso F t).hom := by
  rw [(commSq_wordGraph F G θ T.1 T.2).w, Iso.inv_hom_id_assoc]
  rfl

/-- For a ribbon twist, sliced diagrams with isotopic ribbon graphs have the same value. -/
theorem evaluation_eq_of_isotopic (hθ : IsRibbon θ) {s t : List (TangleEnd I)}
    (T T' : SlicedTangle bot top s t)
    (h : RibbonDiagramB.IsotopicB (wordGraph F G T.1 T.2) (wordGraph F G T'.1 T'.2)) :
    T.evaluation θ F G = T'.evaluation θ F G := by
  rw [evaluation_eq_eval, evaluation_eq_eval, RibbonDiagramB.eval_eq_of_isotopic hθ h]

end RibbonGraph

/-! ### Values in the pointed category -/

section Numbers

/-- The sliced diagrams without coupons that are coloured by `ℤ/4`. -/
abbrev Diagram4 (s t : List (TangleEnd (ZMod 4))) : Type :=
  SlicedTangle (K := Empty) Empty.elim Empty.elim s t

/-- The value of a diagram in the pointed category, for the ribbon twist `signTwist`. -/
def value {s t : List (TangleEnd (ZMod 4))} (T : Diagram4 s t) : ZMod 5 :=
  scalar (T.evaluation signTwist ob fun k => k.elim)

/-- The four crossings of two strands of colour `1`: braidings are powers of `2`, and the opposite
crossing of two strands that run upwards has the inverse value. -/
theorem value_cross :
    scalar (ElementaryTangle.evaluation (K := Empty) (bot := Empty.elim) (top := Empty.elim)
        signTwist ob (fun k => k.elim) (Piece.cross (1, true) (1, true) true)) = 2 ∧
      scalar (ElementaryTangle.evaluation (K := Empty) (bot := Empty.elim) (top := Empty.elim)
        signTwist ob (fun k => k.elim) (Piece.cross (1, true) (1, true) false)) = 3 ∧
      scalar (ElementaryTangle.evaluation (K := Empty) (bot := Empty.elim) (top := Empty.elim)
        signTwist ob (fun k => k.elim) (Piece.cross (1, true) (1, false) true)) = 3 ∧
      scalar (ElementaryTangle.evaluation (K := Empty) (bot := Empty.elim) (top := Empty.elim)
        signTwist ob (fun k => k.elim) (Piece.cross (1, true) (1, false) false)) = 2 := by
  decide

/-- The circle of colour `i` whose left half runs upwards if `up` is true, and downwards
otherwise. -/
def circle (i : ZMod 4) (up : Bool) : Diagram4 [] [] :=
  ⟨[([], Piece.cup (i, up), []), ([], Piece.cap (i, !up), [])], by
    cases up <;> exact ⟨rfl, rfl, rfl⟩⟩

/-- Circles have the dimension `(-1) ^ i` of their colour for value, in both directions. -/
theorem value_circle : ∀ (i : ZMod 4) (up : Bool), value (circle i up) = (-1) ^ i.val := by
  decide

/-- The zigzag of a strand with the end `a` that goes up, down on the right, and up again. -/
def zigzag (a : TangleEnd (ZMod 4)) : Diagram4 [a] [a] :=
  ⟨[([a], Piece.cup a.flip, []), ([], Piece.cap a.flip, [a])], by
    obtain ⟨i, _ | _⟩ := a <;> exact ⟨rfl, rfl, rfl⟩⟩

/-- Zigzags have the value of a vertical strand, for the four colours and both directions. -/
theorem value_zigzag : ∀ (i : ZMod 4) (up : Bool), value (zigzag (i, up)) = 1 := by
  decide

/-- A strand of colour `i` that runs upwards, with a curl on its right. -/
def curl (i : ZMod 4) (over : Bool) : Diagram4 [(i, true)] [(i, true)] :=
  ⟨[([(i, true)], Piece.cup (i, true), []),
    ([], Piece.cross (i, true) (i, true) over, [(i, false)]),
    ([(i, true)], Piece.cap (i, false), [])], ⟨rfl, rfl, rfl, rfl⟩⟩

/-- A curl has the twist, or its inverse, for value: curls are not removed. -/
theorem value_curl : value (curl 1 true) = 3 ∧ value (curl 1 false) = 2 ∧
    value (curl 2 true) = 1 ∧ value (curl 2 false) = 1 := by
  decide

/-- The closure of a word of crossings `true` (first strand over) and `false` of two strands of
colour `1` that run upwards. -/
def closure2 (w : List Bool) : Diagram4 [] [] :=
  ⟨[([], Piece.cup (1, true), []), ([(1, true)], Piece.cup (1, true), [(1, false)])] ++
      w.map (fun over => ([], Piece.cross (1, true) (1, true) over, [(1, false), (1, false)])) ++
    [([(1, true)], Piece.cap (1, false), [(1, false)]), ([], Piece.cap (1, false), [])], by
    refine ⟨rfl, rfl, ?_⟩
    induction w with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons over w ih => exact ⟨rfl, ih⟩⟩

/-- The Hopf link has the value `2 ^ 2 = -1`, the unlink of two circles `(-1) ^ 2`, and the trefoil
with three positive crossings and its mirror image the values `2 ^ 3` and `3 ^ 3`. -/
theorem value_closure2 : value (closure2 [true, true]) = 4 ∧ value (closure2 []) = 1 ∧
    value (closure2 [true, false]) = 1 ∧ value (closure2 [true, true, true]) = 3 ∧
      value (closure2 [false, false, false]) = 2 := by
  decide

/-- The ends below the two coupons of a theta graph. -/
def thetaBot : Bool → List (TangleEnd (ZMod 4))
  | true => [(3, true)]
  | false => [(1, true), (2, true)]

/-- The colours of the two coupons of a theta graph: the scalars `2` and `1`. -/
def thetaColour : ∀ k, endsObject ob (thetaBot k) ⟶ endsObject ob (thetaBot !k)
  | true => ofScalar 2 (by decide)
  | false => ofScalar 1 (by decide)

/-- The theta graph: a strand of colour `3` splits into strands of the colours `1` and `2`, which
join again. -/
def theta : SlicedTangle thetaBot (fun k => thetaBot !k) [] [] :=
  ⟨[([], Piece.cup (3, true), []), ([], Piece.node true, [(3, false)]),
    ([], Piece.node false, [(3, false)]), ([], Piece.cap (3, false), [])],
    ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The theta graph has the value `-1 * 2 = 3`. -/
theorem scalar_theta : scalar (theta.evaluation signTwist ob thetaColour) = 3 := by
  decide

end Numbers

/-! ### Finite-dimensional vector spaces -/

section VectorSpaces

/-- The circle through a coupon on its left half, which runs upwards. -/
def couponCircle : SlicedTangle (I := Unit) (K := Unit) (fun _ => [((), true)])
    (fun _ => [((), true)]) [] [] :=
  ⟨[([], Piece.cup ((), true), []), ([], Piece.node (), [((), false)]),
    ([], Piece.cap ((), false), [])], ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The coupon with one end below and one end above, coloured by the endomorphism `f`. -/
def couponColour {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {V : C} (f : V ⟶ V) (_ : Unit) :
    endsObject (fun _ : Unit => V) [((), true)] ⟶ endsObject (fun _ : Unit => V) [((), true)] :=
  f ▷ 𝟙_ C

/-- In a braided category with duals, the circle of colour `V` through a coupon of colour `f` is the
coevaluation of `V`, followed by `f` and by the evaluation on the other side. -/
theorem evaluation_couponCircle {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (V : C) (f : V ⟶ V) :
    couponCircle.evaluation θ (fun _ => V) (couponColour f) =
      η_ V Vᘁ ≫ f ▷ Vᘁ ≫ ModifiedTrace.twistedEvaluation θ V := by
  have h₁ := endsWhisker_nil (fun _ : Unit => V) (s := []) (t := [((), true), ((), false)])
    (η_ V Vᘁ ≫ (V ◁ (ρ_ Vᘁ).inv))
  have h₂ := endsWhisker_nil (fun _ : Unit => V) (s := [((), true), ((), false)]) (t := [])
    (V ◁ (ρ_ Vᘁ).hom ≫ ModifiedTrace.twistedEvaluation θ V)
  have h₃ : endsWhisker (fun _ : Unit => V) [] [((), false)] (couponColour f ()) =
      f ▷ (Vᘁ ⊗ 𝟙_ C) := by
    change (V ◁ (λ_ (Vᘁ ⊗ 𝟙_ C)).inv ≫ (α_ V (𝟙_ C) (Vᘁ ⊗ 𝟙_ C)).inv) ≫
        ((λ_ (V ⊗ 𝟙_ C)).inv ≫ 𝟙_ C ◁ f ▷ 𝟙_ C ≫ (λ_ (V ⊗ 𝟙_ C)).hom) ▷ (Vᘁ ⊗ 𝟙_ C) ≫
          (α_ V (𝟙_ C) (Vᘁ ⊗ 𝟙_ C)).hom ≫ V ◁ (λ_ (Vᘁ ⊗ 𝟙_ C)).hom = _
    monoidal
  have h : couponCircle.evaluation θ (fun _ => V) (couponColour f) =
      𝟙 (𝟙_ C) ≫ endsWhisker (fun _ : Unit => V) [] [] (s := []) (t := [((), true), ((), false)])
        (η_ V Vᘁ ≫ (V ◁ (ρ_ Vᘁ).inv)) ≫ 𝟙 _ ≫
      endsWhisker (fun _ : Unit => V) [] [((), false)] (couponColour f ()) ≫ 𝟙 _ ≫
      endsWhisker (fun _ : Unit => V) [] [] (s := [((), true), ((), false)]) (t := [])
        (V ◁ (ρ_ Vᘁ).hom ≫ ModifiedTrace.twistedEvaluation θ V) ≫ 𝟙 (𝟙_ C) := rfl
  have key : ∀ {A B : C} (g : 𝟙_ C ⟶ V ⊗ A) (e : A ≅ B) (g' : V ⊗ A ⟶ 𝟙_ C),
      𝟙 (𝟙_ C) ≫ (𝟙 _ ≫ (g ≫ V ◁ e.hom) ≫ 𝟙 _) ≫ 𝟙 _ ≫ f ▷ B ≫ 𝟙 _ ≫
        (𝟙 _ ≫ (V ◁ e.inv ≫ g') ≫ 𝟙 _) ≫ 𝟙 (𝟙_ C) = g ≫ f ▷ A ≫ g' := by
    intro A B g e g'
    simp [whisker_exchange_assoc]
  rw [h, h₁, h₂, h₃]
  exact key (η_ V Vᘁ) (ρ_ Vᘁ).symm (ModifiedTrace.twistedEvaluation θ V)

/-- In finite-dimensional vector spaces, the circle through a coupon has the trace of the colour of
the coupon for value. -/
theorem evaluation_couponCircle_fgModuleCat (k : Type u) [Field k] (V : FGModuleCat k) (f : V ⟶ V) :
    couponCircle.evaluation (Iso.refl (𝟭 (FGModuleCat k))) (fun _ => V) (couponColour f) =
      LinearMap.trace k V f.hom.hom • 𝟙 (𝟙_ (FGModuleCat k)) := by
  have h : ModifiedTrace.twistedEvaluation (Iso.refl (𝟭 (FGModuleCat k))) V =
      (β_ V Vᘁ).hom ≫ ε_ V Vᘁ :=
    (congrArg (· ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ) (id_whiskerRight V Vᘁ)).trans (Category.id_comp _)
  rw [evaluation_couponCircle, h]
  exact fgModuleCat_loop_braiding k V f

end VectorSpaces

end Published3.EvaluationSanity
