import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationBraiding
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationPadding
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationTurn

/-!
# Lines of blocks

A line of ends in which every end stands for a block of ends has the object of the line of the
blocks, one end for the object of each block. A crossing of two blocks beside other blocks is, read
through this, the crossing of the two ends.

## Main definitions

* `Canon.blockLine`, `Canon.blockEnds`, `Canon.blockIso`

## Main results

* `Canon.evalPath_blockCrossing`
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable {C : Type u} {κ : Type*} (B : κ → List (TangleEnd C))

/-- The ends of the blocks of a line of labelled ends. -/
def blockLine (s : List (TangleEnd κ)) : List (TangleEnd C) := s.flatMap fun e => B e.1

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- One upward end for each block, of the object of the block. -/
def blockEnds (s : List (TangleEnd κ)) : List (TangleEnd C) :=
  s.map fun e => (endsObject id (B e.1), true)

/-- The object of the ends of the blocks is that of the line of blocks. -/
def blockIso : ∀ s : List (TangleEnd κ),
    endsObject id (blockLine B s) ≅ endsObject id (blockEnds B s)
  | [] => Iso.refl _
  | e :: s => tensorListAppendIso (endObject id) (B e.1) (blockLine B s) ≪≫
      whiskerLeftIso (endsObject id (B e.1)) (blockIso s)

variable [BraidedCategory C] [RibbonCategory C]
  {Coupon : List (TangleEnd C) → List (TangleEnd C) → Type*}
  (G : ∀ ⦃s t : List (TangleEnd C)⦄, Coupon s t → (endsObject id s ⟶ endsObject id t))

open SlicedTangle

omit [RibbonCategory C] in
lemma crossingMap_true (X Y : C) (o : Bool) :
    crossingMap id ((X, true) : TangleEnd C) (Y, true) o = overUnder X Y o := by
  cases o <;> rfl

/-- A crossing of two blocks at the left of a line of blocks. -/
lemma evalPath_blockCrossing_nil (a b : TangleEnd κ) (o : Bool) (k : List (TangleEnd κ))
    {w : List (Slice C Coupon)}
    (hw : w = (braidWord o (B a.1) (B b.1)).map (Slice.whisker · [] (blockLine B k)))
    (hp : IsPath (blockLine B (a :: b :: k)) w (blockLine B (b :: a :: k))) :
    evalPath id G w hp ≫ (blockIso B (b :: a :: k)).hom = (blockIso B (a :: b :: k)).hom ≫
      padEnds id [] (blockEnds B k) (Generator.eval id G (.crossing
        (endsObject id (B a.1), true) (endsObject id (B b.1), true) o)) := by
  subst hw
  let d : SlicedTangle C Coupon (B a.1 ++ B b.1) (B b.1 ++ B a.1) :=
    ⟨braidWord o (B a.1) (B b.1), isPath_braidWord o _ _⟩
  let d' : SlicedTangle C Coupon (blockLine B (a :: b :: k))
      (blockLine B (b :: a :: k)) :=
    (d.whiskerRight (blockLine B k)).copy (List.append_assoc _ _ _) (List.append_assoc _ _ _)
  have e : evalPath id G _ hp = _ :=
    (rfl : evalPath id G _ hp = d'.eval id G).trans ((eval_copy id G
        (d.whiskerRight (blockLine B k))
      (List.append_assoc _ _ _) (List.append_assoc _ _ _)).trans
      (congrArg (fun x => eqToHom _ ≫ x ≫ eqToHom _) ((eval_whiskerRight id G d _).trans
        (congrArg (padRight id · (blockLine B k)) (eval_crossingDiagram id G o (B a.1) (B b.1))))))
  refine (congrArg (· ≫ _) e).trans (Eq.trans ?_ (congrArg ((blockIso B (a :: b :: k)).hom ≫ ·)
    (padEnds_crossing id G ((endsObject id (B a.1), true) : TangleEnd C)
      (endsObject id (B b.1), true) o (blockEnds B k)).symm))
  rw [crossingMap_true]
  let s := B a.1
  let t := B b.1
  let R := blockLine B k
  let f : C := endsObject id (blockEnds B k)
  have key : ∀ {X Y X' Y' Z Z' Q Q' : C} (S T R' : C) (A : Z ≅ S ⊗ X) (A' : Z' ≅ T ⊗ Y)
      (P : X ≅ T ⊗ R') (P' : Y ≅ S ⊗ R') (U : X' ≅ S ⊗ T) (U' : Y' ≅ T ⊗ S) (W : Q ≅ X' ⊗ R')
      (W' : Q' ≅ Y' ⊗ R') (g : Q ⟶ Z) (g' : Q' ⟶ Z') (i : Z ⟶ Q) (β : S ⊗ T ⟶ T ⊗ S) (f : C)
      (φ : R' ⟶ f),
      i ≫ g = 𝟙 Z → W.hom ≫ U.hom ▷ R' = g ≫ A.hom ≫ S ◁ P.hom ≫ (α_ S T R').inv →
      W'.hom ≫ U'.hom ▷ R' = g' ≫ A'.hom ≫ T ◁ P'.hom ≫ (α_ T S R').inv →
      (i ≫ (W.hom ≫ (U.hom ≫ β ≫ U'.inv) ▷ R' ≫ W'.inv) ≫ g') ≫ A'.hom ≫
          T ◁ (P'.hom ≫ S ◁ φ) =
        (A.hom ≫ S ◁ (P.hom ≫ T ◁ φ)) ≫ (α_ S T f).inv ≫ β ▷ f ≫ (α_ T S f).hom := by
    intro X Y X' Y' Z Z' Q Q' S T R' A A' P P' U U' W W' g g' i β f φ hi h h'
    have h₂ : W'.inv ≫ g' = U'.hom ▷ R' ≫ (α_ T S R').hom ≫ T ◁ P'.inv ≫ A'.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc W'.hom, h']
      simp
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% h, reassoc_of% hi, reassoc_of% h₂]
    simp only [inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]
  exact key _ _ _ (tensorListAppendIso _ s (t ++ R)) (tensorListAppendIso _ t (s ++ R))
    (tensorListAppendIso _ t R) (tensorListAppendIso _ s R) (tensorListAppendIso _ s t)
    (tensorListAppendIso _ t s) (tensorListAppendIso _ (s ++ t) R)
    (tensorListAppendIso _ (t ++ s) R) (eqToHom (congrArg (endsObject id)
        (List.append_assoc s t R)))
    (eqToHom (congrArg (endsObject id) (List.append_assoc t s R)))
    (eqToHom (congrArg (endsObject id) (List.append_assoc s t R)).symm) (overUnder _ _ o) f
    (blockIso B k).hom (by simp) (tensorListAppendIso_assoc _ s t R)
    (tensorListAppendIso_assoc _ t s R)

/-- **A crossing of two blocks among others is the crossing of two ends.** -/
theorem evalPath_blockCrossing (a b : TangleEnd κ) (o : Bool) (k : List (TangleEnd κ)) :
    ∀ (l : List (TangleEnd κ)) {w : List (Slice C Coupon)}
      (_ : w = (braidWord o (B a.1) (B b.1)).map (Slice.whisker · (blockLine B l) (blockLine B k)))
      (hp : IsPath (blockLine B (l ++ a :: b :: k)) w (blockLine B (l ++ b :: a :: k)))
      (hq : IsPath (blockEnds B (l ++ a :: b :: k)) [(⟨blockEnds B l, .crossing
        (endsObject id (B a.1), true) (endsObject id (B b.1), true) o, blockEnds B k⟩ :
          Slice C Coupon)] (blockEnds B (l ++ b :: a :: k))),
      evalPath id G w hp ≫ (blockIso B (l ++ b :: a :: k)).hom =
        (blockIso B (l ++ a :: b :: k)).hom ≫ evalPath id G _ hq
  | [], w, hw, hp, hq => by
    refine (evalPath_blockCrossing_nil B G a b o k hw hp).trans (congrArg (_ ≫ ·) ?_)
    show _ = 𝟙 _ ≫ padEnds id [] (blockEnds B k) _ ≫ 𝟙 _
    simp
  | c :: l, w, hw, hp, hq => by
    subst hw
    have hp' : IsPath (blockLine B (l ++ a :: b :: k))
        ((braidWord o (B a.1) (B b.1)).map (Slice.whisker (Coupon := Coupon) ·
          (blockLine B l) (blockLine B k))) (blockLine B (l ++ b :: a :: k)) := by
      simpa [blockLine] using (isPath_braidWord o (B a.1) (B b.1)).whisker
        (blockLine B l) (blockLine B k)
    have hq' : IsPath (blockEnds B (l ++ a :: b :: k)) [(⟨blockEnds B l, .crossing
        (endsObject id (B a.1), true) (endsObject id (B b.1), true) o, blockEnds B k⟩ :
          Slice C Coupon)] (blockEnds B (l ++ b :: a :: k)) := by
      refine ⟨?_, ?_⟩ <;>
        simp [blockEnds, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    let d : SlicedTangle C Coupon (blockLine B (l ++ a :: b :: k))
      (blockLine B (l ++ b :: a :: k)) := ⟨_, hp'⟩
    have hd : (d.whiskerLeft (B c.1)).slices = (braidWord o (B a.1) (B b.1)).map
        (Slice.whisker · (blockLine B (c :: l)) (blockLine B k)) := by
      show (List.map _ (List.map _ _)) = _
      rw [map_whisker_map_whisker, List.append_nil]
      rfl
    have e₁ : evalPath id G _ hp = padLeft id (B c.1) (evalPath id G _ hp') :=
      (evalPath_heq_eq id G hd (d.whiskerLeft (B c.1)).isPath).trans (eval_whiskerLeft id G _ d)
    let d₂ : SlicedTangle C Coupon _ _ := ⟨_, hq'⟩
    let c' : TangleEnd C := (endsObject id (B c.1), true)
    have hd₂ : (d₂.whiskerLeft [c']).slices = [(⟨blockEnds B (c :: l), .crossing
        (endsObject id (B a.1), true) (endsObject id (B b.1), true) o, blockEnds B k⟩ :
          Slice C Coupon)] := by
      simp [d₂, c', SlicedTangle.whiskerLeft, Slice.whisker, blockEnds]
    have e₂ : evalPath id G _ hq = endsObject id (B c.1) ◁ evalPath id G _ hq' :=
      (evalPath_heq_eq id G hd₂ (d₂.whiskerLeft [c']).isPath).trans
        ((eval_whiskerLeft id G [c'] d₂).trans (padLeft_singleton id c' _))
    rw [e₁, e₂]
    show padLeft id (B c.1) _ ≫ (tensorListAppendIso _ _ _).hom ≫ _ ◁ (blockIso B _).hom =
      ((tensorListAppendIso _ _ _).hom ≫ _ ◁ (blockIso B _).hom) ≫ _ ◁ _
    rw [padLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp]
    rw [evalPath_blockCrossing a b o k l rfl hp' hq']

end Canon
