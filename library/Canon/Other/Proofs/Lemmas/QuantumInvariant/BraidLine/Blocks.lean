import Canon.Other.Proofs.Lemmas.Knot.Tangle.GridSlices
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LineTrace

/-!
# Words on lines of blocks

A line in which every label stands for a block of labels has the object of the line of the
products of the blocks. Letters inside two neighbouring blocks act as one morphism at the two
places of the blocks, and the grid of two blocks of one or two labels as their crossing.

## Main definitions

* `Canon.BraidLine.blockObj`, `Canon.BraidLine.blockIso`

## Main results

* `Canon.BraidLine.act_append_right`: letters of a front act alone on it.
* `Canon.BraidLine.act_blockPair`: letters inside two blocks act at the two places of the blocks.
-/

open CategoryTheory MonoidalCategory

namespace Canon.BraidLine

open SlicedTangle (swapAt revGrid)

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {α : Type w} {β : Type w'}

/-- Letters moved to the right. -/
abbrev shift (k : ℕ) (v : List (ℕ × Bool)) : List (ℕ × Bool) :=
  v.map (Prod.map (k + ·) _root_.id)

theorem shift_add (j k : ℕ) (v : List (ℕ × Bool)) : shift (j + k) v = shift j (shift k v) := by
  simp [shift, List.map_map, Function.comp_def, Prod.map, add_assoc]

theorem shift_zero (v : List (ℕ × Bool)) : shift 0 v = v := by
  induction v <;> simp_all [shift, Prod.map]

theorem top_shift_one (x : α) : ∀ (L : List α) (v : List (ℕ × Bool)),
    top (x :: L) (shift 1 v) = x :: top L v
  | _, [] => rfl
  | L, (i, o) :: v => by
    show top (swapAt (x :: L) (1 + i)) (shift 1 v) = _
    rw [Nat.add_comm 1 i]
    exact top_shift_one x (swapAt L i) v

theorem top_shift (l : List α) : ∀ (L : List α) (v : List (ℕ × Bool)),
    top (l ++ L) (shift l.length v) = l ++ top L v := by
  induction l with
  | nil => simp [shift_zero]
  | cons x l ih =>
    intro L v
    rw [List.length_cons, Nat.add_comm, shift_add, List.cons_append, top_shift_one, ih]
    rfl

theorem top_append_right : ∀ (m r : List α) (v : List (ℕ × Bool)),
    (∀ y ∈ v, y.1 + 1 < m.length) → top (m ++ r) v = top m v ++ r
  | _, _, [], _ => rfl
  | m, r, (i, o) :: v, h => by
    show top (swapAt (m ++ r) i) v = top (swapAt m i) v ++ r
    rw [SlicedTangle.swapAt_append_right m r (h _ List.mem_cons_self),
      top_append_right (swapAt m i) r v
        (by simpa using fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- The product of a block. -/
abbrev blockObj (g : β → C) (B : α → List β) (a : α) : C := tensorList g (B a)

/-- The line of all blocks is the line of their products. -/
def blockIso (g : β → C) (B : α → List β) :
    ∀ L : List α, tensorList g (L.flatMap B) ≅ tensorList (blockObj g B) L
  | [] => Iso.refl _
  | a :: L => tensorListAppendIso g (B a) (L.flatMap B) ≪≫
      whiskerLeftIso (tensorList g (B a)) (blockIso g B L)

variable [BraidedCategory C]

/-- Letters beside a further first strand act beside it. -/
theorem act_shift_one (f : α → C) (x : α) : ∀ (L : List α) (v : List (ℕ × Bool)),
    act f (x :: L) (shift 1 v) ≫ eqToHom (congrArg (tensorList f) (top_shift_one x L v)) =
      f x ◁ act f L v
  | L, [] => (Category.id_comp _).trans (whiskerLeft_id _ _).symm
  | L, (i, o) :: v => by
    have key : ∀ j (hj : j = i + 1) (e : top (x :: L) ((j, o) :: shift 1 v) =
        x :: top (swapAt L i) v),
        (cross f (x :: L) j o ≫ act f (swapAt (x :: L) j) (shift 1 v)) ≫
            eqToHom (congrArg (tensorList f) e) =
          f x ◁ (cross f L i o ≫ act f (swapAt L i) v) := by
      intro j hj e
      subst hj
      rw [Category.assoc, whiskerLeft_comp, ← act_shift_one f x (swapAt L i) v]
      rfl
    exact key _ (Nat.add_comm 1 i) (top_shift_one x L ((i, o) :: v))

/-- A crossing among the first strands of a line acts beside the others. -/
theorem cross_append_right (f : α → C) : ∀ (m r : List α) (i : ℕ) (o : Bool) (h : i + 1 < m.length),
    cross f (m ++ r) i o ≫
        eqToHom (congrArg (tensorList f) (SlicedTangle.swapAt_append_right m r h)) ≫
        (tensorListAppendIso f (swapAt m i) r).hom =
      (tensorListAppendIso f m r).hom ≫ cross f m i o ▷ tensorList f r
  | [], _, _, _, h => absurd h (by simp)
  | [_], _, 0, _, h => absurd h (by simp)
  | a :: b :: m, r, 0, o, h => by
    have key : ∀ {A B M R MR : C} (n : A ⊗ B ⟶ B ⊗ A) (e : MR ≅ M ⊗ R),
        ((α_ A B MR).inv ≫ n ▷ MR ≫ (α_ B A MR).hom) ≫ 𝟙 _ ≫
            (whiskerLeftIso B (whiskerLeftIso A e ≪≫ (α_ A M R).symm) ≪≫
              (α_ B (A ⊗ M) R).symm).hom =
          (whiskerLeftIso A (whiskerLeftIso B e ≪≫ (α_ B M R).symm) ≪≫
              (α_ A (B ⊗ M) R).symm).hom ≫
            ((α_ A B M).inv ≫ n ▷ M ≫ (α_ B A M).hom) ▷ R := by
      intro A B M R MR n e
      simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.id_comp, Category.assoc,
        comp_whiskerRight, whiskerLeft_comp, tensor_whiskerLeft_symm]
      calc
        _ = 𝟙 _ ⊗≫ (n ▷ MR ≫ (B ⊗ A) ◁ e.hom) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    exact key _ _
  | a :: m, r, i + 1, o, h => by
    have h' : i + 1 < m.length := by simpa using h
    have ih := cross_append_right f m r i o h'
    have key : ∀ {L₀ L₁ : List α} (e : L₁ = L₀) (g : tensorList f (m ++ r) ⟶ tensorList f L₁)
        {R : C} (e₀ : tensorList f L₀ ≅ tensorList f (swapAt m i) ⊗ R)
        (e' : tensorList f (m ++ r) ≅ tensorList f m ⊗ R)
        (g' : tensorList f m ⟶ tensorList f (swapAt m i)),
        g ≫ eqToHom (congrArg (tensorList f) e) ≫ e₀.hom = e'.hom ≫ g' ▷ R →
        f a ◁ g ≫ eqToHom (congrArg (fun L => f a ⊗ tensorList f L) e) ≫
            (whiskerLeftIso (f a) e₀ ≪≫ (α_ _ _ _).symm).hom =
          (whiskerLeftIso (f a) e' ≪≫ (α_ _ _ _).symm).hom ≫ (f a ◁ g') ▷ R := by
      intro L₀ L₁ e g R e₀ e' g' hg
      subst e
      simp only [eqToHom_refl, Category.id_comp] at hg ⊢
      simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
      rw [← whiskerLeft_comp_assoc, hg, whiskerLeft_comp]
      simp
    exact key (SlicedTangle.swapAt_append_right m r h') _ _ _ _ ih

/-- Letters among the first strands of a line act beside the others. -/
theorem act_append_right (f : α → C) : ∀ (m r : List α) (v : List (ℕ × Bool))
    (h : ∀ y ∈ v, y.1 + 1 < m.length),
    act f (m ++ r) v ≫ eqToHom (congrArg (tensorList f) (top_append_right m r v h)) ≫
        (tensorListAppendIso f (top m v) r).hom =
      (tensorListAppendIso f m r).hom ≫ act f m v ▷ tensorList f r
  | m, r, [], _ => by simp [act, top]
  | m, r, (i, o) :: v, h => by
    have h₁ : i + 1 < m.length := h _ List.mem_cons_self
    have h₂ : ∀ y ∈ v, y.1 + 1 < (swapAt m i).length := by
      simpa using fun y hy => h y (List.mem_cons_of_mem _ hy)
    have c := cross_append_right f m r i o h₁
    have ih := act_append_right f (swapAt m i) r v h₂
    have key : ∀ {S : List α} (e : S = swapAt m i ++ r)
        (g : tensorList f (m ++ r) ⟶ tensorList f S) (e' : top S v = top (swapAt m i) v ++ r),
        g ≫ eqToHom (congrArg (tensorList f) e) ≫ (tensorListAppendIso f (swapAt m i) r).hom =
          (tensorListAppendIso f m r).hom ≫ cross f m i o ▷ tensorList f r →
        (g ≫ act f S v) ≫ eqToHom (congrArg (tensorList f) e') ≫
            (tensorListAppendIso f (top (swapAt m i) v) r).hom =
          (tensorListAppendIso f m r).hom ≫
            (cross f m i o ≫ act f (swapAt m i) v) ▷ tensorList f r := by
      intro S e g e' hg
      subst e
      rw [eqToHom_refl, Category.id_comp] at hg
      rw [Category.assoc, ih, ← Category.assoc, hg, Category.assoc, comp_whiskerRight]
    exact key (SlicedTangle.swapAt_append_right m r h₁) _ (top_append_right m r ((i, o) :: v) h) c

variable (g : β → C) (B : α → List β)

/-- **Letters inside two neighbouring blocks act at the two places of the blocks.** -/
theorem act_blockPair : ∀ (l r : List α) (a b : α) (v : List (ℕ × Bool))
    (_ : ∀ y ∈ v, y.1 + 1 < (B a ++ B b).length) (e : top (B a ++ B b) v = B b ++ B a)
    (m : blockObj g B a ⊗ blockObj g B b ⟶ blockObj g B b ⊗ blockObj g B a),
    act g (B a ++ B b) v ≫ eqToHom (congrArg (tensorList g) e) ≫
        (tensorListAppendIso g (B b) (B a)).hom = (tensorListAppendIso g (B a) (B b)).hom ≫ m →
    ∀ (e' : top ((l ++ a :: b :: r).flatMap B) (shift (l.flatMap B).length v) =
      (l ++ b :: a :: r).flatMap B),
    act g ((l ++ a :: b :: r).flatMap B) (shift (l.flatMap B).length v) ≫
        eqToHom (congrArg (tensorList g) e') ≫ (blockIso g B (l ++ b :: a :: r)).hom =
      (blockIso g B (l ++ a :: b :: r)).hom ≫ insertPair (blockObj g B) l r m
  | [], r, a, b, v, hv, e, m, hm, e' => by
    have hw : act g (B a ++ B b ++ r.flatMap B) v ≫
        eqToHom (congrArg (tensorList g) ((top_append_right _ _ v hv).trans
          (congrArg (· ++ r.flatMap B) e))) =
        (tensorListAppendIso g (B a ++ B b) (r.flatMap B)).hom ≫
          ((tensorListAppendIso g (B a) (B b)).hom ≫ m ≫
            (tensorListAppendIso g (B b) (B a)).inv) ▷ tensorList g (r.flatMap B) ≫
          (tensorListAppendIso g (B b ++ B a) (r.flatMap B)).inv := by
      have h := act_append_right g (B a ++ B b) (r.flatMap B) v hv
      have key : ∀ {S : List β} (eS : S = B b ++ B a)
          (x : tensorList g (B a ++ B b ++ r.flatMap B) ⟶ tensorList g (S ++ r.flatMap B))
          (y : tensorList g (B a ++ B b) ⟶ tensorList g S),
          x ≫ (tensorListAppendIso g S (r.flatMap B)).hom =
            (tensorListAppendIso g (B a ++ B b) (r.flatMap B)).hom ≫ y ▷ _ →
          y ≫ eqToHom (congrArg (tensorList g) eS) ≫ (tensorListAppendIso g (B b) (B a)).hom =
            (tensorListAppendIso g (B a) (B b)).hom ≫ m →
          x ≫ eqToHom (congrArg (fun S => tensorList g (S ++ r.flatMap B)) eS) =
            (tensorListAppendIso g (B a ++ B b) (r.flatMap B)).hom ≫
              ((tensorListAppendIso g (B a) (B b)).hom ≫ m ≫
                (tensorListAppendIso g (B b) (B a)).inv) ▷ tensorList g (r.flatMap B) ≫
              (tensorListAppendIso g (B b ++ B a) (r.flatMap B)).inv := by
        intro S eS x y hx hy
        subst eS
        rw [eqToHom_refl, Category.id_comp] at hy
        rw [← reassoc_of% hy, Iso.hom_inv_id, Category.comp_id, ← reassoc_of% hx]
        simp
      have h' := key e (act g (B a ++ B b ++ r.flatMap B) v ≫
        eqToHom (congrArg (tensorList g) (top_append_right _ _ v hv))) _ (by simpa using h) hm
      simpa using h'
    have hs : ([] ++ a :: b :: r).flatMap B = B a ++ B b ++ r.flatMap B := by simp
    have hs' : ([] ++ b :: a :: r).flatMap B = B b ++ B a ++ r.flatMap B := by simp
    have hact : ∀ {S S' : List β} (eS : S = B a ++ B b ++ r.flatMap B)
        (eS' : S' = B b ++ B a ++ r.flatMap B) (v' : List (ℕ × Bool)) (_ : v' = v)
        (e' : top S v' = S'),
        act g S v' ≫ eqToHom (congrArg (tensorList g) e') =
          eqToHom (congrArg (tensorList g) eS) ≫
            (act g (B a ++ B b ++ r.flatMap B) v ≫
              eqToHom (congrArg (tensorList g) ((top_append_right _ _ v hv).trans
                (congrArg (· ++ r.flatMap B) e)))) ≫
            eqToHom (congrArg (tensorList g) eS'.symm) := by
      intro S S' eS eS' v' hv' e'
      subst eS eS' hv'
      simp
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((hact hs hs' _ (shift_zero v) e').trans (congrArg (fun z => _ ≫ z ≫ _) hw)))).trans ?_
    have hA := tensorListAppendIso_assoc g (B a) (B b) (r.flatMap B)
    have hB := tensorListAppendIso_assoc g (B b) (B a) (r.flatMap B)
    have key : ∀ {X Y X' Y' Z Z' Q Q' : C} (S T R R' : C) (A : Z ≅ S ⊗ X) (A' : Z' ≅ T ⊗ Y)
        (P : X ≅ T ⊗ R) (P' : Y ≅ S ⊗ R) (U : X' ≅ S ⊗ T) (U' : Y' ≅ T ⊗ S) (W : Q ≅ X' ⊗ R)
        (W' : Q' ≅ Y' ⊗ R) (h : Q ⟶ Z) (h' : Q' ⟶ Z') (i : Z ⟶ Q) (n : S ⊗ T ⟶ T ⊗ S)
        (φ : R ⟶ R'),
        i ≫ h = 𝟙 Z → W.hom ≫ U.hom ▷ R = h ≫ A.hom ≫ S ◁ P.hom ≫ (α_ S T R).inv →
        W'.hom ≫ U'.hom ▷ R = h' ≫ A'.hom ≫ T ◁ P'.hom ≫ (α_ T S R).inv →
        (i ≫ (W.hom ≫ (U.hom ≫ n ≫ U'.inv) ▷ R ≫ W'.inv) ≫ h') ≫ A'.hom ≫
            T ◁ (P'.hom ≫ S ◁ φ) =
          (A.hom ≫ S ◁ (P.hom ≫ T ◁ φ)) ≫ (α_ S T R').inv ≫ n ▷ R' ≫ (α_ T S R').hom := by
      intro X Y X' Y' Z Z' Q Q' S T R R' A A' P P' U U' W W' h h' i n φ hi hh hh'
      have h₂ : W'.inv ≫ h' = U'.hom ▷ R ≫ (α_ T S R).hom ≫ T ◁ P'.inv ≫ A'.inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc W'.hom, hh']
        simp
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      rw [reassoc_of% hh, reassoc_of% hi, reassoc_of% h₂]
      simp only [inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_naturality_right]
    refine key (blockObj g B a) (blockObj g B b) _ _ (tensorListAppendIso g (B a) _)
      (tensorListAppendIso g (B b) _) (tensorListAppendIso g (B b) _)
      (tensorListAppendIso g (B a) _) (tensorListAppendIso g (B a) (B b))
      (tensorListAppendIso g (B b) (B a)) (tensorListAppendIso g (B a ++ B b) _)
      (tensorListAppendIso g (B b ++ B a) _)
      (eqToHom (congrArg (tensorList g) (List.append_assoc _ _ _)))
      (eqToHom (congrArg (tensorList g) (List.append_assoc _ _ _)))
      (eqToHom (congrArg (tensorList g) (List.append_assoc _ _ _).symm)) m (blockIso g B r).hom
      (by simp) hA hB
  | c :: l, r, a, b, v, hv, e, m, hm, e' => by
    have e₁ : top ((l ++ a :: b :: r).flatMap B) (shift (l.flatMap B).length v) =
        (l ++ b :: a :: r).flatMap B := by
      have h := e'
      simp only [List.cons_append, List.flatMap_cons, List.length_append] at h
      rw [shift_add, top_shift] at h
      exact List.append_cancel_left h
    have ih := act_blockPair l r a b v hv e m hm e₁
    have hpad : ∀ (p : List β) (L L' : List β) (w : List (ℕ × Bool)) (hL : top L w = L')
        (hp : top (p ++ L) (shift p.length w) = p ++ L'),
        act g (p ++ L) (shift p.length w) ≫ eqToHom (congrArg (tensorList g) hp) ≫
            (tensorListAppendIso g p L').hom =
          (tensorListAppendIso g p L).hom ≫
            tensorList g p ◁ (act g L w ≫ eqToHom (congrArg (tensorList g) hL)) := by
      intro p
      induction p with
      | nil =>
        intro L L' w hL hp
        have : ∀ w' (_ : w' = w) (hp : top L w' = L'),
            act g L w' ≫ eqToHom (congrArg (tensorList g) hp) =
              act g L w ≫ eqToHom (congrArg (tensorList g) hL) := by
          intro w' hw hp'
          subst hw
          rfl
        rw [← Category.assoc]
        refine (congrArg (· ≫ _) (this _ (shift_zero w) hp)).trans ?_
        show _ ≫ (λ_ _).inv = (λ_ _).inv ≫ 𝟙_ C ◁ _
        exact leftUnitor_inv_naturality _
      | cons x p ihp =>
        intro L L' w hL hp
        have hp' : top (p ++ L) (shift p.length w) = p ++ L' := by rw [top_shift, hL]
        have h := act_shift_one g x (p ++ L) (shift p.length w)
        have key : ∀ w' (_ : w' = shift 1 (shift p.length w)) (hp : top (x :: (p ++ L)) w' =
            x :: (p ++ L')),
            act g (x :: (p ++ L)) w' ≫ eqToHom (congrArg (tensorList g) hp) =
              g x ◁ (act g (p ++ L) (shift p.length w) ≫
                eqToHom (congrArg (tensorList g) hp')) := by
          intro w' hw' hp''
          subst hw'
          have step : ∀ {S T : List β} (eS : S = T) {X : C} (u : X ⟶ tensorList g (x :: S))
              (n : X ⟶ g x ⊗ tensorList g S), u = n →
              u ≫ eqToHom (congrArg (fun S => tensorList g (x :: S)) eS) =
                n ≫ g x ◁ eqToHom (congrArg (tensorList g) eS) := by
            intro S T eS X u n hn
            subst eS
            subst hn
            simp only [eqToHom_refl, whiskerLeft_id]
            rfl
          have h2 := step ((top_shift p L w).trans (congrArg (p ++ ·) hL)) _ _ h
          rw [whiskerLeft_comp]
          refine Eq.trans ?_ h2
          exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))).symm
        rw [← Category.assoc]
        refine (congrArg (· ≫ _) (key _ (by rw [← shift_add, Nat.add_comm]; rfl) hp)).trans ?_
        have ihp' := ihp L L' w hL hp'
        rw [← Category.assoc] at ihp'
        have k2 : ∀ {A P' Q P₀ Q₀ P₁ : C} (q : P' ⟶ Q) (i : P' ≅ P₁ ⊗ P₀) (j : Q ≅ P₁ ⊗ Q₀)
            (n : P₀ ⟶ Q₀), q ≫ j.hom = i.hom ≫ P₁ ◁ n →
            A ◁ q ≫ (whiskerLeftIso A j ≪≫ (α_ A P₁ Q₀).symm).hom =
              (whiskerLeftIso A i ≪≫ (α_ A P₁ P₀).symm).hom ≫ (A ⊗ P₁) ◁ n := by
          intro A P' Q P₀ Q₀ P₁ q i j n hq
          simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
          rw [← whiskerLeft_comp_assoc, hq, whiskerLeft_comp]
          simp
        exact k2 _ _ _ _ ihp'
    have hh : top (B c ++ (l ++ a :: b :: r).flatMap B)
        (shift (B c).length (shift (l.flatMap B).length v)) = B c ++ (l ++ b :: a :: r).flatMap B :=
      by rw [top_shift, e₁]
    have p := hpad (B c) _ _ _ e₁ hh
    have key : ∀ w' (_ : w' = shift (B c).length (shift (l.flatMap B).length v))
        (hp : top (B c ++ (l ++ a :: b :: r).flatMap B) w' = B c ++ (l ++ b :: a :: r).flatMap B),
        act g (B c ++ (l ++ a :: b :: r).flatMap B) w' ≫ eqToHom (congrArg (tensorList g) hp) ≫
            (tensorListAppendIso g (B c) _).hom ≫ tensorList g (B c) ◁ (blockIso g B _).hom =
          ((tensorListAppendIso g (B c) _).hom ≫ tensorList g (B c) ◁ (blockIso g B _).hom) ≫
            blockObj g B c ◁ insertPair (blockObj g B) l r m := by
      intro w' hw hp
      subst hw
      rw [reassoc_of% p, Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, Category.assoc,
        ih]
    exact key _ (by rw [← shift_add]; simp) e'

end Canon.BraidLine
