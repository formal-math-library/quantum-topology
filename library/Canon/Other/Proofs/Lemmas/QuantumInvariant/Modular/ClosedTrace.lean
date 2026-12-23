import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidLine.Cable
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SlideTrace

/-!
# Traces of closed words

The scalar trace of a word on a line, closed up, is unchanged when the word is rotated or the line
relabelled; on a line of blocks, one pair of blocks crossed by given letters and the others by
their grids, it is the trace of the word on the products with the one morphism inserted.

## Main definitions

* `Canon.BraidLine.closedTrace`: the scalar trace of a closed word.

## Main results

* `Canon.BraidLine.closedTrace_map`, `Canon.BraidLine.closedTrace_rotate`
* `Canon.BraidLine.closedTrace_cable`
-/

open CategoryTheory MonoidalCategory

namespace Canon.BraidLine

open SlicedTangle (swapAt)

universe w v u w' w''

variable {α : Type w'} {β : Type w''}

theorem swapAt_map (e : α → β) : ∀ (L : List α) (i : ℕ), swapAt (L.map e) i = (swapAt L i).map e
  | [], i => by cases i <;> rfl
  | [_], 0 => rfl
  | _ :: _ :: _, 0 => rfl
  | a :: L, i + 1 => congrArg (e a :: ·) (swapAt_map e L i)

theorem top_map (e : α → β) : ∀ (L : List α) (v : List (ℕ × Bool)),
    top (L.map e) v = (top L v).map e
  | _, [] => rfl
  | L, x :: v => by rw [top, top, swapAt_map, top_map e (swapAt L x.1) v]

theorem blockWord_append (B : α → List β) : ∀ (L : List α) (u v : List (ℕ × Bool)),
    blockWord B L (u ++ v) = blockWord B L u ++ blockWord B (top L u) v
  | _, [], _ => rfl
  | L, (i, o) :: u, v => by
    rw [List.cons_append, blockWord, blockWord_append B (swapAt L i) u v, blockWord,
      List.append_assoc]
    rfl

theorem blockWord_map {γ : Type*} (B : β → List γ) (e : α → β) : ∀ (L : List α)
    (v : List (ℕ × Bool)), blockWord B (L.map e) v = blockWord (fun a => B (e a)) L v
  | _, [] => rfl
  | L, (i, o) :: v => by
    rw [blockWord, blockWord, swapAt_map, blockWord_map B e (swapAt L i) v,
      ← List.map_take, List.flatMap_map, List.map_map]
    rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem tensorList_map (f : β → C) (e : α → β) : ∀ L : List α,
    tensorList f (L.map e) = tensorList (fun a => f (e a)) L
  | [] => rfl
  | a :: L => congrArg (f (e a) ⊗ ·) (tensorList_map f e L)

variable [BraidedCategory C]

theorem cross_map (f : β → C) (e : α → β) : ∀ (L : List α) (i : ℕ) (o : Bool),
    cross f (L.map e) i o ≫ eqToHom ((congrArg (tensorList f) (swapAt_map e L i)).trans
        (tensorList_map f e (swapAt L i))) =
      eqToHom (tensorList_map f e L) ≫ cross (fun a => f (e a)) L i o
  | [], i, o => by cases i <;> exact (Category.id_comp _).trans (Category.comp_id _).symm
  | [a], 0, o => (Category.id_comp _).trans (Category.comp_id _).symm
  | a :: b :: L, 0, o => by
    have key : ∀ {R R' : C} (h : R = R') (A B : C) (n : A ⊗ B ⟶ B ⊗ A),
        ((α_ A B R).inv ≫ n ▷ R ≫ (α_ B A R).hom) ≫ eqToHom (congrArg (B ⊗ A ⊗ ·) h) =
          eqToHom (congrArg (A ⊗ B ⊗ ·) h) ≫ (α_ A B R').inv ≫ n ▷ R' ≫ (α_ B A R').hom := by
      intro R R' h A B n
      subst h
      simp
    exact key (tensorList_map f e L) _ _ _
  | a :: L, i + 1, o => by
    have key : ∀ {R S T R' : C} (A : C) (h₁ : R = R') (h₂ : S = T) (x : R ⟶ S) (y : R' ⟶ T),
        x ≫ eqToHom h₂ = eqToHom h₁ ≫ y →
        A ◁ x ≫ eqToHom (congrArg (A ⊗ ·) h₂) = eqToHom (congrArg (A ⊗ ·) h₁) ≫ A ◁ y := by
      intro R S T R' A h₁ h₂ x y h
      subst h₁ h₂
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h ⊢
      rw [h]
    exact key _ (tensorList_map f e L) _ _ _ (cross_map f e L i o)

theorem act_map (f : β → C) (e : α → β) : ∀ (L : List α) (v : List (ℕ × Bool)),
    act f (L.map e) v ≫
        eqToHom ((congrArg (tensorList f) (top_map e L v)).trans (tensorList_map f e (top L v))) =
      eqToHom (tensorList_map f e L) ≫ act (fun a => f (e a)) L v
  | L, [] => by simp [act, top]
  | L, (i, o) :: v => by
    have key : ∀ {S : List β} (hS : S = (swapAt L i).map e)
        (x : tensorList f (L.map e) ⟶ tensorList f S)
        (h : tensorList f (top S v) = tensorList (fun a => f (e a)) (top (swapAt L i) v)),
        x ≫ eqToHom ((congrArg (tensorList f) hS).trans (tensorList_map f e _)) =
          eqToHom (tensorList_map f e L) ≫ cross (fun a => f (e a)) L i o →
        (x ≫ act f S v) ≫ eqToHom h = eqToHom (tensorList_map f e L) ≫
          cross (fun a => f (e a)) L i o ≫ act (fun a => f (e a)) (swapAt L i) v := by
      intro S hS x h hx
      subst hS
      rw [Category.assoc, act_map f e (swapAt L i) v, ← Category.assoc, hx, Category.assoc]
    exact key (swapAt_map e L i) _ _ (cross_map f e L i o)

variable [RightRigidCategory C] [RibbonCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

open StateSum

variable (k) in
/-- The scalar trace of a word on a line, closed up. -/
noncomputable def closedTrace (f : α → C) {L : List α} {v : List (ℕ × Bool)}
    (h : top L v = L) : k :=
  traceScalar k _ (act f L v ≫ eqToHom (congrArg (tensorList f) h))

theorem closedTrace_congr {f f' : α → C} {L L' : List α} {v v' : List (ℕ × Bool)}
    (ef : f = f') (eL : L = L') (ev : v = v') (h : top L v = L) (h' : top L' v' = L') :
    closedTrace k f h = closedTrace k f' h' := by
  subst ef eL ev
  rfl

/-- Relabelling the line does not change the trace. -/
theorem closedTrace_map (f : β → C) (e : α → β) {L : List α} {v : List (ℕ × Bool)}
    (h : top L v = L) (h' : top (L.map e) v = L.map e) :
    closedTrace k f h' = closedTrace k (fun a => f (e a)) h := by
  have key : ∀ {X Y Z : C} (p : X = Y) (a : X ⟶ Z) (hZ : Z = X) (b : Y ⟶ Y),
      a ≫ eqToHom (hZ.trans p) = eqToHom p ≫ b →
      traceScalar k X (a ≫ eqToHom hZ) = traceScalar k Y b := by
    intro X Y Z p a hZ b hab
    subst p hZ
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hab ⊢
    rw [hab]
  refine key (tensorList_map f e L) _ _ _ ?_
  rw [← Category.assoc, ← act_map f e L v, Category.assoc, eqToHom_trans]

/-- The trace of a closed word does not see where the word begins. -/
theorem closedTrace_rotate (f : α → C) {L : List α} {u v : List (ℕ × Bool)}
    (h : top L (u ++ v) = L) (h' : top (top L u) (v ++ u) = top L u) :
    closedTrace k f h = closedTrace k f h' := by
  have e : top (top L u) v = L := (top_append L u v).symm.trans h
  have step : ∀ {T : List α} (eT : T = L) (e' : top T u = top L u),
      act f T u ≫ eqToHom (congrArg (tensorList f) e') =
        eqToHom (congrArg (tensorList f) eT) ≫ act f L u := by
    intro T eT e'
    subst eT
    simp
  rw [closedTrace, closedTrace, act_append, act_append]
  simp only [Category.assoc, eqToHom_trans]
  rw [traceScalar_comp_comm, step e (congrArg (top · u) e), Category.assoc]

/-- A first letter at a place inserts its crossing. -/
theorem closedTrace_cons (f : α → C) {l r : List α} {a b : α} {o : Bool} {v : List (ℕ × Bool)}
    (h : top (l ++ a :: b :: r) ((l.length, o) :: v) = l ++ a :: b :: r)
    (htop : top (l ++ b :: a :: r) v = l ++ a :: b :: r) :
    closedTrace k f h = insertedTrace k f htop (overUnder (f a) (f b) o) := by
  rw [insertedTrace_apply, ← cross_split f l r a b o, closedTrace]
  refine congrArg (traceScalar k _) ?_
  have key : ∀ {S : List α} (eS : S = l ++ b :: a :: r) (e : top S v = l ++ a :: b :: r)
      (x : tensorList f (l ++ a :: b :: r) ⟶ tensorList f S),
      (x ≫ act f S v) ≫ eqToHom (congrArg (tensorList f) e) =
        (x ≫ eqToHom (congrArg (tensorList f) eS)) ≫ act f (l ++ b :: a :: r) v ≫
          eqToHom (congrArg (tensorList f) htop) := by
    intro S eS e x
    subst eS
    simp
  exact key (swapAt_split l r a b) h _

/-- Isomorphic colours give the same trace. -/
theorem insertedTrace_of_iso {f g : α → C} (φ : ∀ x, g x ≅ f x) {l r : List α} {a b : α}
    {v : List (ℕ × Bool)} (hv : ∀ y ∈ v, y.1 + 1 < (l ++ b :: a :: r).length)
    (htop : top (l ++ b :: a :: r) v = l ++ a :: b :: r)
    {m : g a ⊗ g b ⟶ g b ⊗ g a} {m' : f a ⊗ f b ⟶ f b ⊗ f a}
    (hm : m ≫ ((φ b).hom ⊗ₘ (φ a).hom) = ((φ a).hom ⊗ₘ (φ b).hom) ≫ m') :
    insertedTrace k g htop m = insertedTrace k f htop m' := by
  have hins := lineMap_comp_insertPair_comp l r m (fun _ x => (φ x).inv) (fun _ x => (φ x).hom)
    fun _ c _ _ _ => (φ c).inv_hom_id
  rw [show ((φ a).inv ⊗ₘ (φ b).inv) ≫ m ≫ ((φ b).hom ⊗ₘ (φ a).hom) = m' by
    rw [hm, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id,
      Category.id_comp]] at hins
  rw [insertedTrace_apply, insertedTrace_apply, ← hins, Category.assoc, Category.assoc,
    reassoc_of% lineMap_act (f := g) (g := f) (l ++ b :: a :: r) v hv (fun _ x => (φ x).hom),
    show ((fun (_ : ℕ) x => (φ x).hom) ∘ (posPerm v).symm) = fun _ x => (φ x).hom from rfl,
    ← lineMap_eqToHom htop, traceScalar_comp_comm (lineMap _ fun _ x => (φ x).inv)]
  simp only [Category.assoc, lineMap_comp, Iso.hom_inv_id, lineMap_id, Category.comp_id]

variable {κ : Type*} (F : κ → C) (B : α → List (TangleEnd κ))

omit [Preadditive C] [MonoidalPreadditive C] in
include F in
/-- The labels above the cable of a word are the blocks of those above the word. -/
theorem top_blockWord {L : List α} {v : List (ℕ × Bool)} (hv : ∀ y ∈ v, y.1 + 1 < L.length) :
    top (L.flatMap B) (blockWord B L v) = (top L v).flatMap B :=
  (act_blockWord F B L v hv).1

/-- **A cable with given letters between two blocks is the word with one morphism inserted.** -/
theorem closedTrace_cable {l r : List α} {a b : α} {v : List (ℕ × Bool)}
    (hv : ∀ y ∈ v, y.1 + 1 < (l ++ b :: a :: r).length)
    (htop : top (l ++ b :: a :: r) v = l ++ a :: b :: r)
    {pw : List (ℕ × Bool)} (hpw : ∀ y ∈ pw, y.1 + 1 < (B a ++ B b).length)
    (e : top (B a ++ B b) pw = B b ++ B a)
    {m : blockObj (endObject F) B a ⊗ blockObj (endObject F) B b ⟶
      blockObj (endObject F) B b ⊗ blockObj (endObject F) B a}
    (hm : act (endObject F) (B a ++ B b) pw ≫ eqToHom (congrArg (tensorList (endObject F)) e) ≫
        (tensorListAppendIso (endObject F) (B b) (B a)).hom =
      (tensorListAppendIso (endObject F) (B a) (B b)).hom ≫ m)
    (h : top ((l ++ a :: b :: r).flatMap B)
        (shift (l.flatMap B).length pw ++ blockWord B (l ++ b :: a :: r) v) =
      (l ++ a :: b :: r).flatMap B) :
    closedTrace k (endObject F) h = insertedTrace k (blockObj (endObject F) B) htop m := by
  have e₁ : top ((l ++ a :: b :: r).flatMap B) (shift (l.flatMap B).length pw) =
      (l ++ b :: a :: r).flatMap B := by
    rw [List.flatMap_append, top_shift, List.flatMap_append, List.flatMap_cons,
      List.flatMap_cons, ← List.append_assoc, top_append_right _ _ _ hpw, e]
    simp
  have hpair := act_blockPair (endObject F) B l r a b pw hpw e m hm e₁
  obtain ⟨e₂, hrest⟩ := act_blockWord F B (l ++ b :: a :: r) v hv
  set I := blockIso (endObject F) B (l ++ a :: b :: r) with hI
  have hcomm : (act (endObject F) ((l ++ a :: b :: r).flatMap B) _ ≫
      eqToHom (congrArg (tensorList (endObject F)) h)) ≫ I.hom =
      I.hom ≫ insertPair (blockObj (endObject F) B) l r m ≫
        act (blockObj (endObject F) B) (l ++ b :: a :: r) v ≫
        eqToHom (congrArg (tensorList (blockObj (endObject F) B)) htop) := by
    have key : ∀ {S : List α} (eS : top (l ++ b :: a :: r) v = S)
        (h' : top ((l ++ a :: b :: r).flatMap B)
          (shift (l.flatMap B).length pw ++ blockWord B (l ++ b :: a :: r) v) = S.flatMap B),
        (act (endObject F) ((l ++ a :: b :: r).flatMap B) _ ≫
            eqToHom (congrArg (tensorList (endObject F)) h')) ≫
            (blockIso (endObject F) B S).hom =
          (blockIso (endObject F) B (l ++ a :: b :: r)).hom ≫
            insertPair (blockObj (endObject F) B) l r m ≫
            act (blockObj (endObject F) B) (l ++ b :: a :: r) v ≫
            eqToHom (congrArg (tensorList (blockObj (endObject F) B)) eS) := by
      intro S eS h'
      subst eS
      rw [eqToHom_refl, Category.comp_id, act_append, ← reassoc_of% hpair, ← hrest]
      have step : ∀ {T T' : List (TangleEnd κ)} (eT : T = (l ++ b :: a :: r).flatMap B)
          (e' : top T (blockWord B (l ++ b :: a :: r) v) = T'),
          act (endObject F) T (blockWord B (l ++ b :: a :: r) v) ≫
              eqToHom (congrArg (tensorList (endObject F)) e') =
            eqToHom (congrArg (tensorList (endObject F)) eT) ≫
              act (endObject F) ((l ++ b :: a :: r).flatMap B) _ ≫
              eqToHom (congrArg (tensorList (endObject F))
                ((congrArg (top · _) eT.symm).trans e')) := by
        intro T T' eT e'
        subst eT
        simp
      simp only [Category.assoc]
      rw [eqToHom_trans_assoc, ← Category.assoc (act (endObject F) (top _ _) _),
        step e₁ ((congrArg (top · _) e₁).trans e₂)]
      simp
    exact key htop h
  rw [closedTrace, insertedTrace_apply, ← Category.comp_id (_ ≫ eqToHom _), ← I.hom_inv_id,
    ← Category.assoc, hcomm, Category.assoc, traceScalar_comp_comm I.hom]
  simp

end Canon.BraidLine
