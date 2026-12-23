import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidLine.Blocks
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ClosedWord
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationFunctor

/-!
# The cable of a word acts as the word of the products

Read on lines of blocks of directed ends, a word with the grids of the blocks in place of its
letters acts as the word on the products of the blocks.

## Main definitions

* `Canon.BraidLine.blockWord`: the letters with grids in place of the letters of a word.

## Main results

* `Canon.BraidLine.act_grid`: the grid of two blocks is their crossing.
* `Canon.BraidLine.act_blockWord`: **the cable is the word of the products**.
-/

open CategoryTheory MonoidalCategory

namespace Canon.BraidLine

open SlicedTangle (swapAt revGrid natSlices natEnds)

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {α : Type w'}

/-- The line split at a place of a letter. -/
theorem exists_split : ∀ (L : List α) (i : ℕ), i + 1 < L.length →
    ∃ l a b r, L = l ++ a :: b :: r ∧ l.length = i
  | [], _, h => absurd h (by simp)
  | [_], 0, h => absurd h (by simp)
  | a :: b :: r, 0, _ => ⟨[], a, b, r, rfl, rfl⟩
  | c :: L, i + 1, h => by
    obtain ⟨l, a, b, r, rfl, rfl⟩ := exists_split L i (by simpa using h)
    exact ⟨c :: l, a, b, r, rfl, rfl⟩

theorem swapAt_split : ∀ (l r : List α) (a b : α),
    swapAt (l ++ a :: b :: r) l.length = l ++ b :: a :: r
  | [], _, _, _ => rfl
  | c :: l, r, a, b => congrArg (c :: ·) (swapAt_split l r a b)

variable [BraidedCategory C]

/-- A crossing at a split place is the inserted braiding. -/
theorem cross_split (f : α → C) : ∀ (l r : List α) (a b : α) (o : Bool),
    cross f (l ++ a :: b :: r) l.length o ≫
        eqToHom (congrArg (tensorList f) (swapAt_split l r a b)) =
      insertPair f l r (overUnder (f a) (f b) o)
  | [], r, a, b, o => Category.comp_id _
  | c :: l, r, a, b, o => by
    have key : ∀ {X S T : C} (eS : S = T) (x : X ⟶ S) (y : X ⟶ T), x ≫ eqToHom eS = y →
        f c ◁ x ≫ eqToHom (congrArg (f c ⊗ ·) eS) = f c ◁ y := by
      intro X S T eS x y h
      subst eS
      simp only [eqToHom_refl, Category.comp_id] at h ⊢
      rw [h]
    exact key _ _ _ (cross_split f l r a b o)

/-- The letters of a word with the grids of the blocks in place of its letters. -/
def blockWord {β : Type*} (B : α → List β) : List α → List (ℕ × Bool) → List (ℕ × Bool)
  | _, [] => []
  | L, (i, o) :: v =>
    shift ((L.take i).flatMap B).length
      ((revGrid ((L.map fun a => (B a).length).getD (i + 1) 0)
        ((L.map fun a => (B a).length).getD i 0)).map (·, o)) ++ blockWord B (swapAt L i) v

variable [RightRigidCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)

/-- The slices of letters on a line evaluate to their action. -/
theorem evalPath_natSlices : ∀ (L : List (TangleEnd κ)) (v : List (ℕ × Bool)),
    (∀ y ∈ v, y.1 + 1 < L.length) →
    ∃ e : top L v = natEnds L v, ∀ hp : SlicedTangle.IsPath L
        (natSlices (Coupon := SlicedTangle.NoCoupon κ) L v) (natEnds L v),
      SlicedTangle.evalPath F (SlicedTangle.noCouponMap F) _ hp =
        act (endObject F) L v ≫ eqToHom (congrArg (tensorList (endObject F)) e)
  | L, [], _ => ⟨rfl, fun hp => (Category.id_comp _).symm⟩
  | L, (i, o) :: v, h => by
    obtain ⟨l, a, b, r, rfl, rfl⟩ := exists_split L i (h _ List.mem_cons_self)
    have hdrop : (l ++ a :: b :: r).drop l.length = a :: b :: r := List.drop_left
    have htake : (l ++ a :: b :: r).take l.length = l := List.take_left
    have hn : natEnds (l ++ a :: b :: r) ((l.length, o) :: v) = natEnds (l ++ b :: a :: r) v := by
      simp [natEnds, hdrop, htake]
    have hs : natSlices (Coupon := SlicedTangle.NoCoupon κ) (l ++ a :: b :: r)
        ((l.length, o) :: v) =
          SlicedTangle.crossingAt (l ++ a :: b :: r) l.length o ++
            natSlices (l ++ b :: a :: r) v := by
      have h₀ := SlicedTangle.crossingAt_append_left (Coupon := SlicedTangle.NoCoupon κ) l
        (a :: b :: r) 0 o
      rw [Nat.add_zero] at h₀
      simp [natSlices, hdrop, htake, h₀, SlicedTangle.crossingAt, SlicedTangle.Slice.whisker]
    have hsw := swapAt_split l r a b
    obtain ⟨e, ih⟩ := evalPath_natSlices (l ++ b :: a :: r) v
      (by simpa using fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨(congrArg (top · v) hsw).trans (e.trans hn.symm), fun hp => ?_⟩
    have hc := SlicedTangle.isPath_crossingAt (Coupon := SlicedTangle.NoCoupon κ)
      (l ++ a :: b :: r) l.length o
    have hp₂ : SlicedTangle.IsPath (swapAt (l ++ a :: b :: r) l.length)
        (natSlices (Coupon := SlicedTangle.NoCoupon κ) (l ++ b :: a :: r) v)
        (natEnds (l ++ a :: b :: r) ((l.length, o) :: v)) := by
      obtain ⟨m, h₁, h₂⟩ := SlicedTangle.isPath_append_iff.1 (hs ▸ hp)
      rwa [← SlicedTangle.IsPath.tgt_unique h₁ hc]
    refine (SlicedTangle.evalPath_heq_eq F _ hs.symm (hc.append hp₂)).trans ?_
    rw [SlicedTangle.evalPath_append F _ hc hp₂, evalPath_crossingAt]
    have key : ∀ {S T : List (TangleEnd κ)} (eS : S = l ++ b :: a :: r)
        (eT : T = natEnds (l ++ b :: a :: r) v)
        (hq : SlicedTangle.IsPath S (natSlices (l ++ b :: a :: r) v) T) (e' : top S v = T),
        SlicedTangle.evalPath F (SlicedTangle.noCouponMap F) _ hq =
          act (endObject F) S v ≫ eqToHom (congrArg (tensorList (endObject F)) e') := by
      intro S T eS eT hq e'
      subst eS eT
      exact ih hq
    rw [key hsw hn hp₂ ((congrArg (top · v) hsw).trans (e.trans hn.symm))]
    exact (Category.assoc _ _ _).symm

/-- **The grid of two lines acts as their crossing.** -/
theorem act_grid (o : Bool) (s t : List (TangleEnd κ)) :
    ∃ e : top (s ++ t) ((revGrid t.length s.length).map (·, o)) = t ++ s,
      act (endObject F) (s ++ t) ((revGrid t.length s.length).map (·, o)) ≫
          eqToHom (congrArg (tensorList (endObject F)) e) ≫
            (tensorListAppendIso (endObject F) t s).hom =
        (tensorListAppendIso (endObject F) s t).hom ≫
          overUnder (endsObject F s) (endsObject F t) o := by
  obtain ⟨giso, gend⟩ := SlicedTangle.wordIsotopic_revGrid (Coupon := SlicedTangle.NoCoupon κ) o s t
  obtain ⟨e, he⟩ := evalPath_natSlices F (s ++ t) ((revGrid t.length s.length).map (·, o)) (by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    have := SlicedTangle.add_two_le_of_mem_revGrid hi
    rw [List.length_append]
    simp only
    omega)
  refine ⟨e.trans gend, ?_⟩
  obtain ⟨hp, hq, heq⟩ := giso
  have hev : SlicedTangle.evalPath F (SlicedTangle.noCouponMap F) _ hp =
      SlicedTangle.evalPath F (SlicedTangle.noCouponMap F) _ hq :=
    SlicedTangle.eval_eq_of_equivalent (SlicedTangle.respectsCouponMoves F _) heq
  have hb := SlicedTangle.eval_crossingDiagram F (SlicedTangle.noCouponMap F) o s t
  have key : ∀ {T : List (TangleEnd κ)} (eT : T = t ++ s)
      (hp' : SlicedTangle.IsPath (s ++ t)
        (natSlices (s ++ t) ((revGrid t.length s.length).map (·, o))) T)
      (x : tensorList (endObject F) (s ++ t) ⟶ tensorList (endObject F) T),
      SlicedTangle.evalPath F (SlicedTangle.noCouponMap F) _ hp' = x →
      x ≫ eqToHom (congrArg (tensorList (endObject F)) eT) =
        SlicedTangle.evalPath F (SlicedTangle.noCouponMap F) _ hp := by
    intro T eT hp' x hx
    subst eT
    rw [← hx, eqToHom_refl, Category.comp_id]
  have h := key gend (gend.symm ▸ hp) _ (he _)
  rw [Category.assoc, eqToHom_trans] at h
  rw [← Category.assoc, h, hev]
  refine (congrArg (· ≫ _) hb).trans ?_
  simp

variable (B : α → List (TangleEnd κ))

/-- **The cable of a word is the word of the products of the blocks.** -/
theorem act_blockWord : ∀ (L : List α) (v : List (ℕ × Bool)), (∀ y ∈ v, y.1 + 1 < L.length) →
    ∃ e : top (L.flatMap B) (blockWord B L v) = (top L v).flatMap B,
      act (endObject F) (L.flatMap B) (blockWord B L v) ≫
          eqToHom (congrArg (tensorList (endObject F)) e) ≫
            (blockIso (endObject F) B (top L v)).hom =
        (blockIso (endObject F) B L).hom ≫ act (blockObj (endObject F) B) L v
  | L, [], _ => ⟨rfl, by simp [blockWord, act, top]⟩
  | L, (i, o) :: v, h => by
    obtain ⟨l, a, b, r, rfl, rfl⟩ := exists_split L i (h _ List.mem_cons_self)
    set g := (revGrid (B b).length (B a).length).map (·, o) with hg
    have hgv : ∀ y ∈ g, y.1 + 1 < (B a ++ B b).length := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      have := SlicedTangle.add_two_le_of_mem_revGrid hj
      rw [List.length_append]
      simp only
      omega
    have hw : blockWord B (l ++ a :: b :: r) ((l.length, o) :: v) =
        shift (l.flatMap B).length g ++ blockWord B (swapAt (l ++ a :: b :: r) l.length) v := by
      simp [blockWord, hg]
    obtain ⟨eg, heg⟩ := act_grid F o (B a) (B b)
    have egp : top ((l ++ a :: b :: r).flatMap B) (shift (l.flatMap B).length g) =
        (l ++ b :: a :: r).flatMap B := by
      rw [List.flatMap_append, top_shift, List.flatMap_append, List.flatMap_cons,
        List.flatMap_cons, ← List.append_assoc, top_append_right _ _ _ hgv, eg]
      simp
    have hpair := act_blockPair (endObject F) B l r a b g hgv eg _ heg egp
    have hsw := swapAt_split l r a b
    obtain ⟨e, ih⟩ := act_blockWord (l ++ b :: a :: r) v
      (by simpa using fun y hy => h y (List.mem_cons_of_mem _ hy))
    have key : ∀ {S : List α} (eS : S = l ++ b :: a :: r) (w : List (ℕ × Bool))
        (_ : w = shift (l.flatMap B).length g ++ blockWord B S v)
        (e' : top ((l ++ a :: b :: r).flatMap B) w = (top S v).flatMap B),
        act (endObject F) ((l ++ a :: b :: r).flatMap B) w ≫
            eqToHom (congrArg (tensorList (endObject F)) e') ≫
              (blockIso (endObject F) B (top S v)).hom =
          (blockIso (endObject F) B (l ++ a :: b :: r)).hom ≫
            (insertPair (blockObj (endObject F) B) l r
              (overUnder (tensorList (endObject F) (B a)) (tensorList (endObject F) (B b)) o) ≫
              eqToHom (congrArg (tensorList (blockObj (endObject F) B)) eS.symm) ≫
                act (blockObj (endObject F) B) S v) := by
      intro S eS w hw e'
      subst eS hw
      rw [eqToHom_refl, Category.id_comp, ← reassoc_of% hpair, ← ih, act_append, Category.assoc,
        Category.assoc, eqToHom_trans_assoc]
      refine congrArg (_ ≫ ·) ?_
      have step : ∀ {T T' : List (TangleEnd κ)} (eT : T = (l ++ b :: a :: r).flatMap B)
          (e₂ : top T (blockWord B (l ++ b :: a :: r) v) = T'),
          act (endObject F) T (blockWord B (l ++ b :: a :: r) v) ≫
              eqToHom (congrArg (tensorList (endObject F)) e₂) =
            eqToHom (congrArg (tensorList (endObject F)) eT) ≫
              act (endObject F) ((l ++ b :: a :: r).flatMap B) _ ≫
              eqToHom (congrArg (tensorList (endObject F))
                ((congrArg (top · _) eT.symm).trans e₂)) := by
        intro T T' eT e₂
        subst eT
        simp
      rw [← Category.assoc, step egp ((congrArg (top · _) egp).trans e)]
      simp
    have e' : top ((l ++ a :: b :: r).flatMap B)
          (blockWord B (l ++ a :: b :: r) ((l.length, o) :: v)) =
        (top (swapAt (l ++ a :: b :: r) l.length) v).flatMap B := by
      rw [hw, top_append, egp, hsw]
      exact e
    refine ⟨e', (key hsw _ hw e').trans (congrArg (_ ≫ ·) ?_)⟩
    show _ = cross (blockObj (endObject F) B) _ l.length o ≫ act _ (swapAt _ _) v
    rw [← cross_split (blockObj (endObject F) B) l r a b o, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end Canon.BraidLine
