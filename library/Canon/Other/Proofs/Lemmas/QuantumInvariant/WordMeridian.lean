import Canon.Other.Proofs.Lemmas.Braid.BlockCable
import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace
import Canon.Other.Proofs.Lemmas.Category.Strand
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ADOEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationBraiding
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RenormalizedInvariant

/-!
# Meridians of a line of coloured strands inside a word

A further first strand coloured `x` may run round a block of last strands of a line and back. The
word that it describes is erased when that strand is, and closing up the strand turns its action
into the encircling of the block by `x`, beside identities on the other strands.

## Main definitions

* `Canon.BraidWord.shiftUp`: a word on the strands after a further first one.
* `Canon.SlicedTangle.WordActs`: a word acts by a morphism.
* `Canon.SlicedTangle.IsMeridian`: closing up the first strand of an erasable pure word.

## Main results

* `Canon.SlicedTangle.IsMeridian.encircle`, `Canon.SlicedTangle.IsMeridian.cons`
* `Canon.SlicedTangle.leftPartialTrace_skip`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

namespace BraidWord

open BraidGroup CableFormula

variable {n : ℕ}

/-- A word on the strands after a further first one. -/
def shiftUp (w : BraidWord (n + 1)) : BraidWord (n + 2) :=
  w.map (Prod.map Fin.succ _root_.id)

theorem coloursAbove_cons_succ {α : Type*} (a : α) (c : Fin (n + 1) → α) (p : Fin n) :
    coloursAbove (Fin.cons a c : Fin (n + 2) → α) p.succ = Fin.cons a (coloursAbove c p) := by
  rw [coloursAbove_succ, Fin.cons_zero, Fin.tail_cons]

theorem coloursAbove_cons_zero {α : Type*} (a b : α) (c : Fin n → α) :
    coloursAbove (Fin.cons a (Fin.cons b c) : Fin (n + 2) → α) 0 = Fin.cons b (Fin.cons a c) := by
  rw [coloursAbove_zero, Fin.cons_one, Fin.cons_zero, Fin.cons_zero, Fin.tail_cons, Fin.tail_cons]

theorem topColours_append' {α : Type*} : ∀ (u v : BraidWord (n + 1)) (c : Fin (n + 1) → α),
    topColours c (u ++ v : BraidWord (n + 1)) = topColours (topColours c u) v
  | [], _, _ => rfl
  | l :: u, v, c => topColours_append' u v (coloursAbove c l.1)

/-- Shifting keeps the colours of the further strand. -/
theorem topColours_shiftUp {α : Type*} (a : α) : ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → α),
    topColours (Fin.cons a c : Fin (n + 2) → α) (shiftUp w) = Fin.cons a (topColours c w)
  | [], _ => rfl
  | l :: w, c => by
    show topColours (coloursAbove (Fin.cons a c : Fin (n + 2) → α) l.1.succ) (shiftUp w) = _
    rw [coloursAbove_cons_succ]
    exact topColours_shiftUp a w _

theorem blockLetters_append_topColours : ∀ (u v : BraidWord (n + 1)) (s : Fin (n + 1) → ℕ),
    blockLetters (u ++ v : BraidWord (n + 1)) s =
      blockLetters u s ++ blockLetters v (topColours s u)
  | [], _, _ => rfl
  | l :: u, v, s => by
    rw [List.cons_append, blockLetters_cons, blockLetters_cons, List.append_assoc]
    exact congrArg (_ ++ ·) (blockLetters_append_topColours u v _)

theorem blockStart_cons_succ (k : ℕ) (s : Fin (n + 1) → ℕ) (p : Fin (n + 1)) :
    blockStart (Fin.cons k s : Fin (n + 2) → ℕ) p.succ = k + blockStart s p := by
  have h : Finset.Iio p.succ = insert 0 ((Finset.Iio p).map (Fin.succEmb _)) := by
    ext q
    induction q using Fin.cases with
    | zero => simp
    | succ q => simp
  rw [blockStart, blockStart, h, Finset.sum_insert (by simp), Finset.sum_map]
  simp

/-- The letter of a crossing of the first two strands. -/
def firstLetter (n : ℕ) (o : Bool) : Fin (n + 2 - 1) × Bool := ((0 : Fin (n + 1)), o)

/-- The first strand crosses the second, goes on as in the word, and crosses back. -/
def passWord (w : BraidWord (n + 1)) (o : Bool) : BraidWord (n + 2) :=
  firstLetter n true :: (shiftUp w ++ [firstLetter n o])

/-- The block cable of a shifted word is shifted by the size of the first block. -/
theorem blockLetters_shiftUp (k : ℕ) : ∀ (w : BraidWord (n + 1)) (s : Fin (n + 1) → ℕ),
    blockLetters (shiftUp w) (Fin.cons k s) =
      (blockLetters w s).map (Prod.map (k + ·) _root_.id)
  | [], _ => rfl
  | l :: w, s => by
    show blockLetters ((l.1.succ, l.2) :: shiftUp w : BraidWord (n + 2)) _ = _
    rw [blockLetters_cons, blockLetters_cons, List.map_append]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · have hl : left (n := n + 2) l.1.succ = (left (n := n + 1) l.1).succ := Fin.ext rfl
      have hr : right (n := n + 2) l.1.succ = (right (n := n + 1) l.1).succ := Fin.ext rfl
      simp [blockGrid, hl, hr, blockStart_cons_succ, Function.comp_def, add_assoc]
    · exact (congrArg (blockLetters (shiftUp w)) (coloursAbove_cons_succ k s l.1)).trans
        (blockLetters_shiftUp k w _)

/-- A block without parallels is crossed without crossings. -/
theorem blockGrid_eq_nil (s : Fin n → ℕ) (a : Fin (n - 1) × Bool)
    (h : s (left a.1) = 0 ∨ s (right a.1) = 0) : blockGrid s a = [] := by
  have e : ∀ a, gridLetters a 0 = [] := fun a => by
    induction a with
    | zero => rfl
    | succ a ih => simp [gridLetters, ih, rowLetters]
  rcases h with h | h <;> simp [blockGrid, h, e, gridLetters]

end BraidWord

namespace SlicedTangle

open BraidWord

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C]

/-- The object of a line of upward strands. -/
abbrev lineObj {m : ℕ} (c : Fin m → C) : C := endsObject (_root_.id : C → C) (upEnds c)

/-- The word takes the colours `c` to `d` and acts by `f`. -/
def WordActs {n : ℕ} (c d : Fin (n + 1) → C) (w : BraidWord (n + 1))
    (f : lineObj c ⟶ lineObj d) : Prop :=
  ∃ h : IsPath (upEnds c) (wordSlices (Coupon := CouponColour C) c w) (upEnds d),
    evalPath (_root_.id : C → C) RenormalizedInvariant.couponColour _ h = f

omit [BraidedCategory C] [RibbonCategory C] in
theorem wordSlices_append {n : ℕ} : ∀ (u v : BraidWord (n + 1)) (c : Fin (n + 1) → C),
    wordSlices (Coupon := CouponColour C) c (u ++ v : BraidWord (n + 1)) =
      wordSlices c u ++ wordSlices (topColours c u) v
  | [], _, _ => rfl
  | l :: u, v, c => congrArg (_ :: ·) (wordSlices_append u v (coloursAbove c l.1))

/-- Actions compose. -/
theorem WordActs.comp {n : ℕ} {c d e : Fin (n + 1) → C} {u v : BraidWord (n + 1)}
    {f : lineObj c ⟶ lineObj d} {g : lineObj d ⟶ lineObj e} (hu : topColours c u = d)
    (hf : WordActs c d u f) (hg : WordActs d e v g) :
    WordActs c e (u ++ v : BraidWord (n + 1)) (f ≫ g) := by
  subst hu
  obtain ⟨pu, rfl⟩ := hf
  obtain ⟨pv, rfl⟩ := hg
  refine ⟨(wordSlices_append u v c).symm ▸ pu.append pv, ?_⟩
  have := evalPath_append (_root_.id : C → C) RenormalizedInvariant.couponColour pu pv
    (pu.append pv)
  refine Eq.trans ?_ this
  congr 1
  exact wordSlices_append u v c

omit [BraidedCategory C] [RibbonCategory C] in
theorem letterSlice_succ {n : ℕ} (a : C) (c : Fin (n + 1) → C) (l : Fin n × Bool) :
    letterSlice (Coupon := CouponColour C) (Fin.cons a c : Fin (n + 2) → C) (l.1.succ, l.2) =
      Slice.whisker (letterSlice c l) [(a, true)] [] := by
  simp [letterSlice, Slice.whisker, upEnds]

omit [BraidedCategory C] [RibbonCategory C] in
theorem wordSlices_shiftUp {n : ℕ} (a : C) : ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → C),
    wordSlices (Coupon := CouponColour C) (Fin.cons a c : Fin (n + 2) → C) (shiftUp w) =
      (wordSlices c w).map (Slice.whisker · [(a, true)] [])
  | [], _ => rfl
  | l :: w, c => by
    refine congrArg₂ List.cons (letterSlice_succ a c l) ?_
    exact (congrArg (wordSlices · (shiftUp w)) (coloursAbove_cons_succ a c l.1)).trans
      (wordSlices_shiftUp a w _)

/-- A shifted word acts beside an identity. -/
theorem WordActs.shiftUp {n : ℕ} {c d : Fin (n + 1) → C} {w : BraidWord (n + 1)}
    {f : lineObj c ⟶ lineObj d} (a : C) (hf : WordActs c d w f) :
    WordActs (Fin.cons a c) (Fin.cons a d) (BraidWord.shiftUp w) (a ◁ f) := by
  obtain ⟨p, rfl⟩ := hf
  have h' := p.whisker [(a, true)] []
  simp only [List.append_nil] at h'
  refine ⟨(wordSlices_shiftUp a w c).symm ▸ h', ?_⟩
  have e := eval_whiskerLeft (_root_.id : C → C) RenormalizedInvariant.couponColour [(a, true)]
    (⟨_, p⟩ : SlicedTangle C (CouponColour C) _ _)
  rw [padLeft_singleton] at e
  refine Eq.trans ?_ e
  exact eq_of_heq (evalPath_heq (_root_.id : C → C) RenormalizedInvariant.couponColour rfl rfl
    (wordSlices_shiftUp a w c) _ _)

/-- A crossing of the first two strands acts by the braiding or its inverse. -/
theorem wordActs_crossing {n : ℕ} (a b : C) (c : Fin n → C) (o : Bool) :
    WordActs (Fin.cons a (Fin.cons b c) : Fin (n + 2) → C) (Fin.cons b (Fin.cons a c))
      [firstLetter n o] ((α_ a b (lineObj c)).inv ≫ overUnder a b o ▷ lineObj c ≫
        (α_ b a (lineObj c)).hom) := by
  have e : wordSlices (Coupon := CouponColour C) (Fin.cons a (Fin.cons b c) : Fin (n + 2) → C)
      [firstLetter n o] = ((ofGenerator (.crossing (a, true) (b, true) o) :
        SlicedTangle C (CouponColour C) _ _).whiskerRight (upEnds c)).slices := by
    simp [wordSlices, firstLetter, letterSlice, upEnds, ofGenerator,
      SlicedTangle.whiskerRight, Slice.whisker]
  refine ⟨e.symm ▸ ((ofGenerator (.crossing (a, true) (b, true) o) :
    SlicedTangle C (CouponColour C) _ _).whiskerRight (upEnds c)).isPath, ?_⟩
  refine Eq.trans ?_
    (eval_crossing_whiskerRight (_root_.id : C → C) RenormalizedInvariant.couponColour (a, true)
      (b, true) o
      (upEnds c))
  exact eq_of_heq (evalPath_heq (_root_.id : C → C) RenormalizedInvariant.couponColour rfl rfl e
    _ _)

/-- The first strand crosses the second, runs round the later ones as `h`, and crosses back. -/
def passBy (x a : C) {S : C} (h : x ⊗ S ⟶ x ⊗ S) (o : Bool) : x ⊗ a ⊗ S ⟶ x ⊗ a ⊗ S :=
  (α_ x a S).inv ≫ (β_ x a).hom ▷ S ≫ (α_ a x S).hom ≫ a ◁ h ≫ (α_ a x S).inv ≫
    overUnder a x o ▷ S ≫ (α_ x a S).hom

omit [RightRigidCategory C] [RibbonCategory C] in
/-- Crossing back with the same sign goes round the second strand too. -/
theorem passBy_doubleBraiding (x a S : C) :
    passBy x a ((β_ x S).hom ≫ (β_ S x).hom) true =
      (β_ x (a ⊗ S)).hom ≫ (β_ (a ⊗ S) x).hom := by
  rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom]
  simp [passBy, overUnder]

/-- Closing up the double braiding on the left is encircling. -/
theorem leftPartialTrace_doubleBraiding (x S : C) :
    leftPartialTrace x ((β_ x S).hom ≫ (β_ S x).hom) =
      rightPartialTrace x ((β_ S x).hom ≫ (β_ x S).hom) := by
  rw [leftPartialTrace_eq_rightPartialTrace]; simp

/-- Closing up a strand that skips the second one leaves that one alone. -/
theorem leftPartialTrace_skip (x a : C) {S : C} (h : x ⊗ S ⟶ x ⊗ S) :
    leftPartialTrace x (passBy x a h false) = a ◁ leftPartialTrace x h := by
  rw [leftPartialTrace_eq_rightPartialTrace, leftPartialTrace_eq_rightPartialTrace,
    ← rightPartialTrace_whiskerLeft, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_right_inv]
  simp [passBy, overUnder]

/-- The morphism is got by closing up the first strand, coloured `x`, of a pure word that is
erased with that strand. -/
def IsMeridian (x : C) {m : ℕ} (c : Fin m → C) (g : lineObj c ⟶ lineObj c) : Prop :=
  ∃ (w : BraidWord (m + 1)) (h : x ⊗ lineObj c ⟶ x ⊗ lineObj c),
    WordActs (Fin.cons x c) (Fin.cons x c) w h ∧ leftPartialTrace x h = g ∧
      (∀ {α : Type} (d : Fin (m + 1) → α), topColours d w = d) ∧
      (∀ d : Fin (m + 1) → C, topColours d w = d) ∧
      ∀ s : Fin m → ℕ, blockLetters w (Fin.cons 0 s) = []

/-- The action of a word passed by the second strand. -/
theorem wordActs_passBy {m : ℕ} (x a : C) (c : Fin m → C) {w : BraidWord (m + 1)}
    {h : x ⊗ lineObj c ⟶ x ⊗ lineObj c} (hw : WordActs (Fin.cons x c) (Fin.cons x c) w h)
    (hp : ∀ d : Fin (m + 1) → C, topColours d w = d) (o : Bool) :
    WordActs (Fin.cons x (Fin.cons a c) : Fin (m + 2) → C) (Fin.cons x (Fin.cons a c))
      (passWord w o)
      (passBy x a h o) := by
  have h₁ := wordActs_crossing x a c true
  have h₂ := hw.shiftUp a
  have h₃ := wordActs_crossing a x c o
  have := WordActs.comp (u := [firstLetter m true]) (coloursAbove_cons_zero x a c) h₁
    (WordActs.comp (by rw [topColours_shiftUp, hp]) h₂ h₃)
  have e : passBy x a h o = ((α_ x a (lineObj c)).inv ≫ overUnder x a true ▷ lineObj c ≫
      (α_ a x (lineObj c)).hom) ≫ a ◁ h ≫ ((α_ a x (lineObj c)).inv ≫
        overUnder a x o ▷ lineObj c ≫ (α_ x a (lineObj c)).hom) := by
    simp [passBy, overUnder]
  exact (congrArg (WordActs _ _ (passWord w o)) e).mpr this

theorem topColours_passBy {α : Type*} {m : ℕ} {w : BraidWord (m + 1)}
    (hp : ∀ d : Fin (m + 1) → α, topColours d w = d) (o : Bool) (d : Fin (m + 2) → α) :
    topColours d (passWord w o) = d := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b, ∃ c : Fin m → α, d = Fin.cons a (Fin.cons b c) :=
    ⟨_, _, _, (Fin.cons_self_tail d).symm.trans
      (congrArg (Fin.cons _) (Fin.cons_self_tail _).symm)⟩
  rw [passWord, firstLetter, firstLetter, topColours_cons, coloursAbove_cons_zero,
    topColours_append', topColours_shiftUp, hp]
  exact coloursAbove_cons_zero b a c

theorem blockLetters_passBy {m : ℕ} {w : BraidWord (m + 1)}
    (hp : ∀ d : Fin (m + 1) → ℕ, topColours d w = d)
    (he : ∀ s : Fin m → ℕ, blockLetters w (Fin.cons 0 s) = []) (o : Bool) (k : ℕ) (s : Fin m → ℕ) :
    blockLetters (passWord w o)
      (Fin.cons 0 (Fin.cons k s)) = [] := by
  have e : ((Fin.cons 0 (Fin.cons k s) : Fin (m + 2) → ℕ) ∘
      Equiv.swap (BraidGroup.left (0 : Fin (m + 1))) (BraidGroup.right (0 : Fin (m + 1)))) =
        Fin.cons k (Fin.cons 0 s) :=
    coloursAbove_cons_zero 0 k s
  rw [passWord, firstLetter, firstLetter, blockLetters_cons, e, blockLetters_append_topColours,
    blockLetters_shiftUp, he,
    topColours_shiftUp, hp, blockLetters_cons, blockGrid_eq_nil _ _ (Or.inl rfl),
    blockGrid_eq_nil _ _ (Or.inr rfl)]
  rfl

/-- A meridian beside one more strand on its left is a meridian. -/
theorem IsMeridian.cons {x : C} {m : ℕ} {c : Fin m → C} {g : lineObj c ⟶ lineObj c}
    (hg : IsMeridian x c g) (a : C) :
    IsMeridian x (Fin.cons a c : Fin (m + 1) → C) (a ◁ g) := by
  obtain ⟨w, h, hw, rfl, hp, hp', he⟩ := hg
  refine ⟨_, passBy x a h false, wordActs_passBy x a c hw hp' false, leftPartialTrace_skip x a h,
    fun d => topColours_passBy hp false d, fun d => topColours_passBy hp' false d, fun s => ?_⟩
  obtain ⟨k, s, rfl⟩ : ∃ k, ∃ t : Fin m → ℕ, s = Fin.cons k t :=
    ⟨_, _, (Fin.cons_self_tail s).symm⟩
  exact blockLetters_passBy hp he false k s

/-- The word that takes the first strand round all the others and back. -/
theorem exists_wordActs_doubleBraiding (x : C) : ∀ {m : ℕ} (c : Fin m → C),
    ∃ w : BraidWord (m + 1),
      WordActs (Fin.cons x c) (Fin.cons x c) w ((β_ x (lineObj c)).hom ≫ (β_ (lineObj c) x).hom) ∧
      (∀ {α : Type} (d : Fin (m + 1) → α), topColours d w = d) ∧
      (∀ d : Fin (m + 1) → C, topColours d w = d) ∧
      ∀ s : Fin m → ℕ, blockLetters w (Fin.cons 0 s) = []
  | 0, c => by
    refine ⟨[], ⟨rfl, ?_⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    show eqToHom _ = _
    refine (eqToHom_refl _ _).trans ?_
    show 𝟙 (x ⊗ 𝟙_ C) = (β_ x (𝟙_ C)).hom ≫ (β_ (𝟙_ C) x).hom
    simp [braiding_tensorUnit_right, braiding_tensorUnit_left]
  | m + 1, c => by
    obtain ⟨a, c, rfl⟩ : ∃ a, ∃ d : Fin m → C, c = Fin.cons a d :=
      ⟨_, _, (Fin.cons_self_tail c).symm⟩
    obtain ⟨w, hw, hp, hp', he⟩ := exists_wordActs_doubleBraiding x c
    refine ⟨_, passBy_doubleBraiding x a (lineObj c) ▸ wordActs_passBy x a c hw hp' true,
      fun d => topColours_passBy hp true d, fun d => topColours_passBy hp' true d, fun s => ?_⟩
    obtain ⟨k, s, rfl⟩ : ∃ k, ∃ t : Fin m → ℕ, s = Fin.cons k t :=
      ⟨_, _, (Fin.cons_self_tail s).symm⟩
    exact blockLetters_passBy hp he true k s

/-- Encircling a whole line is a meridian. -/
theorem IsMeridian.encircle (x : C) {m : ℕ} (c : Fin m → C) :
    IsMeridian x c (rightPartialTrace x ((β_ (lineObj c) x).hom ≫ (β_ x (lineObj c)).hom)) := by
  obtain ⟨w, hw, hp, hp', he⟩ := exists_wordActs_doubleBraiding x c
  exact ⟨w, _, hw, leftPartialTrace_doubleBraiding x _, hp, hp', he⟩

end SlicedTangle

end Canon

end
