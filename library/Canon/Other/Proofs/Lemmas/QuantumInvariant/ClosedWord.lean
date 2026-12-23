import Canon.Other.Proofs.Lemmas.Braid.BlockCable
import Canon.Other.Proofs.Lemmas.Knot.Tangle.RoundClosureCode
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidLine.Basic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CircleEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationPadding
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationTurn

/-!
# Closed braid words evaluate to traces

A braid word closed up on its right evaluates in a ribbon category to the trace of its action on
the line of the colours.

## Main results

* `Canon.BraidLine.evalPath_wordSlices`: the slices of a word evaluate to its action.
* `Canon.BraidLine.eval_closeUp_cutClosure`: the closed word evaluates to the trace.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.BraidLine

open SlicedTangle BraidWord CableFormula
open RibbonCategory (twistedPairing twistedPairing_naturality leftEvaluation)

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

/-- A crossing among the ends of a line evaluates to the crossing at its place. -/
theorem evalPath_crossingAt : ∀ (s : List (TangleEnd κ)) (i : ℕ) (o : Bool),
    evalPath F G (crossingAt s i o) (isPath_crossingAt s i o) = cross (endObject F) s i o
  | [], i, o => by cases i <;> rfl
  | [_], 0, o => rfl
  | a :: b :: r, 0, o => by
    have hc : crossingMap F a b o = overUnder (endObject F a) (endObject F b) o := by
      cases o <;> rfl
    show 𝟙 _ ≫ padEnds F [] r (Generator.eval F G (.crossing a b o)) ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id, padEnds_crossing, hc]
    rfl
  | a :: r, i + 1, o => by
    let d : SlicedTangle κ Coupon r (swapAt r i) := ⟨_, isPath_crossingAt r i o⟩
    have h := (eval_whiskerLeft F G [a] d).trans ((padLeft_singleton F a _).trans
      (congrArg (endObject F a ◁ ·) (evalPath_crossingAt r i o)))
    cases r <;> exact h

/-- A slice of a letter is the crossing at its place. -/
theorem crossingAt_upEnds {n : ℕ} (c : Fin (n + 1) → κ) (l : Fin n × Bool) :
    crossingAt (Coupon := Coupon) (upEnds c) l.1 l.2 = [letterSlice c l] ∧
      swapAt (upEnds c) l.1 = upEnds (coloursAbove c l.1) := by
  have hsrc := src_letterSlice (Coupon := Coupon) c l
  have htgt := tgt_letterSlice (Coupon := Coupon) c l
  simp only [letterSlice, Slice.src, Generator.src, Slice.tgt, Generator.tgt, List.cons_append,
    List.nil_append] at hsrc htgt
  have hlen : ((upEnds c).take l.1).length = (l.1 : ℕ) := by simp [upEnds_eq_ofFn]; omega
  have e₁ := crossingAt_append_left (Coupon := Coupon) ((upEnds c).take l.1)
    ((c l.1.castSucc, true) :: (c l.1.succ, true) :: (upEnds c).drop (l.1 + 2)) 0 l.2
  have e₂ := swapAt_append_left ((upEnds c).take l.1)
    ((c l.1.castSucc, true) :: (c l.1.succ, true) :: (upEnds c).drop (l.1 + 2)) 0
  simp only [hlen, Nat.add_zero, hsrc] at e₁ e₂
  refine ⟨e₁.trans ?_, e₂.trans htgt⟩
  simp [crossingAt, Slice.whisker, letterSlice]

/-- The labels above the letters of a word are the colours above it. -/
theorem top_natLetters {n : ℕ} : ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ),
    top (upEnds c) (natLetters w) = upEnds (topColours c w)
  | [], _ => rfl
  | l :: w, c => by
    show top (swapAt (upEnds c) l.1) (natLetters w) = _
    rw [(crossingAt_upEnds (Coupon := NoCoupon κ) c l).2, top_natLetters w]
    rfl

/-- The slices of a word evaluate to its action. -/
theorem evalPath_wordSlices {n : ℕ} : ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ),
    evalPath F G (wordSlices c w) (isPath_wordSlices c w) =
      act (endObject F) (upEnds c) (natLetters w) ≫
        eqToHom (congrArg (endsObject F) (top_natLetters w c))
  | [], _ => (Category.id_comp _).symm
  | l :: w, c => by
    obtain ⟨hslice, hswap⟩ := crossingAt_upEnds (Coupon := Coupon) c l
    have hp := hslice ▸ isPath_crossingAt (Coupon := Coupon) (upEnds c) l.1 l.2
    have hp' : IsPath (upEnds c) [letterSlice (Coupon := Coupon) c l]
        (upEnds (coloursAbove c l.1)) := hswap ▸ hp
    have hone : evalPath F G _ hp' = cross (endObject F) (upEnds c) l.1 l.2 ≫
        eqToHom (congrArg (endsObject F) hswap) := by
      rw [← evalPath_crossingAt F G (upEnds c) l.1 l.2]
      have key : ∀ {w w' : List (Slice κ Coupon)} {t t' : List (TangleEnd κ)} (hw : w = w')
          (ht : t = t') (h : IsPath (upEnds c) w t) (h' : IsPath (upEnds c) w' t'),
          evalPath F G w' h' = evalPath F G w h ≫ eqToHom (congrArg (endsObject F) ht) := by
        intro w w' t t' hw ht h h'
        subst hw ht
        simp
      exact key hslice hswap _ hp'
    have htail : ∀ {s : List (TangleEnd κ)} (e : s = upEnds (coloursAbove c l.1)),
        act (endObject F) s (natLetters w) ≫ eqToHom (congrArg (endsObject F)
          ((congrArg (top · (natLetters w)) e).trans (top_natLetters w _))) =
        eqToHom (congrArg (endsObject F) e) ≫ evalPath F G (wordSlices (coloursAbove c l.1) w)
          (isPath_wordSlices _ w) := by
      intro s e
      subst e
      rw [evalPath_wordSlices w]
      simp
    refine (evalPath_append F G hp' (isPath_wordSlices (coloursAbove c l.1) w)
      (hp'.append (isPath_wordSlices (coloursAbove c l.1) w))).trans ?_
    rw [hone, Category.assoc, ← htail hswap]
    exact (Category.assoc _ _ _).symm

/-- Closing up with any pairing and its twisted partner is the trace. -/
theorem catTrace_of_pairing {S S' : C} (f : S ⟶ S) (η' : 𝟙_ C ⟶ S ⊗ S') (ε' : S' ⊗ S ⟶ 𝟙_ C)
    (zig : η' ▷ S ≫ (α_ _ _ _).hom ≫ S ◁ ε' = (λ_ S).hom ≫ (ρ_ S).inv) :
    η' ≫ f ▷ S' ≫ twistedPairing ε' = catTrace f := by
  let e : S' ⟶ Sᘁ := 𝟙 _ ⊗≫ S' ◁ η_ S Sᘁ ⊗≫ ε' ▷ Sᘁ ⊗≫ 𝟙 _
  have he : e ▷ S ≫ ε_ S Sᘁ = ε' := by
    calc
      _ = 𝟙 _ ⊗≫ S' ◁ η_ S Sᘁ ▷ S ⊗≫ (ε' ▷ (Sᘁ ⊗ S) ≫ 𝟙_ C ◁ ε_ S Sᘁ) ⊗≫ 𝟙 _ := by
        simp only [e]; monoidal
      _ = 𝟙 _ ⊗≫ S' ◁ (η_ S Sᘁ ▷ S ⊗≫ S ◁ ε_ S Sᘁ) ⊗≫ ε' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [evaluation_coevaluation'']; monoidal
  have hη : η' ≫ S ◁ e = η_ S Sᘁ := by
    calc
      _ = 𝟙 _ ⊗≫ (η' ▷ 𝟙_ C ≫ (S ⊗ S') ◁ η_ S Sᘁ) ⊗≫ S ◁ ε' ▷ Sᘁ ⊗≫ 𝟙 _ := by
        simp only [e]; monoidal
      _ = 𝟙 _ ⊗≫ η_ S Sᘁ ⊗≫ (η' ▷ S ≫ (α_ _ _ _).hom ≫ S ◁ ε') ▷ Sᘁ ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [zig]; monoidal
  have hn : twistedPairing ε' = S ◁ e ≫ leftEvaluation S := by
    have h := twistedPairing_naturality (𝟙 S) e (e := ε_ S Sᘁ) (e' := ε') (by simp [he])
    rw [id_whiskerRight, Category.id_comp] at h
    exact h
  rw [hn, ← whisker_exchange_assoc, reassoc_of% hη, SlicedTangle.catTrace_eq_leftEvaluation]

/-- **A word closed up on its right evaluates to the trace of its action.** -/
theorem eval_closeUp_cutClosure {n : ℕ} (c : Fin (n + 1) → κ) (w : BraidWord (n + 1))
    (h : topColours c w = c) :
    (closeUp (cutClosure (Coupon := NoCoupon κ) c w h)).eval F (noCouponMap F) =
      catTrace (act (endObject F) (upEnds c) (natLetters w) ≫
        eqToHom (congrArg (endsObject F) ((top_natLetters w c).trans (congrArg upEnds h)))) := by
  let X : DiagramCategory κ (NoCoupon κ) := ⟨upEnds c⟩
  let d₁ : SlicedTangle κ (NoCoupon κ) [] (upEnds c ++ dualEnds (upEnds c)) :=
    ⟨cupsWord (upEnds c), isPath_cupsWord (upEnds c)⟩
  let d₂ : SlicedTangle κ (NoCoupon κ) (upEnds c) (upEnds c) :=
    (tangle c w).copy rfl (congrArg upEnds h)
  let d₃ : SlicedTangle κ (NoCoupon κ) (upEnds c ++ dualEnds (upEnds c)) [] :=
    ⟨capsWord (upEnds c), isPath_capsWord (upEnds c)⟩
  have hd : (d₁.comp ((d₂.whiskerRight (dualEnds (upEnds c))).comp d₃)).slices =
      (closeUp (cutClosure (Coupon := NoCoupon κ) c w h)).slices := by
    rw [slices_closeUp_cutClosure]
    simp [d₁, d₂, d₃, tangle, SlicedTangle.comp, SlicedTangle.whiskerRight, SlicedTangle.copy,
      Slice.whisker]
  refine (evalPath_heq_eq F (noCouponMap F) hd
    (d₁.comp ((d₂.whiskerRight (dualEnds (upEnds c))).comp d₃)).isPath).trans ?_
  refine ((eval_comp _ _ _ _).trans (congrArg (_ ≫ ·) (eval_comp _ _ _ _))).trans ?_
  rw [eval_whiskerRight]
  have hf : d₂.eval F (noCouponMap F) = act (endObject F) (upEnds c) (natLetters w) ≫
      eqToHom (congrArg (endsObject F) ((top_natLetters w c).trans (congrArg upEnds h))) := by
    refine (eval_copy F (noCouponMap F) (tangle c w) rfl (congrArg upEnds h)).trans ?_
    rw [show (tangle (Coupon := NoCoupon κ) c w).eval F (noCouponMap F) = _ from
      evalPath_wordSlices F (noCouponMap F) w c]
    simp
  rw [← hf]
  show d₁.eval F (noCouponMap F) ≫ ((tensorListAppendIso (endObject F) X.ends (dualEnds X.ends)).hom
    ≫ d₂.eval F (noCouponMap F) ▷ endsObject F (dualEnds X.ends) ≫
      (tensorListAppendIso (endObject F) X.ends (dualEnds X.ends)).inv) ≫ _ = _
  rw [Category.assoc, Category.assoc, lineEvaluation_twisted F X, ← Category.assoc]
  exact catTrace_of_pairing _ (lineCoevaluation F X) (lineEvaluation F X) (line_zigzag F X)

end Canon.BraidLine
