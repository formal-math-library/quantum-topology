import Canon.Other.Proofs.Lemmas.Knot.Tangle.Curls

/-!
# Full turns of bundles of strands

A bundle turned half round is a layered word in which each strand passes all those to its right on
one side. Two half turns and one curl on each strand make a full turn. The positive one is the
twist of the bundle, the negative one its inverse, and both commute with every word.

## Main definitions

* `Canon.Skein.RibbonLevel.halfTurnWord`, `Canon.Skein.RibbonLevel.fullTurnWord`: the words.

## Main results

* `Canon.Skein.RibbonLevel.wordIsotopic_fullTurnWord_true`: the positive turn is the twist.
* `Canon.Skein.RibbonLevel.wordIsotopic_fullTurnWord_natural`: full turns are natural.
-/

open CategoryTheory MonoidalCategory

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The half turn of a bundle which ends with the ends `r`, so it begins with them reversed. A
strand from further left is on top when `o` holds. -/
def halfTurnWord (o : Bool) : List (TangleEnd κ) → List (Slice κ Coupon)
  | [] => []
  | z :: r => braidWord o r.reverse [z] ++ (halfTurnWord o r).map (Slice.whisker · [z] [])

/-- One curl of one sign on each strand of a bundle. -/
def curlsEachWord (o : Bool) : List (TangleEnd κ) → List (Slice κ Coupon)
  | [] => []
  | a :: r => (curlWord a o).map (Slice.whisker · [] r) ++
      (curlsEachWord o r).map (Slice.whisker · [a] [])

/-- The full turn of a bundle, positive when `o` holds. -/
def fullTurnWord (o : Bool) (s : List (TangleEnd κ)) : List (Slice κ Coupon) :=
  halfTurnWord o s.reverse ++ (curlsEachWord o s.reverse ++ halfTurnWord o s)

/-- A half turn leads from the reversed ends to the ends. -/
theorem isPath_halfTurnWord (o : Bool) (r : List (TangleEnd κ)) :
    IsPath (Coupon := Coupon) r.reverse (halfTurnWord o r) r := by
  induction r with
  | nil => rfl
  | cons z r ih =>
    refine IsPath.append (t := z :: r.reverse) ?_ ?_
    · simpa using isPath_braidWord (Coupon := Coupon) o r.reverse [z]
    · simpa using ih.whisker [z] []

/-- Curls on each strand keep the ends. -/
theorem isPath_curlsEachWord (o : Bool) (r : List (TangleEnd κ)) :
    IsPath (Coupon := Coupon) r (curlsEachWord o r) r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    refine IsPath.append (t := a :: r) ?_ ?_
    · exact (isPath_curlWord (Coupon := Coupon) a o).whisker [] r
    · simpa using ih.whisker [a] []

/-- Curls on a bundle of two parts are the curls on both. -/
theorem curlsEachWord_append (o : Bool) (r r' : List (TangleEnd κ)) :
    curlsEachWord (Coupon := Coupon) o (r ++ r') =
      (curlsEachWord o r).map (Slice.whisker · [] r') ++
        (curlsEachWord o r').map (Slice.whisker · r []) := by
  induction r with
  | nil => simp [curlsEachWord]
  | cons a r ih =>
    simp [curlsEachWord, ih, Function.comp_def, Slice.whisker_whisker]

/-- A half turn with one more strand at the left of its beginning. -/
theorem wordIsotopic_halfTurnWord_concat (o : Bool) (a : TangleEnd κ) (r : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) (a :: r.reverse) (r ++ [a]) (halfTurnWord o (r ++ [a]))
      ((halfTurnWord o r).map (Slice.whisker · [a] []) ++ braidWord o [a] r) := by
  induction r with
  | nil => exact .of_eq (by simp [halfTurnWord, IsPath]) (by simp [halfTurnWord])
  | cons z r ih =>
    have p₁ : IsPath (Coupon := Coupon) (a :: (r.reverse ++ [z]))
        (braidWord o (a :: r.reverse) [z]) (z :: a :: r.reverse) := by
      simpa using isPath_braidWord (Coupon := Coupon) o (a :: r.reverse) [z]
    have h₁ := (ih.whisker [z] []).cast (s' := z :: a :: r.reverse) (t' := z :: (r ++ [a]))
      (by simp) (by simp) |>.appendLeft p₁
    have p₂ : IsPath (Coupon := Coupon) (a :: (r.reverse ++ [z]))
        ((braidWord o r.reverse [z]).map (Slice.whisker · [a] [])) (a :: z :: r.reverse) := by
      simpa using (isPath_braidWord (Coupon := Coupon) o r.reverse [z]).whisker [a] []
    have p₃ : IsPath (Coupon := Coupon) (z :: a :: r)
        ((braidWord o [a] r).map (Slice.whisker · [z] [])) (z :: (r ++ [a])) := by
      simpa using (isPath_braidWord (Coupon := Coupon) o [a] r).whisker [z] []
    have h₂ := ((wordIsotopic_comm (isPath_passRight (Coupon := Coupon) a o [z])
      (isPath_halfTurnWord (Coupon := Coupon) o r) []).cast
        (s' := a :: z :: r.reverse) (t' := z :: a :: r) (by simp) (by simp)).appendLeft p₂
      |>.appendRight p₃
    simp only [halfTurnWord, braidWord, passRight, Slice.whisker, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil, List.map_append,
      List.map_map, Function.comp_def, List.nil_append, List.append_nil, List.append_assoc,
      List.cons_append] at h₁ h₂ ⊢
    exact h₁.trans h₂

/-- The leftmost strand taken out of a full turn: it goes round the rest, which turns fully. -/
theorem wordIsotopic_fullTurnWord_cons (o : Bool) (a : TangleEnd κ) (s : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) (a :: s) (a :: s) (fullTurnWord o (a :: s))
      (braidWord o [a] s ++ ((fullTurnWord o s).map (Slice.whisker · [] [a]) ++
        ((curlWord a o).map (Slice.whisker · s []) ++ braidWord o s [a]))) := by
  have hb : IsPath (Coupon := Coupon) (a :: s) (braidWord o [a] s) (s ++ [a]) :=
    isPath_braidWord o [a] s
  have hA : IsPath (Coupon := Coupon) s (halfTurnWord o s.reverse) s.reverse := by
    simpa using isPath_halfTurnWord (Coupon := Coupon) o s.reverse
  have hA' : IsPath (Coupon := Coupon) (s ++ [a])
      ((halfTurnWord o s.reverse).map (Slice.whisker · [] [a])) (s.reverse ++ [a]) := by
    simpa using hA.whisker [] [a]
  have hC : IsPath (Coupon := Coupon) (s.reverse ++ [a])
      (curlsEachWord o (s.reverse ++ [a])) (s.reverse ++ [a]) := isPath_curlsEachWord o _
  have hD : IsPath (Coupon := Coupon) (s.reverse ++ [a]) (halfTurnWord o (a :: s)) (a :: s) := by
    simpa using isPath_halfTurnWord (Coupon := Coupon) o (a :: s)
  have first : WordIsotopic (Coupon := Coupon) (a :: s) (s.reverse ++ [a])
      (halfTurnWord o (s.reverse ++ [a]))
      (braidWord o [a] s ++ (halfTurnWord o s.reverse).map (Slice.whisker · [] [a])) :=
    ((wordIsotopic_halfTurnWord_concat o a s.reverse).cast (by simp) rfl).trans
      (wordIsotopic_braidWord_natural_right o [a] hA)
  have last : WordIsotopic (Coupon := Coupon) (s.reverse ++ [a]) (a :: s)
      (halfTurnWord o (a :: s))
      ((halfTurnWord o s).map (Slice.whisker · [] [a]) ++ braidWord o s [a]) :=
    (wordIsotopic_braidWord_natural_left o [a] (isPath_halfTurnWord o s)).symm
  have h₁ := (first.appendRight (hC.append hD))
  have h₂ := ((last.appendLeft hC).appendLeft (hb.append hA'))
  have hR : IsPath (Coupon := Coupon) (s.reverse ++ [a])
      ((curlsEachWord o s.reverse).map (Slice.whisker · [] [a])) (s.reverse ++ [a]) := by
    simpa using (isPath_curlsEachWord (Coupon := Coupon) o s.reverse).whisker [] [a]
  have h₃ := ((wordIsotopic_comm (isPath_halfTurnWord (Coupon := Coupon) o s)
    (isPath_curlWord (Coupon := Coupon) a o) []).symm.cast (s' := s.reverse ++ [a])
      (t' := s ++ [a]) (by simp) (by simp)).appendRight
      (isPath_braidWord (Coupon := Coupon) o s [a]) |>.appendLeft ((hb.append hA').append hR)
  simp only [fullTurnWord, curlsEachWord_append, curlsEachWord, List.reverse_cons, List.map_nil,
    List.map_append, map_whisker_map_whisker, List.nil_append, List.append_nil,
    List.append_assoc] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

/-- A full turn keeps the ends. -/
theorem isPath_fullTurnWord (o : Bool) (s : List (TangleEnd κ)) :
    IsPath (Coupon := Coupon) s (fullTurnWord o s) s :=
  IsPath.append (by simpa using isPath_halfTurnWord (Coupon := Coupon) o s.reverse)
    ((isPath_curlsEachWord o s.reverse).append (isPath_halfTurnWord o s))

/-- The two full turns cancel. -/
theorem wordIsotopic_fullTurnWord_cancel (o : Bool) (s : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) s s (fullTurnWord o s ++ fullTurnWord (!o) s) [] := by
  induction s generalizing o with
  | nil => exact .of_eq rfl (by simp [fullTurnWord, halfTurnWord, curlsEachWord])
  | cons a s ih =>
    have hb : ∀ o, IsPath (Coupon := Coupon) (a :: s) (braidWord o [a] s) (s ++ [a]) :=
      fun o => isPath_braidWord o [a] s
    have hb' : ∀ o, IsPath (Coupon := Coupon) (s ++ [a]) (braidWord o s [a]) (a :: s) :=
      fun o => isPath_braidWord o s [a]
    have hT : ∀ o, IsPath (Coupon := Coupon) (s ++ [a])
        ((fullTurnWord o s).map (Slice.whisker · [] [a])) (s ++ [a]) := fun o => by
      simpa using (isPath_fullTurnWord (Coupon := Coupon) o s).whisker [] [a]
    have hc : ∀ o, IsPath (Coupon := Coupon) (s ++ [a])
        ((curlWord a o).map (Slice.whisker · s [])) (s ++ [a]) := fun o => by
      simpa using (isPath_curlWord (Coupon := Coupon) a o).whisker s []
    have h₁ := (wordIsotopic_fullTurnWord_cons o a s).append
      (wordIsotopic_fullTurnWord_cons (Coupon := Coupon) (!o) a s)
    have h₂ := ((wordIsotopic_braidWord_back (Coupon := Coupon) o s [a]).appendRight
      ((hT (!o)).append ((hc (!o)).append (hb' (!o))))).appendLeft
        ((hb o).append ((hT o).append (hc o)))
    have h₃ := (((wordIsotopic_comm (isPath_fullTurnWord (Coupon := Coupon) (!o) s)
      (isPath_curlWord (Coupon := Coupon) a o) []).symm.cast (s' := s ++ [a]) (t' := s ++ [a])
        (by simp) (by simp)).appendRight ((hc (!o)).append (hb' (!o)))).appendLeft
          ((hb o).append (hT o))
    have h₄ := (((ih o).whisker [] [a]).cast (s' := s ++ [a]) (t' := s ++ [a]) (by simp)
      (by simp)).appendRight (((hc o).append (hc (!o))).append (hb' (!o))) |>.appendLeft (hb o)
    have h₅ := (((wordIsotopic_curlWord_cancel (Coupon := Coupon) a o).whisker s []).cast
      (s' := s ++ [a]) (t' := s ++ [a]) (by simp) (by simp)).appendRight (hb' (!o))
      |>.appendLeft (hb o)
    have h₆ := wordIsotopic_braidWord_back (Coupon := Coupon) o [a] s
    simp only [List.map_nil, List.map_append, List.nil_append, List.append_nil,
      List.append_assoc] at h₁ h₂ h₃ h₄ h₅ h₆
    exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans h₆))))

open DiagramCategory in
/-- The positive full turn is the twist of the bundle. -/
theorem wordIsotopic_fullTurnWord_true (s : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) s s (fullTurnWord true s) (twistWord s) := by
  induction s with
  | nil =>
    exact .of_eq rfl (by
      simp [fullTurnWord, halfTurnWord, curlsEachWord, twistWord, cupsWord, capsWord, braidWord])
  | cons a s ih =>
    have hb : IsPath (Coupon := Coupon) (a :: s) (braidWord true [a] s) (s ++ [a]) :=
      isPath_braidWord true [a] s
    have hb' : IsPath (Coupon := Coupon) (s ++ [a]) (braidWord true s [a]) (a :: s) :=
      isPath_braidWord true s [a]
    have hT : IsPath (Coupon := Coupon) (s ++ [a])
        ((fullTurnWord true s).map (Slice.whisker · [] [a])) (s ++ [a]) := by
      simpa using (isPath_fullTurnWord (Coupon := Coupon) true s).whisker [] [a]
    have h₁ := wordIsotopic_fullTurnWord_cons (Coupon := Coupon) true a s
    have h₂ := ((wordIsotopic_braidWord_natural_right (Coupon := Coupon) true s
      (isPath_curlWord (Coupon := Coupon) a true)).appendLeft hT).appendLeft hb
    have hc : IsPath (Coupon := Coupon) (a :: s) ((curlWord a true).map (Slice.whisker · [] s))
        (a :: s) := by
      simpa using (isPath_curlWord (Coupon := Coupon) a true).whisker [] s
    have h₃ := ((wordIsotopic_braidWord_natural_left (Coupon := Coupon) true [a]
      (isPath_fullTurnWord (Coupon := Coupon) true s)).appendRight hc).appendLeft hb
    have h₄ := (wordIsotopic_comm (isPath_curlWord (Coupon := Coupon) a true)
      (isPath_fullTurnWord (Coupon := Coupon) true s) []).symm.cast (s' := a :: s) (t' := a :: s)
        (by simp) (by simp) |>.appendLeft (hb.append hb')
    have h₅ := (((wordIsotopic_twistWord_singleton (Coupon := Coupon) a).symm.whisker [] s).append
      ((ih.whisker [a] []).cast (s' := a :: s) (t' := a :: s) (by simp) (by simp))).appendLeft
        (hb.append hb')
    obtain ⟨h, h', h₆⟩ : WordIsotopic (Coupon := Coupon) (a :: s) (a :: s)
        (twistWord (a :: s)) (braidWord true [a] s ++ (braidWord true s [a] ++
          ((twistWord [a]).map (Slice.whisker · [] s) ++
            (twistWord s).map (Slice.whisker · [a] [])))) :=
      ⟨_, _, Quotient.exact (twistHom_tensor (Coupon := Coupon) ⟨[a]⟩ ⟨s⟩)⟩
    simp only [List.nil_append, List.append_nil, List.append_assoc] at h₁ h₂ h₃ h₄ h₅
    exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans
      (WordIsotopic.symm ⟨h, h', h₆⟩)))))

open DiagramCategory in
/-- Twists are natural. -/
theorem wordIsotopic_twistWord_natural {s t : List (TangleEnd κ)} {w : List (Slice κ Coupon)}
    (hw : IsPath s w t) : WordIsotopic s t (w ++ twistWord t) (twistWord s ++ w) :=
  ⟨_, _, Quotient.exact
    (twistHom_naturality (homMk (X := ⟨s⟩) (Y := ⟨t⟩) (Coupon := Coupon) ⟨w, hw⟩))⟩

/-- Full turns are natural: a turn below a word is one above it. -/
theorem wordIsotopic_fullTurnWord_natural (o : Bool) {s t : List (TangleEnd κ)}
    {w : List (Slice κ Coupon)} (hw : IsPath s w t) :
    WordIsotopic s t (w ++ fullTurnWord o t) (fullTurnWord o s ++ w) := by
  have pos : WordIsotopic s t (w ++ fullTurnWord true t) (fullTurnWord true s ++ w) :=
    ((wordIsotopic_fullTurnWord_true t).appendLeft hw).trans
      ((wordIsotopic_twistWord_natural hw).trans
        ((wordIsotopic_fullTurnWord_true s).appendRight hw).symm)
  cases o with
  | true => exact pos
  | false =>
    have hs := isPath_fullTurnWord (Coupon := Coupon) false s
    have ht := isPath_fullTurnWord (Coupon := Coupon) false t
    have h₁ := (wordIsotopic_fullTurnWord_cancel false s).symm.appendRight (hw.append ht)
    have h₂ := (pos.appendRight ht).symm.appendLeft hs
    have h₃ := ((wordIsotopic_fullTurnWord_cancel true t).appendLeft hw).appendLeft hs
    simp only [Bool.not_true, Bool.not_false, List.nil_append, List.append_nil,
      List.append_assoc] at h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃)

end Canon.Skein.RibbonLevel
