import Canon.AlgebraicGeometry.CautisKamnitzer.Tangle.Sanity
import Canon.Diagram.StripTangle.Sanity
import Canon.Lemmas.Diagram.StripTangleMoves
import Canon.Lemmas.Links2.Diagram.StateSumMoves
import Canon.Published2.SlicedTangle

/-!
# Tests of the isotopy of sliced tangle diagrams

* Isotopy is an equivalence relation that is kept when diagrams are stacked and when vertical
  strands are added on the sides, and regularly isotopic diagrams are isotopic.
* Curls can be removed: with either crossing, on either side of a strand, on a minimum, and on a
  circle.
* Moves that are not in the list follow: the passage of a strand across a minimum, and the third
  Reidemeister move with the other crossings.
* Forgetting the directions of isotopic oriented diagrams gives isotopic diagrams.
* The number of Fox colourings is an invariant; so the trefoil is not isotopic to a circle, the Hopf
  link is not isotopic to two circles, and the two crossings are not isotopic.
-/

namespace Published2.SlicedTangle

namespace Test

open Diagram Diagram.Sliced

variable {b t m : ℕ}

/-! ### Isotopy is compatible with the operations on diagrams -/

/-- Isotopy is an equivalence relation. -/
theorem equivalence : Equivalence (IsIsotopic (b := b) (t := t)) :=
  Relation.EqvGen.is_equivalence _

/-- Regularly isotopic diagrams are isotopic. -/
theorem of_regular {D D' : {w : List (List Elementary) // IsSliced w b b}}
    (h : (regularSetoid b).r D D') : IsIsotopic D D' := by
  induction h with
  | rel x y hxy => exact .rel _ _ (Or.inl hxy)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Diagrams on top of isotopic ones, and below them, are isotopic. -/
theorem stack {D D' : {w : List (List Elementary) // IsSliced w m t}}
    {E E' : {w : List (List Elementary) // IsSliced w b m}} (h : IsIsotopic D D')
    (h' : IsIsotopic E E') :
    IsIsotopic (⟨D.1 ++ E.1, isSliced_stack D.2 E.2⟩ : {w // IsSliced w b t})
      ⟨D'.1 ++ E'.1, isSliced_stack D'.2 E'.2⟩ := by
  refine .trans _ ⟨D'.1 ++ E.1, isSliced_stack D'.2 E.2⟩ _ ?_ ?_
  · induction h with
    | rel x y hxy =>
      refine .rel _ _ (hxy.imp (fun h => h.append _) ?_)
      rintro ⟨u, v, l, r, X, hX, hx, hy⟩
      exact ⟨u, v ++ E.1, l, r, X, hX, by simp [hx], by simp [hy]⟩
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · induction h' with
    | rel x y hxy =>
      refine .rel _ _ (hxy.imp (fun h => h.prepend _) ?_)
      rintro ⟨u, v, l, r, X, hX, hx, hy⟩
      exact ⟨D'.1 ++ u, v, l, r, X, hX, by simp [hx], by simp [hy]⟩
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Isotopic diagrams stay isotopic when vertical strands are added on both sides. -/
theorem pad {D D' : {w : List (List Elementary) // IsSliced w b t}} (h : IsIsotopic D D')
    (l r : ℕ) : IsIsotopic
      (⟨D.1.map (Sliced.pad l r), isSliced_padded D.2 l r⟩ :
        {w // IsSliced w (l + b + r) (l + t + r)})
      ⟨D'.1.map (Sliced.pad l r), isSliced_padded D'.2 l r⟩ := by
  induction h with
  | rel x y hxy =>
    refine .rel _ _ (hxy.imp ?_ ?_)
    · rintro ⟨u, v, L, R, l', r', hm, hx, hy⟩
      exact ⟨u.map (Sliced.pad l r), v.map (Sliced.pad l r), L, R, l + l', r' + r, hm,
        by simp [hx, Function.comp_def, pad_pad], by simp [hy, Function.comp_def, pad_pad]⟩
    · rintro ⟨u, v, l', r', X, hX, hx, hy⟩
      exact ⟨u.map (Sliced.pad l r), v.map (Sliced.pad l r), l + l', r' + r, X, hX,
        by simp [hx, pad_pad], by simp [hy, pad_pad]⟩
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-! ### Chains of moves -/

/-- The words `w` and `w'` are isotopic diagrams. -/
def Same (b t : ℕ) (w w' : List (List Elementary)) : Prop :=
  ∃ (h : IsSliced w b t) (h' : IsSliced w' b t), IsIsotopic ⟨w, h⟩ ⟨w', h'⟩

namespace Same

variable {w w' w'' : List (List Elementary)}

theorem symm (h : Same b t w w') : Same b t w' w :=
  let ⟨hw, hw', e⟩ := h
  ⟨hw', hw, .symm _ _ e⟩

theorem trans (h : Same b t w w') (h' : Same b t w' w'') : Same b t w w'' :=
  let ⟨hw, _, e⟩ := h
  let ⟨_, hw'', e'⟩ := h'
  ⟨hw, hw'', .trans _ _ _ e e'⟩

/-- A chain of moves inside a diagram, between other rows and strands. -/
theorem inside {L L' : List (List Elementary)} {b' t' : ℕ} (h : Same b t L L')
    (u v : List (List Elementary)) (l r : ℕ)
    (hw : w = u ++ L.map (Sliced.pad l r) ++ v := by decide +revert)
    (hw' : w' = u ++ L'.map (Sliced.pad l r) ++ v := by decide +revert)
    (hu : IsSliced u (l + t + r) t' := by decide +revert)
    (hv : IsSliced v b' (l + b + r) := by decide +revert) :
    Same b' t' w w' := by
  obtain ⟨hL, hL', e⟩ := h
  subst hw hw'
  exact ⟨isSliced_stack (isSliced_stack hu (isSliced_padded hL l r)) hv,
    isSliced_stack (isSliced_stack hu (isSliced_padded hL' l r)) hv,
    stack (stack (.refl ⟨u, hu⟩) (pad (D := ⟨L, hL⟩) (D' := ⟨L', hL'⟩) e l r)) (.refl ⟨v, hv⟩)⟩

/-- One move of regular isotopy. -/
theorem move {L R : List (List Elementary)} (h : IsLocalRegularMove L R)
    (hL : IsSliced L b t := by decide +revert) (hR : IsSliced R b t := by decide +revert) :
    Same b t L R :=
  ⟨hL, hR, .rel _ _ (Or.inl (StripTangleSanity.isRegularMove_of_local h))⟩

/-- Rows side by side may be drawn one above the other in either order. -/
theorem exchange (s s' : List Elementary) :
    Same (simpleEnds (s ++ s') false) (simpleEnds (s ++ s') true)
      [s ++ List.replicate (simpleEnds s' true) .id, List.replicate (simpleEnds s false) .id ++ s']
      [List.replicate (simpleEnds s true) .id ++ s',
        s ++ List.replicate (simpleEnds s' false) .id] := by
  have h : IsSliced [s ++ s'] (simpleEnds (s ++ s') false) (simpleEnds (s ++ s') true) := ⟨rfl, rfl⟩
  have h₁ := (StripTangleSanity.isLocalRegularMove_heights s s').1
  have h₂ := (StripTangleSanity.isLocalRegularMove_heights s s').2
  exact (move h₁ h (StripTangleSanity.IsLocalRegularMove.isSliced h₁ h)).symm.trans
    (move h₂ h (StripTangleSanity.IsLocalRegularMove.isSliced h₂ h))

/-- A row of vertical strands may be removed. -/
theorem strands (k : ℕ) : Same k k [List.replicate k .id] [] := by
  have h : Same 0 0 [[]] [] := move StripTangleSanity.isLocalRegularMove_strands
  exact h.inside [] [] k 0 (by simp [Sliced.pad]) rfl (by simp [IsSliced]) (by simp [IsSliced])

/-- A maximum above a minimum on its left is straightened. -/
theorem zigzag : Same 1 1 [[.id, .max], [.min, .id]] [] :=
  (move StripTangleSanity.isLocalRegularMove_zigzag.2).trans (strands 1)

/-- A maximum above a minimum on its right is straightened. -/
theorem zigzag' : Same 1 1 [[.max, .id], [.id, .min]] [] :=
  (move StripTangleSanity.isLocalRegularMove_zigzag.1).trans (strands 1)

end Same

/-- The crossing in which the strand from the bottom left passes over, or under. -/
def crossing (o : Bool) : Elementary :=
  if o then .crossPos else .crossNeg

/-- A crossing passes across a maximum. -/
theorem turn : ∀ o : Bool,
    Same 3 1 [[.id, .max], [crossing (!o), .id]] [[.max, .id], [.id, crossing o]]
  | false => .move StripTangleSanity.isLocalRegularMove_turn.1
  | true => .move StripTangleSanity.isLocalRegularMove_turn.2

/-- A crossing is the other crossing turned by a quarter. -/
theorem quarter (o : Bool) : Same 2 2 [[crossing o]]
    [[.id, .id, .max], [.id, crossing (!o), .id], [.min, .id, .id]] := by
  refine .symm (.trans ((turn o).inside [] [[.min, .id, .id]] 1 0
    (w' := [[.id, .max, .id], [.id, .id, crossing o], [.min, .id, .id]])) ?_)
  refine .trans (Same.inside (Same.exchange [.min] [crossing o]).symm [[.id, .max, .id]] [] 0 0
    (w' := [[.id, .max, .id], [.min, .id, .id], [crossing o]])) ?_
  exact Same.zigzag.inside [] [[crossing o]] 0 1

/-- A strand passes across a minimum. -/
theorem turn_min (o : Bool) :
    Same 1 3 [[crossing o, .id], [.id, .min]] [[.id, crossing (!o)], [.min, .id]] := by
  refine .trans ((quarter o).inside [] [[.id, .min]] 0 1
    (w' := [[.id, .id, .max, .id], [.id, crossing (!o), .id, .id], [.min, .id, .id, .id],
      [.id, .min]])) ?_
  refine .trans (Same.inside (Same.exchange [.min] [.id, .min])
    [[.id, .id, .max, .id], [.id, crossing (!o), .id, .id]] [] 0 0
    (w' := [[.id, .id, .max, .id], [.id, crossing (!o), .id, .id], [.id, .id, .id, .min],
      [.min, .id]])) ?_
  refine .trans (Same.inside (Same.exchange [.id, crossing (!o)] [.min])
    [[.id, .id, .max, .id]] [[.min, .id]] 0 0
    (w' := [[.id, .id, .max, .id], [.id, .id, .id, .min], [.id, crossing (!o)],
      [.min, .id]])) ?_
  exact Same.zigzag'.inside [] [[.id, crossing (!o)], [.min, .id]] 2 0

/-! ### Curls -/

/-- The first Reidemeister move: a strand with a curl on its right, with either crossing, is
isotopic to a strand. -/
theorem curl :
    IsIsotopic (b := 1) (t := 1) ⟨[[.id, .max], [.crossPos, .id], [.id, .min]], by decide⟩
        ⟨[[.id]], by decide⟩ ∧
      IsIsotopic (b := 1) (t := 1) ⟨[[.id, .max], [.crossNeg, .id], [.id, .min]], by decide⟩
        ⟨[[.id]], by decide⟩ :=
  ⟨.rel _ _ (Or.inr ⟨[], [], 0, 0, .crossPos, by decide, by decide, by decide⟩),
    .rel _ _ (Or.inr ⟨[], [], 0, 0, .crossNeg, by decide, by decide, by decide⟩)⟩

theorem same_curl : ∀ o : Bool, Same 1 1 [[.id, .max], [crossing o, .id], [.id, .min]] []
  | true => .trans ⟨_, _, curl.1⟩ (Same.strands 1)
  | false => .trans ⟨_, _, curl.2⟩ (Same.strands 1)

/-- A curl drawn with its crossing below the other end of the maximum. -/
theorem same_curl_turned (o : Bool) :
    Same 1 1 [[.max, .id], [.id, crossing o], [.id, .min]] [] :=
  .trans ((turn o).symm.inside [] [[.id, .min]] 0 0) (same_curl (!o))

/-- A curl on a minimum can be removed. -/
theorem same_curl_min (o : Bool) : Same 0 2 [[crossing o], [.min]] [[.min]] := by
  refine .trans (Same.inside Same.zigzag.symm [] [[crossing o], [.min]] 0 1
    (w' := [[.id, .max, .id], [.min, .id, .id], [crossing o], [.min]])) ?_
  refine .trans (Same.inside (Same.exchange [.min] [crossing o])
    [[.id, .max, .id]] [[.min]] 0 0
    (w' := [[.id, .max, .id], [.id, .id, crossing o], [.min, .id, .id], [.min]])) ?_
  refine .trans (Same.inside (Same.exchange [.min] [.min])
    [[.id, .max, .id], [.id, .id, crossing o]] [] 0 0
    (w' := [[.id, .max, .id], [.id, .id, crossing o], [.id, .id, .min], [.min]])) ?_
  exact (same_curl_turned o).inside [] [[.min]] 1 0

/-- A curl on the left of a strand can be removed. -/
theorem same_curl_left (o : Bool) : Same 1 1 [[.max, .id], [.id, crossing o], [.min, .id]] [] := by
  refine .trans ((turn o).symm.inside [] [[.min, .id]] 0 0
    (w' := [[.id, .max], [crossing (!o), .id], [.min, .id]])) ?_
  exact .trans ((same_curl_min (!o)).inside [[.id, .max]] [] 0 1) Same.zigzag

/-- A figure of eight, a circle with one crossing, is isotopic to a circle. -/
theorem figure_eight : IsIsotopic (b := 0) (t := 0) ⟨[[.max], [.crossPos], [.min]], by decide⟩
    ⟨[[.max], [.min]], by decide⟩ :=
  ((same_curl_min true).inside [[.max]] [] 0 0).2.2

/-- Isotopy is coarser than regular isotopy. -/
theorem coarser : ∃ D D' : {w : List (List Elementary) // IsSliced w 1 1},
    IsIsotopic D D' ∧ ¬ (regularSetoid 1).r D D' :=
  ⟨_, _, curl.1, fun h => StripTangleSanity.mk_curl_ne_one.1
    ((Quotient.sound h).trans (StripTangleSanity.mk_replicate_id 1))⟩

/-! ### Oriented diagrams -/

/-- The second Reidemeister move, with either crossing on top. -/
theorem second : ∀ o : Bool, Same 2 2 [[crossing o], [crossing (!o)]] []
  | true => (Same.move StripTangleSanity.isLocalRegularMove_second.1).trans (Same.strands 2)
  | false => (Same.move StripTangleSanity.isLocalRegularMove_second.2).trans (Same.strands 2)

/-- Inverses of elements that satisfy the braid relation satisfy it. -/
theorem inverse_braid {M : Type*} [Monoid M] {a a' b b' : M} (h₁ : a * a' = 1) (h₂ : a' * a = 1)
    (h₃ : b * b' = 1) (h₄ : b' * b = 1) (h : a * b * a = b * a * b) :
    a' * b' * a' = b' * a' * b' := by
  have key : (⟨a, a', h₁, h₂⟩ * ⟨b, b', h₃, h₄⟩ * ⟨a, a', h₁, h₂⟩ : Mˣ) =
      ⟨b, b', h₃, h₄⟩ * ⟨a, a', h₁, h₂⟩ * ⟨b, b', h₃, h₄⟩ := Units.ext h
  simpa [mul_assoc] using congrArg (fun x : Mˣ => ((x⁻¹ : Mˣ) : M)) key

open StripTangleSanity StripTangle in
/-- The third Reidemeister move for three equal crossings of either kind. -/
theorem third : ∀ o : Bool, Same 3 3 [[crossing o, .id], [.id, crossing o], [crossing o, .id]]
    [[.id, crossing o], [crossing o, .id], [.id, crossing o]]
  | true => .move StripTangleSanity.isLocalRegularMove_third
  | false => by
    have h₁ : mk [[.crossPos, .id]] (by decide) * mk [[.crossNeg, .id]] (by decide) =
        (1 : StripTangle 3) := mk_second_pad 0 1
    have h₂ : mk [[.id, .crossPos]] (by decide) * mk [[.id, .crossNeg]] (by decide) =
        (1 : StripTangle 3) := mk_second_pad 1 0
    have h₃ : mk [[.crossNeg, .id]] (by decide) * mk [[.crossPos, .id]] (by decide) =
        (1 : StripTangle 3) :=
      (mk_eq_of_local isLocalRegularMove_second.2 [] [] 0 1 (by decide) (by decide)).trans
        (mk_replicate_id 3)
    have h₄ : mk [[.id, .crossNeg]] (by decide) * mk [[.id, .crossPos]] (by decide) =
        (1 : StripTangle 3) :=
      (mk_eq_of_local isLocalRegularMove_second.2 [] [] 1 0 (by decide) (by decide)).trans
        (mk_replicate_id 3)
    exact ⟨by decide, by decide,
      of_regular (Quotient.exact (inverse_braid h₁ h₃ h₂ h₄ mk_braid_relation))⟩

open CautisKamnitzer Diagram.Layered

/-- The rows of a sequence of layers, from the top down. -/
def rows (ls : List TangleLayer) : List (List Elementary) :=
  (ls.map layerRow).reverse

theorem rows_append (ls ls' : List TangleLayer) : rows (ls ++ ls') = rows ls' ++ rows ls := by
  simp [rows]

theorem rows_whisker (ls : List TangleLayer) (p q : List Bool) :
    rows (ls.map (Layer.whisker p q)) = (rows ls).map (Sliced.pad p.length q.length) := by
  simp [rows, Function.comp_def, layerRow, Layer.whisker, Sliced.pad,
    ← List.replicate_append_replicate]

/-- The numbers of ends of the picture of a piece. -/
theorem ends_elementaryPiece (g : Piece Bool PEmpty.{1}) :
    (elementaryPiece g).ends false = (g.dom opposite PEmpty.elim).length ∧
      (elementaryPiece g).ends true = (g.cod opposite PEmpty.elim).length := by
  rcases g with f | x | x | ⟨x, y, _ | _⟩
  · exact f.elim
  all_goals exact ⟨rfl, rfl⟩

/-- The moves of oriented diagrams are chains of moves of the rows. -/
theorem same_rows_of_move {M M' : List TangleLayer}
    (h : Move opposite PEmpty.elim PEmpty.elim M M') :
    M ≠ [] ∧ ∃ b t, Same b t (rows M) (rows M') := by
  rcases h with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
    ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | ⟨z, f, -⟩
  · have hr (e : Elementary) (k : ℕ) (b : Bool) :
        simpleEnds (e :: List.replicate k .id) b = e.ends b + k := by
      simp [simpleEnds, show Elementary.id.ends b = 1 from rfl]
    have hs := (Same.exchange (elementaryPiece g :: List.replicate m.length .id)
      [elementaryPiece h]).symm
    refine ⟨by simp, _, _, Eq.mp (congrArg₂ (Same _ _) ?_ ?_) hs⟩
    · simpa [rows, layerRow, hr, ends_elementaryPiece] using
        (hr _ 0 _).trans (ends_elementaryPiece h).1
    · simpa [rows, layerRow, hr, ends_elementaryPiece] using
        (hr _ 0 _).trans (ends_elementaryPiece h).2
  · exact ⟨by simp, 1, 1, Same.zigzag⟩
  · exact ⟨by simp, 1, 1, Same.zigzag'⟩
  · exact ⟨by simp, 3, 1, (turn o).symm⟩
  · exact ⟨by simp, 1, 3, turn_min o⟩
  · exact ⟨by simp, 2, 2, by cases o; exacts [second true, second false]⟩
  · exact ⟨by simp, 3, 3, third o⟩
  · exact f.elim

/-- The curls of oriented diagrams are chains of moves of the rows. -/
theorem same_rows_of_curl {M : List TangleLayer} (h : IsCurl M) :
    M ≠ [] ∧ Same 1 1 (rows M) [] := by
  obtain ⟨x, o, rfl | rfl⟩ := h
  · exact ⟨by simp, same_curl o⟩
  · exact ⟨by simp, same_curl_left o⟩

/-- A sequence of layers between two words can be cut. -/
theorem isTanglePath_split {u v : List Bool} {ls ls' : List TangleLayer}
    (h : IsTanglePath u (ls ++ ls') v) : ∃ m, IsTanglePath u ls m ∧ IsTanglePath m ls' v := by
  induction ls generalizing u with
  | nil => exact ⟨u, rfl, h⟩
  | cons l ls ih =>
    obtain ⟨m, h₁, h₂⟩ := ih h.2
    exact ⟨m, ⟨h.1, h₁⟩, h₂⟩

/-- A chain of moves of the rows inside an oriented diagram. -/
theorem same_rows_inside {u v p q : List Bool} {B C M M' : List TangleLayer} {b t : ℕ}
    (hM : M ≠ []) (h : Same b t (rows M) (rows M'))
    (hw : IsTanglePath u (B ++ M.map (Layer.whisker p q) ++ C) v) :
    Same u.length v.length (rows (B ++ M.map (Layer.whisker p q) ++ C))
      (rows (B ++ M'.map (Layer.whisker p q) ++ C)) := by
  obtain ⟨n, hBM, hC⟩ := isTanglePath_split hw
  obtain ⟨m, hB, hM'⟩ := isTanglePath_split hBM
  have h₁ := TangleSanity.isSliced_toSliced ⟨_, hM'⟩
  have h₂ : IsSliced ((rows M).map (Sliced.pad p.length q.length)) m.length n.length := by
    rw [← rows_whisker]
    exact h₁
  obtain ⟨h₃, h₄⟩ := IsSliced.unique (by simpa [rows] using hM) h₂
    (isSliced_padded h.1 p.length q.length)
  refine h.inside (rows C) (rows B) p.length q.length ?_ ?_ ?_ ?_
  · simp [rows_append, rows_whisker]
  · simp [rows_append, rows_whisker]
  · rw [← h₄]
    exact TangleSanity.isSliced_toSliced ⟨_, hC⟩
  · rw [← h₃]
    exact TangleSanity.isSliced_toSliced ⟨_, hB⟩

/-- **Isotopic oriented diagrams are isotopic when their directions are forgotten.** -/
theorem of_oriented {u v : List Bool} {D D' : TangleDiagram u v} (h : D.Isotopic D') :
    IsIsotopic ⟨D.toSliced, TangleSanity.isSliced_toSliced D⟩
      ⟨D'.toSliced, TangleSanity.isSliced_toSliced D'⟩ := by
  induction h with
  | rel x y hxy =>
    suffices h : Same u.length v.length x.toSliced y.toSliced from h.2.2
    change Same u.length v.length (rows x.1) (rows y.1)
    have hx := x.2
    rcases hxy with ⟨B, C, M, M', p, q, hm, ex, ey⟩ | ⟨B, C, M, p, q, hm, ex, ey⟩
    · obtain ⟨hM, b, t, hs⟩ := same_rows_of_move hm
      rw [ex, ey]
      exact same_rows_inside hM hs (ex ▸ hx)
    · obtain ⟨hM, hs⟩ := same_rows_of_curl hm
      rw [ex, ey]
      simpa using same_rows_inside (M' := []) hM hs (ex ▸ hx)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-! ### Diagrams that are not isotopic -/

/-- The number of Fox colourings, with colours in a finite ring and given colours at the ends, is
invariant under isotopy. -/
theorem colourings_eq {K : Type*} [CommRing K] [Fintype K] [DecidableEq K]
    {D D' : {w : List (List Elementary) // IsSliced w b t}} (h : IsIsotopic D D')
    (f : List K → ℤ) {x : List K} (hx : x.length = t) :
    (colours K).wordOp D.1 f x = (colours K).wordOp D'.1 f x := by
  induction h with
  | rel E E' h =>
    rcases h with h | ⟨u, v, l, r, X, hX, hE, hE'⟩
    · exact isRegular_colours.wordOp_eq E.2 h f hx
    · have hs := E.2
      rw [hE] at hs ⊢
      rw [hE']
      have key : ∀ X ∈ [Elementary.crossPos, .crossNeg],
          IsSliced [[.id, .max], [X, .id], [.id, .min]] 1 1 := by decide
      exact Weights.wordOp_replace (key X hX) (by decide) (by simp) (same_colours_curl hX) hs f hx
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The trefoil, the closure of three equal crossings, is not isotopic to a circle: it has nine
colourings by three colours. -/
theorem trefoil : ¬ IsIsotopic (b := 0) (t := 0)
    ⟨[[.max], [.id, .max, .id], [.crossPos, .id, .id], [.crossPos, .id, .id],
      [.crossPos, .id, .id], [.id, .min, .id], [.min]], by decide⟩
    ⟨[[.max], [.min]], by decide⟩ := fun h =>
  absurd (colourings_eq (K := ZMod 3) h (fun _ => 1) (x := []) rfl) (by decide +kernel)

/-- The Hopf link is not isotopic to two circles. -/
theorem hopf : ¬ IsIsotopic (b := 0) (t := 0)
    ⟨[[.max], [.id, .max, .id], [.crossPos, .id, .id], [.crossPos, .id, .id],
      [.id, .min, .id], [.min]], by decide⟩
    ⟨[[.max, .max], [.min, .min]], by decide⟩ := fun h =>
  absurd (colourings_eq (K := ZMod 3) h (fun _ => 1) (x := []) rfl) (by decide +kernel)

/-- The two crossings are not isotopic. -/
theorem crossings : ¬ IsIsotopic (b := 2) (t := 2) ⟨[[.crossPos]], by decide⟩
    ⟨[[.crossNeg]], by decide⟩ := fun h =>
  absurd (colourings_eq (K := ZMod 3) h (fun x => if x = [1, 2] then 1 else 0)
    (x := [0, 1]) rfl) (by decide +kernel)

end Test

end Published2.SlicedTangle
