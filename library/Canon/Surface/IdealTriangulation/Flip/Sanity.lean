import Canon.Surface.IdealTriangulation.Flip
import Canon.Surface.IdealTriangulation.Balanced
import Canon.Lemmas.Surface.EdgeForm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Tests for the diagonal exchange of a side labelling

The diagonal exchange is computed on a square cut along a diagonal and on the once-punctured
torus, and the following properties are checked for an arbitrary labelling: the new diagonal
keeps its label and its places, the faces outside the square are not touched, the labelling is
characterised by the sides of the two new faces, exchanging twice gives back the old pattern
with the two faces interchanged, and exchanging four times gives back the labelling itself.
When the two sides of the edge belong to the same face nothing is changed.

For the square the result is compared with the picture: with the corners numbered
counterclockwise, the two new faces are the two triangles cut by the other diagonal, each read
counterclockwise, and this fails for the old diagonal.

The construction does not depend on the order in which the two faces are named, and it commutes
with renaming the faces, renaming the edges and reading the sides of the faces from other
starting sides.  Which of the two new triangles keeps which of the two face indices is a choice;
the other choice (`flipSideTurned`, the indexing of the faces in the figure of the source) is the
same labelling with the two faces of the square exchanged, and it has the same edge form and the
same balanced weights.
-/

namespace Surface.FlipSanity

/-- A square cut along a diagonal. Its corners are numbered `0, 1, 2, 3` counterclockwise; the
sides `0, 1, 2, 3` of the square join the corners `0 1`, `1 2`, `2 3`, `3 0`, and the diagonal
`4` joins the corners `2` and `0`. The face `0` is the triangle with corners `0, 1, 2` and the
face `1` the triangle with corners `2, 3, 0`, their sides read counterclockwise. -/
def square : Fin 2 → Fin 3 → Fin 5 := ![![0, 1, 4], ![2, 3, 4]]

/-- The once-punctured torus: two triangles with the same three edges, met in the same
counterclockwise order in both. -/
def torus : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- Three triangles in a row: a pentagon cut along the diagonals `5` and `6`. -/
def pentagon : Fin 3 → Fin 3 → Fin 7 := ![![0, 1, 5], ![5, 2, 6], ![6, 3, 4]]

/-- One triangle two of whose sides are the edge `0`, the third side being the edge `1`: the
once-punctured monogon. -/
def monogon : Unit → Fin 3 → Fin 2 := fun _ => ![0, 0, 1]

/-! ### Values -/

/-- The diagonal exchange in the square: the new faces have the sides `1, 2` and `3, 0` of the
square, in this counterclockwise order, followed by the new diagonal. -/
theorem flipSide_square : flipSide square 0 2 1 2 = ![![1, 2, 4], ![3, 0, 4]] := by
  decide

/-- The diagonal exchange is not the identity on the square. -/
theorem flipSide_square_ne : flipSide square 0 2 1 2 ≠ square := by
  decide

/-- After the exchange no face of the square has both sides `0` and `1`, which were two sides
of the face `0` before. -/
theorem flipSide_square_separates (f : Fin 2) :
    ¬ ((∃ k, flipSide square 0 2 1 2 f k = 0) ∧ ∃ k, flipSide square 0 2 1 2 f k = 1) := by
  revert f
  decide

/-- Naming the two faces in the other order turns the result by a half-turn: the face `1` is now
the one that gets the sides `3, 0`. -/
theorem flipSide_square_swap : flipSide square 1 2 0 2 = ![![1, 2, 4], ![3, 0, 4]] := by
  decide

/-- The diagonal exchange in the once-punctured torus at the edge `0`: both faces now meet the
edges in the order `0, 2, 1`, the reverse of the cyclic order before the exchange. -/
theorem flipSide_torus : flipSide torus 0 0 1 0 = fun _ => ![0, 2, 1] := by
  decide

/-- The diagonal exchange in the once-punctured torus changes the labelling. -/
theorem flipSide_torus_ne : flipSide torus 0 0 1 0 ≠ torus := by
  decide

/-- The diagonal exchange at the first diagonal of the pentagon: the third face is unchanged,
and the second diagonal `6` is now a side of the first face. -/
theorem flipSide_pentagon :
    flipSide pentagon 0 2 1 0 = ![![1, 2, 5], ![5, 6, 0], ![6, 3, 4]] := by
  decide

/-- In the once-punctured monogon the two sides of the edge `0` belong to the same triangle, and
the exchange at this edge does nothing. -/
theorem flipSide_monogon : flipSide monogon () 0 () 1 = monogon := by
  decide

/-- The square of the figure of the source, with the edges `1, …, 5` for `λ₁, …, λ₅`: the face
`0` is the triangle `T₁`, whose sides read counterclockwise from the diagonal are
`λ₁, λ₂, λ₅`, and the face `1` is the triangle `T₂`, with the sides `λ₁, λ₄, λ₃`. -/
def figure : Fin 2 → Fin 3 → Fin 6 := ![![1, 2, 5], ![1, 4, 3]]

/-- The diagonal exchange in the square of the figure: the two new triangles are those of the
figure, one with the sides `λ₄, λ₅` and the other with the sides `λ₂, λ₃`, each read
counterclockwise from the new diagonal.  The first one is the face `0` and the second one the
face `1`. -/
theorem flipSide_figure : flipSide figure 0 0 1 0 = ![![1, 5, 4], ![1, 3, 2]] := by
  decide

/-! ### The picture in the square -/

/-- The two corners joined by an edge of the square once the diagonal `4` has been replaced by
the other diagonal, which joins the corners `1` and `3`. -/
def newEnds : Fin 5 → Sym2 (Fin 4) := ![s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(1, 3)]

/-- The two corners joined by an edge of the square before the exchange, the diagonal `4`
joining the corners `0` and `2`. -/
def oldEnds : Fin 5 → Sym2 (Fin 4) := ![s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(0, 2)]

/-- A labelling of two triangles is *drawn* in the square by `v` for the ends `ends` when, for
every face `f`, the corners `v f 0`, `v f 1`, `v f 2` are in counterclockwise order around the
square and the side `k` of `f` joins the corners `v f k` and `v f (k + 1)`. -/
def IsDrawn (ends : Fin 5 → Sym2 (Fin 4)) (side : Fin 2 → Fin 3 → Fin 5)
    (v : Fin 2 → Fin 3 → Fin 4) : Prop :=
  ∀ f, (∃ k, v f k < v f (k + 1) ∧ v f (k + 1) < v f (k + 2)) ∧
    ∀ k, ends (side f k) = s(v f k, v f (k + 1))

/-- The square before the exchange is drawn with the old diagonal: its faces are the triangles
with corners `0, 1, 2` and `2, 3, 0`. -/
theorem isDrawn_square : IsDrawn oldEnds square ![![0, 1, 2], ![2, 3, 0]] := by
  unfold IsDrawn
  decide

/-- The labelling after the exchange is drawn with the other diagonal: its faces are the
triangles with corners `1, 2, 3` and `3, 0, 1`, read counterclockwise. -/
theorem isDrawn_flipSide_square :
    IsDrawn newEnds (flipSide square 0 2 1 2) ![![1, 2, 3], ![3, 0, 1]] := by
  unfold IsDrawn
  decide

/-- The first face after the exchange cannot be drawn with the old diagonal: no three corners
are joined in pairs by the edges `1`, `2` and the old diagonal. -/
theorem not_drawn_flipSide_square_face (w : Fin 3 → Fin 4) :
    ¬ ∀ k, oldEnds (flipSide square 0 2 1 2 0 k) = s(w k, w (k + 1)) := by
  revert w
  decide

/-- The labelling after the exchange cannot be drawn with the old diagonal. -/
theorem not_isDrawn_flipSide_square (v : Fin 2 → Fin 3 → Fin 4) :
    ¬ IsDrawn oldEnds (flipSide square 0 2 1 2) v :=
  fun h => not_drawn_flipSide_square_face (v 0) (h 0).2

/-- The first face before the exchange cannot be drawn with the new diagonal: no three corners
are joined in pairs by the edges `0`, `1` and the new diagonal. -/
theorem not_drawn_square_face (w : Fin 3 → Fin 4) :
    ¬ ∀ k, newEnds (square 0 k) = s(w k, w (k + 1)) := by
  revert w
  decide

/-- The labelling before the exchange cannot be drawn with the new diagonal. -/
theorem not_isDrawn_square (v : Fin 2 → Fin 3 → Fin 4) : ¬ IsDrawn newEnds square v :=
  fun h => not_drawn_square_face (v 0) (h 0).2

/-- With the two new faces given the sides `4, 1, 2` and `4, 3, 0` in the clockwise order
instead (the sides `1, 2` and `3, 0` interchanged in each face), the first face would have its
corners in clockwise order, so the labelling could not be drawn. -/
theorem not_isDrawn_reversed (v : Fin 2 → Fin 3 → Fin 4) :
    ¬ IsDrawn newEnds ![![2, 1, 4], ![0, 3, 4]] v := by
  intro h
  have h0 := h 0
  generalize v 0 = w at h0
  revert w
  decide

/-! ### General properties -/

section General

variable {F E : Type*} [DecidableEq F] (side : F → Fin 3 → E) (f₁ : F) (k₁ : Fin 3) (f₂ : F)
  (k₂ : Fin 3)

/-- The new diagonal has the label and the place of the old one in the first face. -/
theorem flipSide_fst (hf : f₁ ≠ f₂) : flipSide side f₁ k₁ f₂ k₂ f₁ k₁ = side f₁ k₁ := by
  fin_cases k₁ <;> simp [flipSide, hf]

/-- The new diagonal has the label and the place of the old one in the second face. -/
theorem flipSide_snd (hf : f₁ ≠ f₂) : flipSide side f₁ k₁ f₂ k₂ f₂ k₂ = side f₂ k₂ := by
  fin_cases k₂ <;> simp [flipSide, hf, hf.symm]

/-- Counterclockwise after the new diagonal, the first face has the old side `b` of the first
face and then the old side `c` of the second face. -/
theorem flipSide_fst_sides (hf : f₁ ≠ f₂) :
    flipSide side f₁ k₁ f₂ k₂ f₁ (k₁ + 1) = side f₁ (k₁ + 2) ∧
      flipSide side f₁ k₁ f₂ k₂ f₁ (k₁ + 2) = side f₂ (k₂ + 1) := by
  constructor <;> simp [flipSide, hf]

/-- Counterclockwise after the new diagonal, the second face has the old side `d` of the second
face and then the old side `a` of the first face. -/
theorem flipSide_snd_sides (hf : f₁ ≠ f₂) :
    flipSide side f₁ k₁ f₂ k₂ f₂ (k₂ + 1) = side f₂ (k₂ + 2) ∧
      flipSide side f₁ k₁ f₂ k₂ f₂ (k₂ + 2) = side f₁ (k₁ + 1) := by
  constructor <;> simp [flipSide, hf, hf.symm]

/-- The faces outside the square keep their sides. -/
theorem flipSide_of_ne {f : F} (h₁ : f ≠ f₁) (h₂ : f ≠ f₂) :
    flipSide side f₁ k₁ f₂ k₂ f = side f := by
  funext k
  simp [flipSide, h₁, h₂]

/-- When the two sides belong to the same face the exchange does nothing. -/
theorem flipSide_self (f : F) : flipSide side f k₁ f k₂ = side := by
  funext g k
  simp [flipSide]

/-- Every index of `Fin 3` is `k`, `k + 1` or `k + 2`. -/
theorem fin_three_cases (k j : Fin 3) : j = k ∨ j = k + 1 ∨ j = k + 2 := by
  revert k j
  decide

/-- The labelling after the exchange is the only one in which the two faces of the square have
the sides `i, b, c` and `i, d, a`, read counterclockwise from the places of the old diagonal, and
the other faces have their old sides. -/
theorem eq_flipSide_iff (hf : f₁ ≠ f₂) (side' : F → Fin 3 → E) :
    side' = flipSide side f₁ k₁ f₂ k₂ ↔
      (side' f₁ k₁ = side f₁ k₁ ∧ side' f₁ (k₁ + 1) = side f₁ (k₁ + 2) ∧
        side' f₁ (k₁ + 2) = side f₂ (k₂ + 1)) ∧
      (side' f₂ k₂ = side f₂ k₂ ∧ side' f₂ (k₂ + 1) = side f₂ (k₂ + 2) ∧
        side' f₂ (k₂ + 2) = side f₁ (k₁ + 1)) ∧
      ∀ f, f ≠ f₁ → f ≠ f₂ → side' f = side f := by
  constructor
  · rintro rfl
    exact ⟨⟨flipSide_fst side f₁ k₁ f₂ k₂ hf, flipSide_fst_sides side f₁ k₁ f₂ k₂ hf⟩,
      ⟨flipSide_snd side f₁ k₁ f₂ k₂ hf, flipSide_snd_sides side f₁ k₁ f₂ k₂ hf⟩,
      fun f h₁ h₂ => flipSide_of_ne side f₁ k₁ f₂ k₂ h₁ h₂⟩
  · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩
    funext f k
    by_cases hf₁ : f = f₁
    · subst hf₁
      rcases fin_three_cases k₁ k with rfl | rfl | rfl
      · rw [h1, flipSide_fst side f k f₂ k₂ hf]
      · rw [h2, (flipSide_fst_sides side f k₁ f₂ k₂ hf).1]
      · rw [h3, (flipSide_fst_sides side f k₁ f₂ k₂ hf).2]
    · by_cases hf₂ : f = f₂
      · subst hf₂
        rcases fin_three_cases k₂ k with rfl | rfl | rfl
        · rw [h4, flipSide_snd side f₁ k₁ f k hf]
        · rw [h5, (flipSide_snd_sides side f₁ k₁ f k₂ hf).1]
        · rw [h6, (flipSide_snd_sides side f₁ k₁ f k₂ hf).2]
      · rw [h7 f hf₁ hf₂, flipSide_of_ne side f₁ k₁ f₂ k₂ hf₁ hf₂]

/-- Exchanging the diagonal twice gives the old pattern of the square with its two faces
interchanged: the first face now has the sides of the old second face, read from the diagonal,
the second face those of the old first face, and the other faces are unchanged. -/
theorem flipSide_flipSide (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) :
    flipSide (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂ =
      fun f k => if f = f₁ then side f₂ (k - k₁ + k₂) else if f = f₂ then side f₁ (k - k₂ + k₁)
        else side f k := by
  refine ((eq_flipSide_iff (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂ hf _).2 ?_).symm
  have e0 : ∀ k l : Fin 3, k - k + l = l := by decide
  have e1 : ∀ k l : Fin 3, k + 1 - k + l = l + 1 := by decide
  have e2 : ∀ k l : Fin 3, k + 2 - k + l = l + 2 := by decide
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [if_true, e0, flipSide_fst side f₁ k₁ f₂ k₂ hf, hd]
  · simp only [if_true, e1, (flipSide_fst_sides side f₁ k₁ f₂ k₂ hf).2]
  · simp only [if_true, e2, (flipSide_snd_sides side f₁ k₁ f₂ k₂ hf).1]
  · simp only [if_neg hf.symm, if_true, e0, flipSide_snd side f₁ k₁ f₂ k₂ hf, hd]
  · simp only [if_neg hf.symm, if_true, e1, (flipSide_snd_sides side f₁ k₁ f₂ k₂ hf).2]
  · simp only [if_neg hf.symm, if_true, e2, (flipSide_fst_sides side f₁ k₁ f₂ k₂ hf).1]
  · intro f h₁ h₂
    funext k
    simp only [if_neg h₁, if_neg h₂, flipSide_of_ne side f₁ k₁ f₂ k₂ h₁ h₂]

/-- Exchanging the diagonal four times gives back the labelling. -/
theorem flipSide_four (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) :
    flipSide (flipSide (flipSide (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂)
      f₁ k₁ f₂ k₂ = side := by
  have hd' : flipSide (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂ f₁ k₁ =
      flipSide (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂ f₂ k₂ := by
    rw [flipSide_fst _ f₁ k₁ f₂ k₂ hf, flipSide_snd _ f₁ k₁ f₂ k₂ hf,
      flipSide_fst side f₁ k₁ f₂ k₂ hf, flipSide_snd side f₁ k₁ f₂ k₂ hf, hd]
  rw [flipSide_flipSide _ f₁ k₁ f₂ k₂ hf hd', flipSide_flipSide side f₁ k₁ f₂ k₂ hf hd]
  have e : ∀ k k₁ k₂ : Fin 3, k - k₁ + k₂ - k₂ + k₁ = k := by decide
  funext f k
  by_cases h₁ : f = f₁
  · subst h₁
    simp only [if_true, if_neg hf.symm, e]
  · by_cases h₂ : f = f₂
    · subst h₂
      simp only [if_true, if_neg h₁, if_neg hf, e]
    · simp only [if_neg h₁, if_neg h₂]

/-- Naming the two faces of the square in the other order gives the same labelling. -/
theorem flipSide_comm : flipSide side f₂ k₂ f₁ k₁ = flipSide side f₁ k₁ f₂ k₂ := by
  by_cases hf : f₁ = f₂
  · subst hf
    rw [flipSide_self, flipSide_self]
  · refine (eq_flipSide_iff side f₁ k₁ f₂ k₂ hf _).2 ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact flipSide_snd side f₂ k₂ f₁ k₁ (Ne.symm hf)
    · exact (flipSide_snd_sides side f₂ k₂ f₁ k₁ (Ne.symm hf)).1
    · exact (flipSide_snd_sides side f₂ k₂ f₁ k₁ (Ne.symm hf)).2
    · exact flipSide_fst side f₂ k₂ f₁ k₁ (Ne.symm hf)
    · exact (flipSide_fst_sides side f₂ k₂ f₁ k₁ (Ne.symm hf)).1
    · exact (flipSide_fst_sides side f₂ k₂ f₁ k₁ (Ne.symm hf)).2
    · exact fun f h₁ h₂ => flipSide_of_ne side f₂ k₂ f₁ k₁ h₂ h₁

/-- The diagonal exchange commutes with a renaming of the edges. -/
theorem flipSide_comp_edge {E' : Type*} (ψ : E → E') :
    flipSide (fun f k => ψ (side f k)) f₁ k₁ f₂ k₂ =
      fun f k => ψ (flipSide side f₁ k₁ f₂ k₂ f k) := by
  funext f k
  simp only [flipSide]
  split_ifs <;> rfl

/-- The diagonal exchange commutes with a renaming of the faces. -/
theorem flipSide_comp_face {F' : Type*} [DecidableEq F'] (φ : F' ≃ F) (g₁ g₂ : F') :
    flipSide (fun g k => side (φ g) k) g₁ k₁ g₂ k₂ =
      fun g k => flipSide side (φ g₁) k₁ (φ g₂) k₂ (φ g) k := by
  funext g k
  simp only [flipSide, φ.apply_eq_iff_eq]

/-- The diagonal exchange commutes with reading the sides of every face from another starting
side: when `side f k` is replaced by `side f (k + c f)`, the places of the diagonal are shifted
in the same way. -/
theorem flipSide_rotate (c : F → Fin 3) :
    flipSide (fun f k => side f (k + c f)) f₁ k₁ f₂ k₂ =
      fun f k => flipSide side f₁ (k₁ + c f₁) f₂ (k₂ + c f₂) f (k + c f) := by
  have e3 : ∀ l c : Fin 3, l + c + 1 = l + 1 + c := by decide
  have e4 : ∀ l c : Fin 3, l + c + 2 = l + 2 + c := by decide
  funext f k
  simp only [flipSide]
  by_cases hf : f₁ = f₂
  · simp only [if_pos hf]
  · simp only [if_neg hf]
    by_cases h₁ : f = f₁
    · subst h₁
      simp only [true_and, hf, false_and, if_false, e3, e4, add_left_inj]
    · by_cases h₂ : f = f₂
      · subst h₂
        simp only [true_and, h₁, false_and, if_false, e3, e4, add_left_inj]
      · simp only [h₁, h₂, false_and, if_false]

end General

/-! ### The other indexing of the two new faces -/

section Turned

variable {F E : Type*} [DecidableEq F] (side : F → Fin 3 → E) (f₁ : F) (k₁ : Fin 3) (f₂ : F)
  (k₂ : Fin 3)

/-- The labelling after the diagonal exchange with the other indexing of the two new faces, the
one of the figure of the source: read counterclockwise from the new diagonal, the face `f₁` has
the sides `i, d, a` and the face `f₂` the sides `i, b, c`. -/
def flipSideTurned : F → Fin 3 → E := fun f k =>
  if f₁ = f₂ then side f k
  else if f = f₁ then ![side f₁ k₁, side f₂ (k₂ + 2), side f₁ (k₁ + 1)] (k - k₁)
  else if f = f₂ then ![side f₂ k₂, side f₁ (k₁ + 2), side f₂ (k₂ + 1)] (k - k₂)
  else side f k

/-- In the square of the figure this indexing gives the faces as the figure names them: `T₁'`
with the sides `λ₁, λ₃, λ₂` and `T₂'` with the sides `λ₁, λ₅, λ₄`. -/
theorem flipSideTurned_figure : flipSideTurned figure 0 0 1 0 = ![![1, 3, 2], ![1, 5, 4]] := by
  decide

/-- The two indexings of the new faces give the same labelling up to exchanging the two faces of
the square: each face of one is the other face of the other, read from the new diagonal.  So the
choice made in `flipSide` of the new triangle that keeps the index `f₁` only names the faces. -/
theorem flipSideTurned_eq (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) :
    flipSideTurned side f₁ k₁ f₂ k₂ = fun f k =>
      if f = f₁ then flipSide side f₁ k₁ f₂ k₂ f₂ (k - k₁ + k₂)
      else if f = f₂ then flipSide side f₁ k₁ f₂ k₂ f₁ (k - k₂ + k₁)
      else flipSide side f₁ k₁ f₂ k₂ f k := by
  have e0 : ∀ k l : Fin 3, k - k + l = l := by decide
  have e1 : ∀ k l : Fin 3, k + 1 - k + l = l + 1 := by decide
  have e2 : ∀ k l : Fin 3, k + 2 - k + l = l + 2 := by decide
  have d0 : ∀ k : Fin 3, k - k = 0 := by decide
  have d1 : ∀ k : Fin 3, k + 1 - k = 1 := by decide
  have d2 : ∀ k : Fin 3, k + 2 - k = 2 := by decide
  funext f k
  simp only [flipSideTurned, if_neg hf]
  by_cases h₁ : f = f₁
  · subst h₁
    simp only [if_true]
    rcases fin_three_cases k₁ k with rfl | rfl | rfl
    · rw [e0, d0, flipSide_snd side f k f₂ k₂ hf, ← hd]
      rfl
    · rw [e1, d1, (flipSide_snd_sides side f k₁ f₂ k₂ hf).1]
      rfl
    · rw [e2, d2, (flipSide_snd_sides side f k₁ f₂ k₂ hf).2]
      rfl
  · simp only [if_neg h₁]
    by_cases h₂ : f = f₂
    · subst h₂
      simp only [if_true]
      rcases fin_three_cases k₂ k with rfl | rfl | rfl
      · rw [e0, d0, flipSide_fst side f₁ k₁ f k hf, hd]
        rfl
      · rw [e1, d1, (flipSide_fst_sides side f₁ k₁ f k₂ hf).1]
        rfl
      · rw [e2, d2, (flipSide_fst_sides side f₁ k₁ f k₂ hf).2]
        rfl
    · simp only [if_neg h₂, flipSide_of_ne side f₁ k₁ f₂ k₂ h₁ h₂]

/-- The two indexings differ by the exchange of the two faces and a rotation of their sides. -/
theorem flipSideTurned_eq_swap (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) :
    flipSideTurned side f₁ k₁ f₂ k₂ = fun f k =>
      flipSide side f₁ k₁ f₂ k₂ (Equiv.swap f₁ f₂ f)
        (k + if f = f₁ then k₂ - k₁ else if f = f₂ then k₁ - k₂ else 0) := by
  have e : ∀ k l m : Fin 3, k - l + m = k + (m - l) := by decide
  rw [flipSideTurned_eq side f₁ k₁ f₂ k₂ hf hd]
  funext f k
  by_cases h₁ : f = f₁
  · subst h₁
    simp only [if_true, Equiv.swap_apply_left, e]
  · by_cases h₂ : f = f₂
    · subst h₂
      simp only [if_neg h₁, if_true, Equiv.swap_apply_right, e]
    · simp only [if_neg h₁, if_neg h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂, add_zero]

/-- The edge form does not see the choice: the two indexings of the new faces have the same
edge form. -/
theorem edgeForm_flipSideTurned [Fintype F] (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂)
    (a b : E → ℤ) :
    edgeForm (flipSideTurned side f₁ k₁ f₂ k₂) a b = edgeForm (flipSide side f₁ k₁ f₂ k₂) a b := by
  rw [flipSideTurned_eq_swap side f₁ k₁ f₂ k₂ hf hd]
  rw [edgeForm_rotate (fun f k => flipSide side f₁ k₁ f₂ k₂ (Equiv.swap f₁ f₂ f) k)
    (fun f => if f = f₁ then k₂ - k₁ else if f = f₂ then k₁ - k₂ else 0) a b]
  exact edgeForm_equiv (flipSide side f₁ k₁ f₂ k₂) (Equiv.swap f₁ f₂) a b

/-- The balanced weights do not see the choice: the two indexings of the new faces have the same
balanced weights. -/
theorem balancedExponents_flipSideTurned (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) :
    balancedExponents (flipSideTurned side f₁ k₁ f₂ k₂) =
      balancedExponents (flipSide side f₁ k₁ f₂ k₂) := by
  have key : ∀ (x : E → ℤ) (s : Fin 3 → E) (c : Fin 3),
      x (s (0 + c)) + x (s (1 + c)) + x (s (2 + c)) = x (s 0) + x (s 1) + x (s 2) := by
    intro x s c
    fin_cases c
    · simp
    · show x (s 1) + x (s 2) + x (s 0) = _
      ring
    · show x (s 2) + x (s 0) + x (s 1) = _
      ring
  rw [flipSideTurned_eq_swap side f₁ k₁ f₂ k₂ hf hd]
  ext x
  constructor
  · intro h f
    have := h (Equiv.swap f₁ f₂ f)
    rw [key x] at this
    rwa [Equiv.swap_apply_self] at this
  · intro h f
    show Even _
    rw [key x]
    exact h (Equiv.swap f₁ f₂ f)

end Turned

/-- On the square, exchanging twice gives the old pattern with the two faces interchanged. -/
theorem flipSide_flipSide_square :
    flipSide (flipSide square 0 2 1 2) 0 2 1 2 = ![![2, 3, 4], ![0, 1, 4]] := by
  decide

end Surface.FlipSanity
