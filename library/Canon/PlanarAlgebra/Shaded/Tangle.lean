/-
Shaded planar tangles in standard form, after V. F. R. Jones and D. Penneys.
-/
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Sigma.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Relation

/-!
# Shaded planar tangles in standard form

A shaded planar tangle in standard form has horizontal rectangles as discs. All marked points of
a disc lie on its top edge, its distinguished interval is its left edge, and the strings have
finitely many maxima and minima, at distinct heights which also avoid the discs. Scanning such a
picture upwards gives a list of slices, each with one minimum, one maximum or one input disc,
placed at a horizontal position counted by the strands on its left.

Both shadings are allowed at the distinguished interval of every disc, so a colour is a pair of a
shading and half the number of marked points.

## Main definitions

* `ShadedPlanar.Picture`: shaded planar tangles in standard form.
* `ShadedPlanar.Isotopic`: planar isotopy of tangles in standard form.
* `ShadedPlanar.Picture.glue`: gluing tangles into all input discs.
* `ShadedPlanar.Picture.mirror`: the mirror image of a tangle.
-/

namespace ShadedPlanar

/-- The colour of a disc: whether the region at its distinguished interval is shaded, and half
the number of its marked points. Thus `(false, k)` is `(k, +)` and `(true, k)` is `(k, -)`.

See more: jones-morrison-snyder-index-5 p.12 -/
abbrev Colour : Type :=
  Bool × ℕ

/-- A slice of a picture: a local minimum (`Slice.min`), a local maximum (`Slice.max`) or an input
disc with its name (`Slice.disc`), together with the number of strands on its left. -/
def Slice (ι : Type) : Type :=
  ℕ × (Bool ⊕ ι)

variable {ι κ J : Type}

namespace Slice

/-- A slice with a local minimum. -/
@[match_pattern]
def min (p : ℕ) : Slice ι :=
  (p, Sum.inl false)

/-- A slice with a local maximum. -/
@[match_pattern]
def max (p : ℕ) : Slice ι :=
  (p, Sum.inl true)

/-- A slice with an input disc. -/
@[match_pattern]
def disc (p : ℕ) (i : ι) : Slice ι :=
  (p, Sum.inr i)

/-- Every slice is a minimum, a maximum or a disc. -/
@[cases_eliminator, induction_eliminator]
def casesSlice {motive : Slice ι → Sort*} (g : Slice ι) (min : ∀ p, motive (Slice.min p))
    (max : ∀ p, motive (Slice.max p)) (disc : ∀ p i, motive (Slice.disc p i)) : motive g :=
  match g with
  | (p, Sum.inl false) => min p
  | (p, Sum.inl true) => max p
  | (p, Sum.inr i) => disc p i

@[simp]
theorem min_inj {p q : ℕ} : (min p : Slice ι) = min q ↔ p = q :=
  ⟨fun h => congrArg Prod.fst h, fun h => h ▸ rfl⟩

@[simp]
theorem max_inj {p q : ℕ} : (max p : Slice ι) = max q ↔ p = q :=
  ⟨fun h => congrArg Prod.fst h, fun h => h ▸ rfl⟩

@[simp]
theorem disc_inj {p q : ℕ} {i j : ι} : disc p i = disc q j ↔ p = q ∧ i = j :=
  ⟨fun h => ⟨congrArg Prod.fst h, Sum.inr.inj (congrArg Prod.snd h)⟩,
    fun h => h.1 ▸ h.2 ▸ rfl⟩

@[simp]
theorem min_ne_max {p q : ℕ} : (min p : Slice ι) ≠ max q := nofun

@[simp]
theorem max_ne_min {p q : ℕ} : (max p : Slice ι) ≠ min q := nofun

@[simp]
theorem min_ne_disc {p q : ℕ} {j : ι} : (min p : Slice ι) ≠ disc q j := nofun

@[simp]
theorem disc_ne_min {p q : ℕ} {j : ι} : disc q j ≠ (min p : Slice ι) := nofun

@[simp]
theorem max_ne_disc {p q : ℕ} {j : ι} : (max p : Slice ι) ≠ disc q j := nofun

@[simp]
theorem disc_ne_max {p q : ℕ} {j : ι} : disc q j ≠ (max p : Slice ι) := nofun

end Slice

/-- The shading of the region with `p` strands on its left when the far-left region has shading
`s`: the shading changes across each strand. -/
def shade (s : Bool) (p : ℕ) : Bool :=
  s ^^ p.bodd

namespace Slice

/-- The number of strands on the left of a slice. -/
def pos : Slice ι → ℕ
  | min p => p
  | max p => p
  | disc p _ => p

/-- The slice at another horizontal position. -/
def setPos : Slice ι → ℕ → Slice ι
  | min _, q => min q
  | max _, q => max q
  | disc _ i, q => disc q i

/-- The slice moved `n` strands to the right. -/
def shift (n : ℕ) (g : Slice ι) : Slice ι :=
  g.setPos (n + g.pos)

/-- The slice with its disc renamed. -/
def map (f : ι → κ) : Slice ι → Slice κ
  | min p => min p
  | max p => max p
  | disc p i => disc p (f i)

/-- The number of strands entering a slice from below. -/
def inp : Slice ι → ℕ
  | min _ => 0
  | max _ => 2
  | disc _ _ => 0

/-- The number of strands leaving a slice upwards, when the disc `i` has colour `X i`. -/
def out (X : ι → Colour) : Slice ι → ℕ
  | min _ => 2
  | max _ => 0
  | disc _ i => 2 * (X i).2

/-- The name of the disc of a slice, if it holds one. -/
def name? : Slice ι → Option ι
  | disc _ i => some i
  | _ => none

/-- A slice fits above a row of `c` strands when its position is in that row and, for a disc, the
region around the disc has the shading that its colour asks for. -/
def Fits (X : ι → Colour) (s : Bool) (c : ℕ) : Slice ι → Prop
  | min p => p ≤ c
  | max p => p + 2 ≤ c
  | disc p i => p ≤ c ∧ shade s p = (X i).1

/-- The mirror image of a slice in a row of `c` strands. -/
def mirror (c : ℕ) : Slice ι → Slice ι
  | min p => min (c - p)
  | max p => max (c - (p + 2))
  | disc p i => disc (c - p) i

end Slice

/-- `Valid X s a w b`: the slices of `w`, read upwards, fit one above the other, starting from `a`
strands and ending with `b`, the far-left region having shading `s`. -/
def Valid (X : ι → Colour) (s : Bool) : ℕ → List (Slice ι) → ℕ → Prop
  | a, [], b => a = b
  | a, g :: w, b => g.Fits X s a ∧ Valid X s (a - g.inp + g.out X) w b

instance Slice.decidableFits (X : ι → Colour) (s : Bool) (c : ℕ) (g : Slice ι) :
    Decidable (g.Fits X s c) := by
  cases g <;> unfold Slice.Fits <;> infer_instance

instance decidableValid (X : ι → Colour) (s : Bool) :
    (a : ℕ) → (w : List (Slice ι)) → (b : ℕ) → Decidable (Valid X s a w b)
  | a, [], b => by unfold Valid; infer_instance
  | a, g :: w, b => by
    unfold Valid
    exact @instDecidableAnd _ _ _ (decidableValid X s _ w b)

/-- The names of the discs of a list of slices, in the order in which they are met. -/
def discs (w : List (Slice ι)) : List ι :=
  w.filterMap Slice.name?

/-- A shaded planar tangle in standard form, with input discs named by `ι` of colours `X i` and
output disc of colour `Y`: a list of slices, read upwards, which starts from no strand, ends with
the `2 * Y.2` strands arriving at the output disc, has far-left shading `Y.1`, and contains every
input disc exactly once.

See more: jones-penneys-embedding-theorem-finite p.7
See more: jones-planar-algebras-i p.2
Convention: a distinguished interval may be in a shaded or an unshaded region; all marked points of every disc are on its top edge and their order from left to right is the clockwise order from the distinguished interval. -/
structure Picture (X : ι → Colour) (Y : Colour) : Type where
  /-- The slices, read upwards. -/
  word : List (Slice ι)
  valid : Valid X Y.1 0 word (2 * Y.2)
  nodup : (discs word).Nodup
  mem : ∀ i, i ∈ discs word

/-- Nested minima, the outermost one first, with `p` strands on their left. -/
def mins (p n : ℕ) : List (Slice ι) :=
  (List.range n).map fun t => Slice.min (p + t)

/-- Nested maxima, the innermost one first; the last one has `p` strands on its left. -/
def maxes (p n : ℕ) : List (Slice ι) :=
  (List.range n).reverse.map fun t => Slice.max (p + t)

/-- The two zigzags: a minimum and a maximum sharing one leg, on either side. -/
def Zigzag (l : List (Slice ι)) : Prop :=
  ∃ p : ℕ, l = [Slice.min p, Slice.max (p + 1)] ∨ l = [Slice.min (p + 1), Slice.max p]

/-- Exchange of heights: a slice `g` and a slice `h` above it which lies `d` strands to the right
of `g`. -/
def Exchange (X : ι → Colour) (l l' : List (Slice ι)) : Prop :=
  ∃ (g h : Slice ι) (d : ℕ),
    l = [g, h.setPos (g.pos + g.out X + d)] ∧ l' = [h.setPos (g.pos + g.inp + d), g]

/-- A full turn of one disc, in either direction: all its strands go once around it. -/
def Turn (X : ι → Colour) (l l' : List (Slice ι)) : Prop :=
  ∃ (p : ℕ) (i : ι), l = [Slice.disc p i] ∧
    (l' = mins p (2 * (X i).2) ++
        Slice.disc (p + 2 * (X i).2) i :: maxes (p + 2 * (X i).2) (2 * (X i).2) ∨
      l' = mins p (2 * (X i).2) ++
        Slice.disc (p + 2 * (X i).2) i :: maxes p (2 * (X i).2))

/-- One elementary move inside a list of slices. -/
def Step (X : ι → Colour) (w w' : List (Slice ι)) : Prop :=
  ∃ u v l l' : List (Slice ι), w = u ++ l ++ v ∧ w' = u ++ l' ++ v ∧
    ((Zigzag l ∧ l' = []) ∨ Exchange X l l' ∨ Turn X l l')

/-- Planar isotopy of shaded planar tangles in standard form.

See more: jones-penneys-embedding-theorem-finite p.7
Convention: isotopy of standard forms is the equivalence generated by straightening a zigzag, exchanging the heights of two slices that lie side by side and turning one disc once around, all through tangles in standard form. -/
def Isotopic {X : ι → Colour} {Y : Colour} : Picture X Y → Picture X Y → Prop :=
  Relation.EqvGen fun T T' => Step X T.word T'.word

/-! ### Operations on pictures -/

theorem shade_add (s : Bool) (p q : ℕ) : shade s (p + q) = shade (shade s p) q := by
  simp [shade, Nat.bodd_add]

theorem shade_two_mul (s : Bool) (k : ℕ) : shade s (2 * k) = s := by
  simp [shade]

theorem Slice.Fits.inp_le {X : ι → Colour} {s : Bool} {c : ℕ} {g : Slice ι}
    (h : g.Fits X s c) : g.inp ≤ c := by
  cases g with
  | min p => exact Nat.zero_le c
  | max p => exact le_trans (Nat.le_add_left 2 p) h
  | disc p i => exact Nat.zero_le c

theorem Valid.append {X : ι → Colour} {s : Bool} {a b c : ℕ} {w w' : List (Slice ι)}
    (h : Valid X s a w b) (h' : Valid X s b w' c) : Valid X s a (w ++ w') c := by
  induction w generalizing a with
  | nil => cases h; exact h'
  | cons g w ih => exact ⟨h.1, ih h.2⟩

/-- A valid list of slices with renamed discs, moved `p` strands to the right and with `r` further
strands on its right, is valid. -/
theorem Valid.map_shift {X : ι → Colour} {X' : κ → Colour} {f : ι → κ}
    (hf : ∀ i, X' (f i) = X i) {s s₀ : Bool} {a b : ℕ} {w : List (Slice ι)}
    (h : Valid X s₀ a w b) (p r : ℕ) (hs : shade s p = s₀) :
    Valid X' s (p + a + r) (w.map fun g => (g.map f).shift p) (p + b + r) := by
  induction w generalizing a with
  | nil => cases h; rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    have hle := hg.inp_le
    have e₁ : ((g.map f).shift p).inp = g.inp := by cases g <;> rfl
    have e₂ : ((g.map f).shift p).out X' = g.out X := by
      cases g <;> simp [Slice.map, Slice.shift, Slice.setPos, Slice.out, hf]
    refine ⟨?_, ?_⟩
    · cases g with
      | min q =>
        have hq : q ≤ a := hg
        show p + q ≤ p + a + r
        omega
      | max q =>
        have hq : q + 2 ≤ a := hg
        show p + q + 2 ≤ p + a + r
        omega
      | disc q i =>
        have hq : q ≤ a ∧ shade s₀ q = (X i).1 := hg
        show p + q ≤ p + a + r ∧ shade s (p + q) = (X' (f i)).1
        refine ⟨by omega, ?_⟩
        rw [shade_add, hs, hf]
        exact hq.2
    · show Valid X' s (p + a + r - ((g.map f).shift p).inp + ((g.map f).shift p).out X')
        (w.map fun g => (g.map f).shift p) (p + b + r)
      rw [e₁, e₂, show p + a + r - g.inp + g.out X = p + (a - g.inp + g.out X) + r by omega]
      exact ih hw

theorem discs_append (w w' : List (Slice ι)) : discs (w ++ w') = discs w ++ discs w' :=
  List.filterMap_append

theorem discs_cons (g : Slice ι) (w : List (Slice ι)) :
    discs (g :: w) = g.name?.toList ++ discs w := by
  cases g <;> rfl

theorem discs_map_shift (f : ι → κ) (p : ℕ) (w : List (Slice ι)) :
    discs (w.map fun g => (g.map f).shift p) = (discs w).map f := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons, discs_cons, discs_cons, List.map_append, ih]
    cases g <;> rfl

/-- The tangle with one disc of colour `c` in place: all its strands go straight up to the output
disc. It is the identity tangle of `c`. -/
def Picture.one (c : Colour) : Picture (fun _ : Unit => c) c where
  word := [Slice.disc 0 ()]
  valid := ⟨⟨Nat.le_refl 0, by simp [shade]⟩, by simp [Valid, Slice.inp, Slice.out]⟩
  nodup := List.nodup_singleton _
  mem _ := List.mem_singleton.2 rfl

/-- A tangle with its discs renamed along a bijection: the disc `e i` of `T` is the disc `i` of
`T.relabel e`. -/
def Picture.relabel {X : κ → Colour} {Y : Colour} (T : Picture X Y) (e : ι ≃ κ) :
    Picture (X ∘ e) Y where
  word := T.word.map fun g => (g.map e.symm).shift 0
  valid := by
    have h := T.valid.map_shift (X' := X ∘ e) (f := e.symm) (s := Y.1)
      (fun i => by simp) 0 0 (by simp [shade])
    simpa using h
  nodup := by
    rw [discs_map_shift]
    exact T.nodup.map e.symm.injective
  mem i := by
    rw [discs_map_shift]
    exact List.mem_map.2 ⟨e i, T.mem _, e.symm_apply_apply i⟩

/-- The list of slices obtained by replacing every disc `j` of `w` by the list `z j` moved to the
position of the disc, its disc `i` getting the name `⟨j, i⟩`. -/
def glueWord {I : J → Type} (z : ∀ j, List (Slice (I j))) (w : List (Slice J)) :
    List (Slice (Σ j, I j)) :=
  w.flatMap fun
    | Slice.min p => [Slice.min p]
    | Slice.max p => [Slice.max p]
    | Slice.disc p j => (z j).map fun g => (g.map (Sigma.mk j)).shift p

theorem valid_glueWord {I : J → Type} {X : ∀ j, I j → Colour} {Y : J → Colour}
    (S : ∀ j, Picture (X j) (Y j)) {s : Bool} {a b : ℕ} {w : List (Slice J)}
    (h : Valid Y s a w b) :
    Valid (fun q : Σ j, I j => X q.1 q.2) s a (glueWord (fun j => (S j).word) w) b := by
  induction w generalizing a with
  | nil => exact h
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    simp only [glueWord, List.flatMap_cons]
    cases g with
    | min p => exact ⟨hg, ih hw⟩
    | max p => exact ⟨hg, ih hw⟩
    | disc p j =>
      have hp : p ≤ a ∧ shade s p = (Y j).1 := hg
      have h₁ := (S j).valid.map_shift (X' := fun q : Σ j, I j => X q.1 q.2)
        (f := Sigma.mk j) (fun _ => rfl) p (a - p) hp.2
      rw [show p + 0 + (a - p) = a by omega] at h₁
      have hw' : Valid Y s (a + 2 * (Y j).2) w b := hw
      rw [show a + 2 * (Y j).2 = p + 2 * (Y j).2 + (a - p) by omega] at hw'
      exact h₁.append (ih hw')

theorem discs_glueWord {I : J → Type} (z : ∀ j, List (Slice (I j))) (w : List (Slice J)) :
    discs (glueWord z w) = (discs w).flatMap fun j => (discs (z j)).map (Sigma.mk j) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    simp only [glueWord, List.flatMap_cons] at ih ⊢
    rw [discs_append, ih]
    cases g with
    | min p => rfl
    | max p => rfl
    | disc p j =>
      rw [discs_map_shift]
      show _ = (j :: discs w).flatMap _
      rw [List.flatMap_cons]

/-- Gluing: every input disc `j` of `T` is replaced by the tangle `S j`, whose output disc has the
colour of that disc; the input discs of the result are the pairs `⟨j, i⟩`.

See more: jones-planar-algebras-i p.3
Convention: all input discs are filled at once; filling a single disc is the case where the other tangles are identity tangles. -/
def Picture.glue {I : J → Type} {X : ∀ j, I j → Colour} {Y : J → Colour} {Z : Colour}
    (T : Picture Y Z) (S : ∀ j, Picture (X j) (Y j)) :
    Picture (fun q : Σ j, I j => X q.1 q.2) Z where
  word := glueWord (fun j => (S j).word) T.word
  valid := valid_glueWord S T.valid
  nodup := by
    rw [discs_glueWord, List.nodup_flatMap]
    refine ⟨fun j _ => (S j).nodup.map sigma_mk_injective,
      T.nodup.imp fun {j₁ j₂} hne k h₁ h₂ => ?_⟩
    obtain ⟨i₁, -, rfl⟩ := List.mem_map.1 h₁
    obtain ⟨i₂, -, e⟩ := List.mem_map.1 h₂
    exact hne (congrArg Sigma.fst e).symm
  mem q := by
    rw [discs_glueWord, List.mem_flatMap]
    exact ⟨q.1, T.mem _, List.mem_map.2 ⟨q.2, (S q.1).mem _, rfl⟩⟩

/-- The mirror image of a list of slices which starts from `a` strands. -/
def mirrorWord (X : ι → Colour) : ℕ → List (Slice ι) → List (Slice ι)
  | _, [] => []
  | a, g :: w => g.mirror a :: mirrorWord X (a - g.inp + g.out X) w

theorem valid_mirrorWord {X : ι → Colour} {s : Bool} {a b : ℕ} {w : List (Slice ι)}
    (h : Valid X s a w b) (ha : a.bodd = false) : Valid X s a (mirrorWord X a w) b := by
  induction w generalizing a with
  | nil => exact h
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    have hle := hg.inp_le
    have e₁ : (g.mirror a).inp = g.inp := by cases g <;> rfl
    have e₂ : (g.mirror a).out X = g.out X := by cases g <;> rfl
    have hpar : (a - g.inp + g.out X).bodd = false := by
      have h₁ : (a - g.inp + g.inp).bodd = false := by rw [Nat.sub_add_cancel hle]; exact ha
      have hin : g.inp.bodd = false := by cases g <;> simp [Slice.inp, Nat.bodd_succ]
      have hout : (g.out X).bodd = false := by cases g <;> simp [Slice.out]
      rw [Nat.bodd_add, hin] at h₁
      rw [Nat.bodd_add, hout]
      simpa using h₁
    refine ⟨?_, ?_⟩
    · cases g with
      | min p =>
        show a - p ≤ a
        omega
      | max p =>
        have hp : p + 2 ≤ a := hg
        show a - (p + 2) + 2 ≤ a
        omega
      | disc p i =>
        have hp : p ≤ a ∧ shade s p = (X i).1 := hg
        show a - p ≤ a ∧ shade s (a - p) = (X i).1
        refine ⟨Nat.sub_le a p, ?_⟩
        have h₁ : (a - p + p).bodd = false := by rw [Nat.sub_add_cancel hp.1]; exact ha
        have h₂ : (a - p).bodd = p.bodd := by
          rw [Nat.bodd_add] at h₁
          revert h₁
          cases (a - p).bodd <;> cases p.bodd <;> simp
        simpa [shade, h₂] using hp.2
    · show Valid X s (a - (g.mirror a).inp + (g.mirror a).out X)
        (mirrorWord X (a - g.inp + g.out X) w) b
      rw [e₁, e₂]
      exact ih hw hpar

theorem discs_mirrorWord (X : ι → Colour) (a : ℕ) (w : List (Slice ι)) :
    discs (mirrorWord X a w) = discs w := by
  induction w generalizing a with
  | nil => rfl
  | cons g w ih =>
    rw [mirrorWord, discs_cons, discs_cons, ih]
    cases g <;> rfl

/-- The mirror image of a tangle: it is reflected left to right, so that it stays in standard form;
the distinguished interval of every disc, now its right edge, slides underneath to the left edge
in the same region. The marked points of every disc are met in the opposite order and every
colour is kept.

See more: jones-penneys-embedding-theorem-finite p.21
Convention: the reflection is in a vertical line, so the colour of a disc, read at its distinguished interval, is unchanged. -/
def Picture.mirror {X : ι → Colour} {Y : Colour} (T : Picture X Y) : Picture X Y where
  word := mirrorWord X 0 T.word
  valid := valid_mirrorWord T.valid rfl
  nodup := by rw [discs_mirrorWord]; exact T.nodup
  mem i := by rw [discs_mirrorWord]; exact T.mem i

end ShadedPlanar
