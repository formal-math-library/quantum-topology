/-
Subfactor planar algebras, after V. F. R. Jones, S. Morrison and N. Snyder.
-/
import Canon.PlanarAlgebra.Shaded.Algebra
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Subfactor planar algebras

An element of the space of colour `(s, n)` is read as a map from `n` strands to `n` strands: its
first `n` marked points are the outgoing ones, from left to right, and its last `n` are the
incoming ones, from right to left. Stacking gives the product and joining the strands around
either side gives the left and right traces.

## Main definitions

* `ShadedPlanar.Operations.unit`, `ShadedPlanar.Operations.mul`: the algebra `P (s, n)`.
* `ShadedPlanar.Operations.rightTrace`, `ShadedPlanar.Operations.leftTrace`: the two traces.
* `ShadedPlanar.Operations.incl`: a further strand on the right.
* `ShadedPlanar.IsSubfactor`: subfactor planar algebras.
-/

namespace ShadedPlanar

universe u

variable {ι : Type}

theorem mins_succ (p n : ℕ) :
    (mins p (n + 1) : List (Slice ι)) = Slice.min p :: mins (p + 1) n := by
  simp [mins, List.range_succ_eq_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

theorem maxes_succ (p n : ℕ) :
    (maxes p (n + 1) : List (Slice ι)) = maxes (p + 1) n ++ [Slice.max p] := by
  simp [maxes, List.range_succ_eq_map, Function.comp_def, List.map_reverse, Nat.add_assoc,
    Nat.add_comm 1]

theorem valid_mins (X : ι → Colour) (s : Bool) {p a : ℕ} (h : p ≤ a) (n : ℕ) :
    Valid X s a (mins p n) (a + 2 * n) := by
  induction n generalizing p a with
  | zero => exact rfl
  | succ n ih =>
    rw [mins_succ, show a + 2 * (n + 1) = a + 2 + 2 * n by omega]
    exact ⟨h, ih (show p + 1 ≤ a + 2 by omega)⟩

theorem valid_maxes (X : ι → Colour) (s : Bool) {p a : ℕ} (h : p ≤ a) (n : ℕ) :
    Valid X s (a + 2 * n) (maxes p n) a := by
  induction n generalizing p a with
  | zero => exact rfl
  | succ n ih =>
    rw [maxes_succ, show a + 2 * (n + 1) = a + 2 + 2 * n by omega]
    exact (ih (p := p + 1) (a := a + 2) (by omega)).append ⟨by show p + 2 ≤ a + 2; omega, rfl⟩

theorem discs_nil : discs ([] : List (Slice ι)) = [] :=
  rfl

theorem discs_mins (p n : ℕ) : discs (mins p n : List (Slice ι)) = [] :=
  List.filterMap_eq_nil_iff.2 fun g hg => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hg
    rfl

theorem discs_maxes (p n : ℕ) : discs (maxes p n : List (Slice ι)) = [] :=
  List.filterMap_eq_nil_iff.2 fun g hg => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hg
    rfl

namespace Picture

/-- The tangle without discs and strands in a region of shading `s`: the empty diagram. -/
def empty (s : Bool) : Picture (Empty.elim : Empty → Colour) (s, 0) where
  word := []
  valid := rfl
  nodup := List.nodup_nil
  mem := nofun

/-- The tangle of `n` through strands without discs. -/
def unit (s : Bool) (n : ℕ) : Picture (Empty.elim : Empty → Colour) (s, n) where
  word := mins 0 n
  valid := by simpa using valid_mins Empty.elim s (Nat.le_refl 0) n
  nodup := by simp [discs_mins]
  mem := nofun

/-- The multiplication tangle: the disc `false` above the disc `true`. -/
def mul (s : Bool) (n : ℕ) : Picture (fun _ : Bool => ((s, n) : Colour)) (s, n) where
  word := Slice.disc 0 false :: Slice.disc (2 * n) true :: maxes n n
  valid := by
    refine ⟨⟨Nat.le_refl 0, by simp [shade]⟩, ⟨by simp [Slice.inp, Slice.out],
      by simp [shade]⟩, ?_⟩
    have h := valid_maxes (fun _ : Bool => ((s, n) : Colour)) s (p := n) (a := 2 * n) (by omega) n
    simpa [Slice.inp, Slice.out] using h
  nodup := by simp [discs_cons, discs_maxes, Slice.name?]
  mem i := by cases i <;> simp [discs_cons, Slice.name?]

/-- The tangle which joins the strands of a disc in pairs around its right side. -/
def closeRight (s : Bool) (n : ℕ) : Picture (fun _ : Unit => ((s, n) : Colour)) (s, 0) where
  word := Slice.disc 0 () :: maxes 0 n
  valid := ⟨⟨Nat.le_refl 0, by simp [shade]⟩,
    by simpa [Slice.inp, Slice.out] using
      valid_maxes (fun _ : Unit => ((s, n) : Colour)) s (Nat.le_refl 0) n⟩
  nodup := by simp [discs_cons, discs_maxes, Slice.name?]
  mem _ := by simp [discs_cons, Slice.name?]

/-- The tangle which joins the strands of a disc in pairs around its left side; the outer region is
the one between the last outgoing and the last incoming point. -/
def closeLeft (s : Bool) (n : ℕ) :
    Picture (fun _ : Unit => ((s, n) : Colour)) (shade s n, 0) where
  word := mins 0 n ++ Slice.disc n () :: (maxes 0 n ++ maxes 0 n)
  valid := by
    have h₁ := valid_mins (fun _ : Unit => ((s, n) : Colour)) (shade s n) (Nat.le_refl 0) n
    have h₂ := valid_maxes (fun _ : Unit => ((s, n) : Colour)) (shade s n) (p := 0) (a := 2 * n)
      (by omega) n
    have h₃ := valid_maxes (fun _ : Unit => ((s, n) : Colour)) (shade s n) (Nat.le_refl 0) n
    simp only [Nat.zero_add] at h₁ h₃
    refine h₁.append ⟨⟨by omega, by simp [shade]⟩, ?_⟩
    simpa [Slice.inp, Slice.out] using h₂.append h₃
  nodup := by simp [discs_append, discs_cons, discs_mins, discs_maxes, Slice.name?]
  mem _ := by simp [discs_append, discs_cons, Slice.name?]

/-- The tangle which adds a through strand on the right of a disc. -/
def incl (s : Bool) (n : ℕ) : Picture (fun _ : Unit => ((s, n) : Colour)) (s, n + 1) where
  word := [Slice.disc 0 (), Slice.min n]
  valid := ⟨⟨Nat.le_refl 0, by simp [shade]⟩,
    by simp [Slice.Fits, Slice.inp, Slice.out]; omega,
    by simp [Valid, Slice.inp, Slice.out]; omega⟩
  nodup := by simp [discs_cons, discs_nil, Slice.name?]
  mem _ := by simp [discs_cons, Slice.name?]

/-- The diagram with `m` through strands followed by a cap on the last two outgoing points and a
cup on the last two incoming ones. -/
def capCup (s : Bool) (m : ℕ) : Picture (Empty.elim : Empty → Colour) (s, m + 2) where
  word := mins 0 m ++ [Slice.min m, Slice.min (m + 2)]
  valid := (valid_mins Empty.elim s (Nat.le_refl 0) m).append
    ⟨by show m ≤ 0 + 2 * m; omega, by show m + 2 ≤ 0 + 2 * m - 0 + 2; omega,
      by simp [Valid, Slice.inp, Slice.out]; omega⟩
  nodup := by simp [discs_append, discs_mins, discs_cons, discs_nil, Slice.name?]
  mem := nofun

end Picture

namespace Operations

variable {P : Colour → Type u} (O : Operations P)

/-- The empty diagram with shading `s`, as an element of `P (s, 0)`. -/
def empty (s : Bool) : P (s, 0) :=
  O.act (Picture.empty s) nofun

/-- The unit of `P (s, n)`: the through strands.

See more: jones-penneys-embedding-theorem-finite p.7 -/
def unit (s : Bool) (n : ℕ) : P (s, n) :=
  O.act (Picture.unit s n) nofun

/-- The product of `P (s, n)`: `x` above `y`.

See more: jones-penneys-embedding-theorem-finite p.7
Convention: the first `n` points of an element are its outgoing points, from left to right, and the incoming points of `x` are joined to the outgoing points of `y`. -/
def mul {s : Bool} {n : ℕ} (x y : P (s, n)) : P (s, n) :=
  O.act (Picture.mul s n) fun b => bif b then y else x

/-- Adding one through strand on the right: the inclusion of `P (s, n)` in `P (s, n + 1)`. -/
def incl {s : Bool} {n : ℕ} (x : P (s, n)) : P (s, n + 1) :=
  O.act (Picture.incl s n) fun _ => x

variable [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]

open Classical in
/-- The number `c` such that an element of `P (s, 0)` is `c` times the empty diagram; zero unless
exactly one number has this property. -/
noncomputable def scalar (s : Bool) (x : P (s, 0)) : ℂ :=
  if h : ∃! c : ℂ, c • O.empty s = x then h.exists.choose else 0

/-- The trace of `P (s, n)`: the closed diagram obtained by joining the strands in pairs around the
right, as a multiple of the empty diagram. It is not normalised.

See more: jones-morrison-snyder-index-5 p.12
Convention: the value is zero when the closed diagram is not a unique multiple of the empty diagram, which does not happen when `P (s, 0)` is spanned by a non-zero empty diagram. -/
noncomputable def rightTrace {s : Bool} {n : ℕ} (x : P (s, n)) : ℂ :=
  O.scalar s (O.act (Picture.closeRight s n) fun _ => x)

/-- The trace around the left: the closed diagram obtained by joining the strands in pairs around
the left, as a multiple of the empty diagram of its outer shading. -/
noncomputable def leftTrace {s : Bool} {n : ℕ} (x : P (s, n)) : ℂ :=
  O.scalar (shade s n) (O.act (Picture.closeLeft s n) fun _ => x)

end Operations

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]

/-- A subfactor planar algebra with loop parameter `δ`, in the spherical sense: a shaded planar
∗-algebra with finite-dimensional spaces, whose two spaces without marked points are spanned by
their non-zero empty diagrams, in which contractible loops of either shading count the same
`δ > 0`, which is spherical, and whose trace has `rightTrace (x* x) > 0` for every non-zero
element. These are the planar algebras of extremal subfactors, the only ones that Bisch calls
subfactor planar algebras.

See more: bisch-subfactors-planar-algebras p.4
Convention: subfactor planar algebras are the spherical (extremal) ones: one loop value and equal left and right traces are part of the notion, not options; positivity is asked with unshaded distinguished interval and follows on the other spaces by a through strand on the left. -/
structure IsSubfactor (O : Operations P) (δ : ℝ) : Prop extends IsPlanarStarAlgebra O where
  finiteDimensional : ∀ c, FiniteDimensional ℂ (P c)
  empty_ne_zero : ∀ s, O.empty s ≠ 0
  exists_smul_empty : ∀ (s : Bool) (x : P (s, 0)), ∃ c : ℂ, c • O.empty s = x
  pos_delta : 0 < δ
  loop : HasLoopValue O (δ : ℂ)
  spherical : ∀ (s : Bool) (n : ℕ) (x : P (s, n)), O.leftTrace x = O.rightTrace x
  positive : ∀ (n : ℕ) (x : P (false, n)), x ≠ 0 →
    ∃ r : ℝ, 0 < r ∧ O.rightTrace (O.mul (O.star x) x) = (r : ℂ)

end ShadedPlanar
