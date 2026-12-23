import Canon.PlanarAlgebra.Shaded.PrincipalGraph
import Canon.PlanarAlgebra.Shaded.TraceForm
import Mathlib.Algebra.DirectSum.Basic

/-!
# The graded algebras of a planar algebra

Let `P` be a planar algebra and `k` a natural number. An element of `P (+, n + k)` is read as a box
with `2 n` strands on top and `k` strands on either side: its first `2 n` marked points are on top,
from left to right, the next `k` on the right side, downwards, and the last `k` on the left side,
upwards. The sum of these spaces over all `n` is an algebra `Gr_k P`: two boxes are put side by
side, the strands between them are joined, and so are, in all possible numbers, neighbouring
strands on top. Its trace is the trace of the component without strands on top. For a subfactor
planar algebra whose loops count more than one, Guionnet, Jones and Shlyakhtenko complete these
algebras to a tower of factors whose planar algebra is `P`.

## Main definitions

* `Published.PlanarAlgebra.GradedBoxes P k`: the graded space of `Gr_k P`.
* `Published.PlanarAlgebra.joinBoxes`: two boxes side by side, with `i` strands joined on top.
* `Published.PlanarAlgebra.gradedMul`: the product of `Gr_k P`.
* `Published.PlanarAlgebra.dagger`: the involution of `Gr_k P`.
* `Published.PlanarAlgebra.gradedTrace`: the trace of `Gr_k P`.
* `Published.PlanarAlgebra.gradedForm`: the inner product of `Gr_k P`.
* `Published.PlanarAlgebra.capTop`: joining the last two strands on top.
* `Published.PlanarAlgebra.gradedExpectation`: the conditional expectation from `Gr_{k+1} P` to
  `Gr_k P`.

## See more

* A. Guionnet, V. F. R. Jones, D. Shlyakhtenko, *Random matrices, free probability, planar
  algebras and subfactors*
* V. F. R. Jones, D. Shlyakhtenko, K. Walker, *An orthogonal approach to the subfactor of a planar
  algebra*
-/

namespace Published.PlanarAlgebra

open ShadedPlanar
open scoped DirectSum

universe u

/-! ### Tangles -/

/-- The tangle which puts the disc `true`, with `2 n` strands on top, on the right of the disc
`false`, with `2 m` strands on top. The `k` strands on the right side of `false` are joined to the
`k` strands on the left side of `true`, and the last `i` strands on top of `false` to the first `i`
strands on top of `true`. -/
def joinPicture (k m n i : ℕ) (hm : i ≤ 2 * m) (hn : i ≤ 2 * n) :
    Picture (fun b : Bool => ((false, (bif b then n else m) + k) : Colour))
      (false, m + n - i + k) where
  word := Slice.disc 0 false :: Slice.disc (2 * m) true ::
    (maxes (2 * m + 2 * n + k) k ++ maxes (2 * m - i) i)
  valid := by
    refine ⟨⟨Nat.le_refl 0, by simp [shade]⟩, ⟨by simp [Slice.inp, Slice.out],
      by simp [shade]⟩, ?_⟩
    have h₁ := valid_maxes (fun b : Bool => ((false, (bif b then n else m) + k) : Colour)) false
      (p := 2 * m + 2 * n + k) (a := 2 * m + 2 * n + 2 * k) (by omega) k
    have h₂ := valid_maxes (fun b : Bool => ((false, (bif b then n else m) + k) : Colour)) false
      (p := 2 * m - i) (a := 2 * (m + n - i + k)) (by omega) i
    have h₃ : 2 * (m + n - i + k) + 2 * i = 2 * m + 2 * n + 2 * k := by omega
    rw [h₃] at h₂
    have h := h₁.append h₂
    convert h using 1
    simp [Slice.inp, Slice.out]
    omega
  nodup := by simp [discs_cons, discs_append, discs_maxes, Slice.name?]
  mem b := by cases b <;> simp [discs_cons, Slice.name?]

/-- The tangle which leads the first `2 k` strands of a disc around its left side and below it to
its right side. -/
def turnPicture (k n : ℕ) :
    Picture (fun _ : Unit => ((false, n + k) : Colour)) (false, n + k) where
  word := mins 0 (2 * k) ++ Slice.disc (2 * k) () :: maxes 0 (2 * k)
  valid := by
    have h₁ := valid_mins (fun _ : Unit => ((false, n + k) : Colour)) false (Nat.le_refl 0) (2 * k)
    have h₂ := valid_maxes (fun _ : Unit => ((false, n + k) : Colour)) false (p := 0)
      (a := 2 * (n + k)) (by omega) (2 * k)
    refine h₁.append ⟨⟨by omega, by simp [shade]⟩, ?_⟩
    convert h₂ using 1
    simp [Slice.inp, Slice.out]
    omega
  nodup := by simp [discs_append, discs_cons, discs_mins, discs_maxes, Slice.name?]
  mem _ := by simp [discs_append, discs_cons, Slice.name?]

/-- The tangle which joins the last two of the `2 n + 2` strands on top of a disc. -/
def capPicture (k n : ℕ) :
    Picture (fun _ : Unit => ((false, n + 1 + k) : Colour)) (false, n + k) where
  word := [Slice.disc 0 (), Slice.max (2 * n)]
  valid := ⟨⟨Nat.le_refl 0, by simp [shade]⟩, by simp [Slice.Fits, Slice.inp, Slice.out]; omega,
    by simp [Valid, Slice.inp, Slice.out]; omega⟩
  nodup := by simp [discs_cons, discs_nil, Slice.name?]
  mem _ := by simp [discs_cons, Slice.name?]

/-- The tangle which joins the lowest strand on the right side of a disc to the lowest strand on its
left side. -/
def closePicture (k n : ℕ) :
    Picture (fun _ : Unit => ((false, n + (k + 1)) : Colour)) (false, n + k) where
  word := [Slice.disc 0 (), Slice.max (2 * n + k)]
  valid := ⟨⟨Nat.le_refl 0, by simp [shade]⟩, by simp [Slice.Fits, Slice.inp, Slice.out]; omega,
    by simp [Valid, Slice.inp, Slice.out]; omega⟩
  nodup := by simp [discs_cons, discs_nil, Slice.name?]
  mem _ := by simp [discs_cons, Slice.name?]

/-! ### The graded algebra -/

/-- The graded space of `Gr_k P`, the sum of the spaces `P (+, n)` with `n ≥ k`. The component of
degree `n` is `P (+, n + k)`, whose elements are boxes with `2 n` strands on top and `k` strands on
either side.

See more: gjs-random-matrices-free p.9 -/
abbrev GradedBoxes (P : Colour → Type u) [∀ c, AddCommGroup (P c)] (k : ℕ) : Type u :=
  ⨁ n : ℕ, P (false, n + k)

variable {P : Colour → Type u}

/-- The boxes `x` and `y` side by side, `x` on the left. The `k` strands between them are joined,
and so are the last `i` strands on top of `x` and the first `i` strands on top of `y`.

See more: gjs-random-matrices-free p.9
Convention: the product of the source is the case `i = 0`; the other cases are the further terms of the product of Jones, Shlyakhtenko and Walker. -/
def joinBoxes (O : Operations P) {k m n : ℕ} (i : ℕ) (hm : i ≤ 2 * m) (hn : i ≤ 2 * n)
    (x : P (false, m + k)) (y : P (false, n + k)) : P (false, m + n - i + k) :=
  O.act (joinPicture k m n i hm hn) fun
    | false => x
    | true => y

variable [∀ c, AddCommGroup (P c)]

open Classical in
/-- The product of `Gr_k P`. The product of a box with `2 m` strands on top and one with `2 n`
strands on top is the sum, over all `i` from `0` to `2 min(m, n)`, of the two boxes side by side
with `i` strands joined on top.

See more: standard notion (Jones, Shlyakhtenko and Walker, An orthogonal approach to the subfactor of a planar algebra) -/
noncomputable def gradedMul (O : Operations P) {k : ℕ} (a b : GradedBoxes P k) :
    GradedBoxes P k :=
  DFinsupp.sum a fun m x => DFinsupp.sum b fun n y => ∑ i : Fin (2 * min m n + 1),
    DirectSum.of (fun n => P (false, n + k)) (m + n - i)
      (joinBoxes O i (by omega) (by omega) x y)

open Classical in
/-- The involution of `Gr_k P`: a box is reflected in a vertical line, with its strands on top, on
the right and on the left, so that the two sides are exchanged.

See more: gjs-random-matrices-free p.10 -/
noncomputable def dagger (O : Operations P) {k : ℕ} (a : GradedBoxes P k) : GradedBoxes P k :=
  DFinsupp.sum a fun n x => DirectSum.of (fun n => P (false, n + k)) n
    (O.act (turnPicture k n) fun _ => O.star x)

open Classical in
/-- The map of `Gr_k P` which joins the last two strands on top of a box; it is zero on the boxes
without strands on top.

See more: standard textbooks -/
noncomputable def capTop (O : Operations P) {k : ℕ} (a : GradedBoxes P k) : GradedBoxes P k :=
  DFinsupp.sum a fun
    | 0, _ => 0
    | n + 1, x => DirectSum.of (fun n => P (false, n + k)) n (O.act (capPicture k n) fun _ => x)

variable [∀ c, Module ℂ (P c)]

/-- The trace of `Gr_k P`: the trace of the component without strands on top, normalised to be `1`
on the unit.

See more: standard notion (Jones, Shlyakhtenko and Walker, An orthogonal approach to the subfactor of a planar algebra)
Convention: for loops with a non-zero value; division by the value `0` gives `0`. -/
noncomputable def gradedTrace (O : Operations P) {k : ℕ} (a : GradedBoxes P k) : ℂ :=
  O.loopParameter⁻¹ ^ k * O.rightTrace (a 0)

open Classical in
/-- The inner product of `Gr_k P`: components of different degrees are orthogonal, and on one
component it is the trace form, normalised to be `1` on the unit.

See more: standard notion (Jones, Shlyakhtenko and Walker, An orthogonal approach to the subfactor of a planar algebra)
Convention: linear in the first argument. For loops with a non-zero value; division by the value `0` gives `0`. -/
noncomputable def gradedForm (O : Operations P) {k : ℕ} (a b : GradedBoxes P k) : ℂ :=
  O.loopParameter⁻¹ ^ k * DFinsupp.sum a fun n x => O.traceForm x (b n)

open Classical in
/-- The conditional expectation from `Gr_{k+1} P` to `Gr_k P`: the lowest strands on the two sides
of a box are joined below it, and the result is divided by the value of a loop.

See more: gjs-random-matrices-free p.37
Convention: for loops with a non-zero value; division by the value `0` gives `0`. -/
noncomputable def gradedExpectation (O : Operations P) {k : ℕ} (a : GradedBoxes P (k + 1)) :
    GradedBoxes P k :=
  DFinsupp.sum a fun n x => DirectSum.of (fun n => P (false, n + k)) n
    (O.loopParameter⁻¹ • O.act (closePicture k n) fun _ => x)

end Published.PlanarAlgebra
