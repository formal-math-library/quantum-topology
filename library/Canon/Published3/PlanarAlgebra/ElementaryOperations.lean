/-
The elementary operations of a shaded planar algebra: capping, adding an arc and inserting.
-/
import Canon.PlanarAlgebra.Shaded.Algebra

/-!
# The elementary operations of a shaded planar algebra

A planar tangle in standard form is read upwards, one maximum, one minimum or one input disc at a
time.  Each of these slices is an operation of its own on a planar algebra: a maximum joins two
adjacent marked points of what is below it, a minimum adds an arc between two new adjacent points,
and a disc inserts an element between the strands on its left and those on its right.

## Main definitions

* `Published3.ShadedPlanar.cap O p`: the arc that joins two adjacent marked points;
* `Published3.ShadedPlanar.cup O p hp`: a new arc behind the first `p` marked points;
* `Published3.ShadedPlanar.insert O p hp`: the insertion of an element behind the first `p` marked
  points of another one.
-/

namespace Published3

namespace ShadedPlanar

open _root_.ShadedPlanar

universe u

/-- The shading at the distinguished interval after two adjacent marked points are joined. The
points `p` and `p + 1` lie on one side of the distinguished interval, which stays in its region. The
last point and the first one have it between them; when they are joined, it moves to the next
region. -/
def capShade (s : Bool) {n : ℕ} : Option (Fin n) → Bool
  | some _ => s
  | none => shade s 1

/-- The tangle with one disc, of colour `(s, n + 1)`, two of whose marked points are joined by an
arc, while the other ones go straight up. For `some p` these are the points `p` and `p + 1`, counted
from `0`; for `none` they are the last point and the first one, and the arc passes below the
disc. -/
def capTangle (s : Bool) (n : ℕ) : ∀ p : Option (Fin (2 * n + 1)),
    Picture (fun _ : Unit => ((s, n + 1) : Colour)) (capShade s p, n)
  | some p =>
    { word := [Slice.disc 0 (), Slice.max p]
      valid := ⟨⟨Nat.le_refl 0, by simp [shade, capShade]⟩,
        show p + 2 ≤ 0 - 0 + 2 * (n + 1) by omega,
        show 0 - 0 + 2 * (n + 1) - 2 + 0 = 2 * n by omega⟩
      nodup := List.nodup_singleton _
      mem := fun _ => List.mem_singleton.2 rfl }
  | none =>
    { word := [Slice.min 0, Slice.disc 1 (), Slice.max 0, Slice.max (2 * n)]
      valid := ⟨Nat.le_refl 0, ⟨show 1 ≤ 0 - 0 + 2 by omega, by simp [shade, capShade]⟩,
        show 0 + 2 ≤ 0 - 0 + 2 - 0 + 2 * (n + 1) by omega,
        show 2 * n + 2 ≤ 0 - 0 + 2 - 0 + 2 * (n + 1) - 2 + 0 by omega,
        show 0 - 0 + 2 - 0 + 2 * (n + 1) - 2 + 0 - 2 + 0 = 2 * n by omega⟩
      nodup := List.nodup_singleton _
      mem := fun _ => List.mem_singleton.2 rfl }

/-- The tangle with one disc, of colour `(s, n)`, whose marked points go straight up, and an arc
between two further points, which has the first `p` marked points of the disc on its left. -/
def cupTangle (s : Bool) (n p : ℕ) (hp : p ≤ 2 * n) :
    Picture (fun _ : Unit => ((s, n) : Colour)) (s, n + 1) where
  word := [Slice.disc 0 (), Slice.min p]
  valid := ⟨⟨Nat.le_refl 0, by simp [shade]⟩,
    show p ≤ 0 - 0 + 2 * n by omega, show 0 - 0 + 2 * n - 0 + 2 = 2 * (n + 1) by omega⟩
  nodup := List.nodup_singleton _
  mem _ := List.mem_singleton.2 rfl

/-- The colours of the two discs of an insertion: `false` names the outer disc, of colour `(s, n)`,
and `true` the disc with `2 m` marked points that is inserted behind `p` of its strands. -/
def insertColour (s : Bool) (n m p : ℕ) : Bool → Colour
  | false => (s, n)
  | true => (shade s p, m)

/-- The tangle with two discs, `false` and above it `true`, whose marked points all go straight up;
the second disc has the first `p` strands of the first one on its left and the others on its
right. -/
def insertTangle (s : Bool) (n m p : ℕ) (hp : p ≤ 2 * n) :
    Picture (insertColour s n m p) (s, n + m) where
  word := [Slice.disc 0 false, Slice.disc p true]
  valid := ⟨⟨Nat.le_refl 0, by simp [shade, insertColour]⟩,
    ⟨show p ≤ 0 - 0 + 2 * n by omega, rfl⟩,
    show 0 - 0 + 2 * n - 0 + 2 * m = 2 * (n + m) by omega⟩
  nodup := by simp [discs, Slice.name?]
  mem i := by cases i <;> simp [discs, Slice.name?]

variable {P : Colour → Type u} (O : Operations P) {s : Bool} {n m : ℕ}

/-- **Capping** two adjacent strings of an element of a planar algebra: two adjacent marked points
of the element are joined by an arc. For `some p` these are the points `p` and `p + 1`, counted from
`0` at the distinguished interval; for `none` they are the last point and the first one, on the two
sides of the distinguished interval, which then moves to the next region, of the other shading.

See more: amp-classification-subfactors-index p.6 -/
def cap (p : Option (Fin (2 * n + 1))) (x : P (s, n + 1)) : P (capShade s p, n) :=
  O.act (capTangle s n p) fun _ => x

/-- Adding an **arc** to an element of a planar algebra, between two new adjacent marked points that
come behind the first `p` marked points of the element.

See more: jones-morrison-snyder-index-5 p.15 -/
def cup (p : ℕ) (hp : p ≤ 2 * n) (x : P (s, n)) : P (s, n + 1) :=
  O.act (cupTangle s n p hp) fun _ => x

/-- The **insertion** of an element `y` of a planar algebra into an element `x`: the marked points
of `y` come behind the first `p` marked points of `x` and before the other ones.  The region at the
distinguished interval of `y` is the one behind the first `p` strands of `x`.

See more: standard textbooks -/
def insert (p : ℕ) (hp : p ≤ 2 * n) (x : P (s, n)) (y : P (shade s p, m)) : P (s, n + m) :=
  O.act (insertTangle s n m p hp) fun
    | false => x
    | true => y

end ShadedPlanar

end Published3
