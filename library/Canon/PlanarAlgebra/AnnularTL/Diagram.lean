import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Annular Temperley–Lieb diagrams

An annular Temperley–Lieb diagram from `n` points on the inner circle of an annulus to `p`
points on the outer circle consists of disjoint arcs joining the points in pairs, together with
closed curves around the hole, and none that bounds a disc. Up to isotopy fixing both circles
pointwise it is the same as its preimage in the universal cover, which is a strip: a pairing
without crossings of the lifted points that commutes with the deck translations, together with
the number of closed curves.

The points on one side of the strip are numbered from left to right by `ℤ`, the point with number
`q * n + i` being the lift in the period `q` of the point `i : Fin n`; a circle without points
has no lifts.

## Main definitions

* `AnnularTL.Point n`: lifted marked points of a circle with `n` points.
* `AnnularTL.Diagram n p`: diagrams up to isotopy fixing both circles.
* `AnnularTL.Diagram.adjoint`: the reflection exchanging the two circles.
* `AnnularTL.Diagram.shiftInner`: the inner circle turned, relative to the outer one, by a
  number of marked points; `AnnularTL.Diagram.twist` turns it by whole turns.
-/

namespace AnnularTL

/-- The lifts to the universal cover of `n` marked points on a circle: a period and a point. -/
abbrev Point (n : ℕ) : Type :=
  ℤ × Fin n

namespace Point

variable {n : ℕ}

/-- The number of a lifted point, counted from left to right along the line. -/
def pos (x : Point n) : ℤ :=
  x.1 * n + x.2.val

/-- The deck translation by `c` periods. -/
def translate (c : ℤ) (x : Point n) : Point n :=
  (x.1 + c, x.2)

/-- The point whose number is `c` more than that of `x`. -/
def shift (c : ℤ) (x : Point n) : Point n :=
  ((pos x + c) / n, ⟨((pos x + c) % n).toNat, by
    have h : (0 : ℤ) < n := by exact_mod_cast Fin.pos x.2
    have h₁ := Int.emod_nonneg (pos x + c) h.ne'
    have h₂ := Int.emod_lt_of_pos (pos x + c) h
    omega⟩)

theorem pos_shift (c : ℤ) (x : Point n) : pos (x.shift c) = pos x + c := by
  have h : (0 : ℤ) < n := by exact_mod_cast Fin.pos x.2
  have h₁ := Int.emod_nonneg (pos x + c) h.ne'
  show (pos x + c) / (n : ℤ) * n + (((pos x + c) % (n : ℤ)).toNat : ℤ) = pos x + c
  rw [Int.toNat_of_nonneg h₁]
  exact Int.ediv_mul_add_emod _ _

theorem pos_injective : Function.Injective (pos (n := n)) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  simp only [pos] at h
  have hn : (0 : ℤ) < n := by exact_mod_cast Fin.pos i
  have hi : (i.val : ℤ) < n := by exact_mod_cast i.isLt
  have hj : (j.val : ℤ) < n := by exact_mod_cast j.isLt
  have hab : a = b := by
    rcases lt_trichotomy a b with h' | h' | h'
    · nlinarith
    · exact h'
    · nlinarith
  subst hab
  have : i.val = j.val := by omega
  rw [Fin.ext this]

theorem pos_translate (c : ℤ) (x : Point n) : pos (x.translate c) = pos x + c * n := by
  simp only [pos, translate]
  ring

theorem shift_shift (a b : ℤ) (x : Point n) : (x.shift a).shift b = x.shift (a + b) :=
  pos_injective (by simp only [pos_shift]; ring)

theorem shift_zero (x : Point n) : x.shift 0 = x :=
  pos_injective (by simp only [pos_shift, add_zero])

theorem shift_translate (a c : ℤ) (x : Point n) :
    (x.translate c).shift a = (x.shift a).translate c :=
  pos_injective (by simp only [pos_shift, pos_translate]; ring)

end Point

/-- The boundary points of the strip: the lifts of the inner points and of the outer points. -/
abbrev Boundary (n p : ℕ) : Type :=
  Point n ⊕ Point p

namespace Boundary

variable {n p : ℕ}

/-- The deck translation by `c` periods on both sides of the strip. -/
def translate (c : ℤ) : Boundary n p → Boundary n p :=
  Sum.map (Point.translate c) (Point.translate c)

/-- The order along the boundary of the strip: first the inner line from left to right, then the
outer line from right to left. -/
def Before : Boundary n p → Boundary n p → Prop
  | Sum.inl x, Sum.inl y => x.pos < y.pos
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr x, Sum.inr y => y.pos < x.pos

instance Before.decidable : ∀ x y : Boundary n p, Decidable (Before x y)
  | Sum.inl x, Sum.inl y => inferInstanceAs (Decidable (x.pos < y.pos))
  | Sum.inl _, Sum.inr _ => inferInstanceAs (Decidable True)
  | Sum.inr _, Sum.inl _ => inferInstanceAs (Decidable False)
  | Sum.inr x, Sum.inr y => inferInstanceAs (Decidable (y.pos < x.pos))

/-- The exchange of the two sides reverses the order along the boundary. -/
theorem before_swap {x y : Boundary n p} : Before x.swap y.swap ↔ Before y x := by
  rcases x with x | x <;> rcases y with y | y <;> exact Iff.rfl

/-- The boundary point moved by `c` along the inner line if it lies there. -/
def shiftInner (c : ℤ) : Boundary n p → Boundary n p :=
  Sum.map (Point.shift c) id

theorem shiftInner_shiftInner (a b : ℤ) (x : Boundary n p) :
    shiftInner b (shiftInner a x) = shiftInner (a + b) x := by
  rcases x with x | x
  · exact congrArg Sum.inl (Point.shift_shift a b x)
  · rfl

theorem shiftInner_zero (x : Boundary n p) : shiftInner 0 x = x := by
  rcases x with x | x
  · exact congrArg Sum.inl (Point.shift_zero x)
  · rfl

theorem shiftInner_translate (a c : ℤ) (x : Boundary n p) :
    shiftInner a (translate c x) = translate c (shiftInner a x) := by
  rcases x with x | x
  · exact congrArg Sum.inl (Point.shift_translate a c x)
  · rfl

theorem before_shiftInner (c : ℤ) {x y : Boundary n p} :
    Before (shiftInner c x) (shiftInner c y) ↔ Before x y := by
  rcases x with x | x <;> rcases y with y | y <;>
    simp [Before, shiftInner, Point.pos_shift]

end Boundary

/-- An annular Temperley–Lieb diagram from `n` inner points to `p` outer points, up to isotopy
fixing both circles pointwise. It is recorded in the universal cover: `arc` sends each lifted
boundary point to the other end of its curve, commutes with the deck translations, and no two
curves interlace along the boundary of the strip; `loops` counts the closed curves around the
hole, of which there are none when some curve joins the two circles. No closed curve bounds a
disc. Both numbers of points may be zero.

See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §1: affine diagrams)
Convention: reduced: no trivial circles, traded for `δ` on composing; isotopies fix both circles, full turns being `Diagram.LooselyEquivalent`; any point numbers, shading by `Diagram.IsShaded`; classes given by lifts to the universal cover; point `i` of `n` at angle `2πi/n`, angles increasing to the right. -/
@[ext]
structure Diagram (n p : ℕ) : Type where
  /-- The other end of the curve through a lifted boundary point. -/
  arc : Boundary n p → Boundary n p
  arc_arc : ∀ x, arc (arc x) = x
  arc_ne : ∀ x, arc x ≠ x
  arc_translate : ∀ c x, arc (x.translate c) = (arc x).translate c
  noncrossing : ∀ x y, Boundary.Before x y → Boundary.Before y (arc x) →
    Boundary.Before (arc x) (arc y) → False
  /-- The number of closed curves around the hole. -/
  loops : ℕ
  loops_eq_zero : ∀ x, (arc (Sum.inl x)).isRight → loops = 0

namespace Diagram

variable {n p : ℕ}

/-- The number of curves that join the inner circle to the outer one. -/
def throughCount (D : Diagram n p) : ℕ :=
  (Finset.univ.filter fun i : Fin n => (D.arc (Sum.inl (0, i))).isRight).card

/-- The diagram with radial curves from each inner point to the outer point with the same
number. -/
protected def id (n : ℕ) : Diagram n n where
  arc := Sum.swap
  arc_arc := Sum.swap_swap
  arc_ne x := by rcases x with x | x <;> exact nofun
  arc_translate c x := by rcases x with x | x <;> rfl
  noncrossing x y h₁ h₂ h₃ := by
    rcases x with x | x <;> rcases y with y | y <;>
      simp [Boundary.Before] at h₁ h₂ h₃
    omega
  loops := 0
  loops_eq_zero _ _ := rfl

/-- The reflection of a diagram in the middle circle of the annulus, exchanging the inner and
outer circles and keeping the angle.

See more: jones-annular-structure-subfactors p.7
See more: jones-planar-algebras-i p.108 -/
def adjoint (D : Diagram n p) : Diagram p n where
  arc x := (D.arc x.swap).swap
  arc_arc x := by simp [D.arc_arc]
  arc_ne x h := D.arc_ne x.swap (by simpa using congrArg Sum.swap h)
  arc_translate c x := by
    have e : (Boundary.translate c x).swap = Boundary.translate c x.swap := by
      rcases x with x | x <;> rfl
    rw [e, D.arc_translate]
    rcases D.arc x.swap with y | y <;> rfl
  noncrossing x y h₁ h₂ h₃ := by
    refine D.noncrossing (D.arc y.swap) (D.arc x.swap) ?_ ?_ ?_
    · exact Boundary.before_swap.1 (by simpa using h₃)
    · rw [D.arc_arc]
      exact Boundary.before_swap.1 (by simpa using h₂)
    · rw [D.arc_arc, D.arc_arc]
      exact Boundary.before_swap.2 h₁
  loops := D.loops
  loops_eq_zero x h := by
    rcases hx : D.arc (Sum.inr x) with y | y
    · refine D.loops_eq_zero y ?_
      have := congrArg D.arc hx
      rw [D.arc_arc] at this
      rw [← this]
      rfl
    · simp [hx] at h

/-- The diagram with its inner circle turned relative to the outer one by `c` marked points: the
curve of `D` at the inner point numbered `j + c` ends at the inner point numbered `j`. -/
def shiftInner (c : ℤ) (D : Diagram n p) : Diagram n p where
  arc x := (D.arc (x.shiftInner c)).shiftInner (-c)
  arc_arc x := by
    rw [Boundary.shiftInner_shiftInner, neg_add_cancel, Boundary.shiftInner_zero, D.arc_arc,
      Boundary.shiftInner_shiftInner, add_neg_cancel, Boundary.shiftInner_zero]
  arc_ne x h := D.arc_ne (x.shiftInner c) (by
    have := congrArg (Boundary.shiftInner c) h
    rwa [Boundary.shiftInner_shiftInner, neg_add_cancel, Boundary.shiftInner_zero] at this)
  arc_translate a x := by
    rw [Boundary.shiftInner_translate, D.arc_translate, Boundary.shiftInner_translate]
  noncrossing x y h₁ h₂ h₃ := by
    rw [← Boundary.before_shiftInner c] at h₁ h₂ h₃
    simp only [Boundary.shiftInner_shiftInner, neg_add_cancel, Boundary.shiftInner_zero] at h₂ h₃
    exact D.noncrossing _ _ h₁ h₂ h₃
  loops := D.loops
  loops_eq_zero x h := by
    refine D.loops_eq_zero (x.shift c) ?_
    have e : (Boundary.shiftInner c (Sum.inl x : Boundary n p)) = Sum.inl (x.shift c) := rfl
    rw [e] at h
    rcases hy : D.arc (Sum.inl (x.shift c)) with y | y
    · rw [hy] at h
      exact absurd h nofun
    · rfl

/-- The image of a diagram under the `c`-th power of the Dehn twist: the inner circle makes `c`
whole turns relative to the outer one. -/
def twist (c : ℤ) (D : Diagram n p) : Diagram n p :=
  D.shiftInner (c * n)

/-- Two diagrams are loosely equivalent when one is the image of the other under a power of the
Dehn twist, that is, when an isotopy that may turn the boundary circles through whole turns
carries one to the other.

See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §1) -/
def LooselyEquivalent (D D' : Diagram n p) : Prop :=
  ∃ c : ℤ, D.twist c = D'

/-- The diagram of radial curves turned by `c` marked points: the inner point numbered `j` is
joined to the outer point numbered `j + c`.

See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §1)
Convention: positive `c` moves points forward, from the inner point `j` to the outer point `j + c`, so `c = 2` joins the first inner point to the third outer one. -/
def rotation (n : ℕ) (c : ℤ) : Diagram n n :=
  (Diagram.id n).shiftInner c

/-- The diagram between two circles without points that consists of `e` concentric closed curves
around the hole. -/
def concentric (e : ℕ) : Diagram 0 0 where
  arc x := x
  arc_arc _ := rfl
  arc_ne x := by rcases x with x | x <;> exact x.2.elim0
  arc_translate _ _ := rfl
  noncrossing x := by rcases x with x | x <;> exact x.2.elim0
  loops := e
  loops_eq_zero x := x.2.elim0

end Diagram

end AnnularTL
