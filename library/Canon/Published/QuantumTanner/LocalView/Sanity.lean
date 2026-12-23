/-
Tests for the squares of the left-right Cayley complex and the local views of a word on them.
-/
import Canon.Published.QuantumTanner.LocalView
import Mathlib

/-!
# Tests for local views

* The vertices of a square are joined by two edges with its left label and two with its right one.
* For sets of generators a square is determined by its four vertices.
* The local view at a vertex of a square has there, at the labels of the square, the letter on it,
  and around each vertex there is one square for each pair of labels.
* The four local views in formulas, and values for permutations of three letters and for the cyclic
  group of order five with the generators `±1` and `±2`.
-/

namespace Published.QuantumTanner

namespace LocalViewSanity

section General

variable {G A B F : Type*} [Group G] (α : A → G) (β : B → G)

/-- Property. Two edges of a square have its left label `a`: they join `h` to `α a * h`. -/
theorem corner_left (q : G × A × B) (t : Bool) :
    corner α β q (true, t) = α q.2.1 * corner α β q (false, t) := by
  cases t
  · rfl
  · exact mul_assoc _ _ _

/-- Property. The two other edges of a square have its right label `b`: they join `h` to
`h * β b`. -/
theorem corner_right (q : G × A × B) (s : Bool) :
    corner α β q (s, true) = corner α β q (s, false) * β q.2.2 := by
  cases s <;> rfl

/-- Property. For sets of generators a square is determined by its four vertices. -/
theorem corner_injective {S T : Set G} :
    Function.Injective (corner (G := G) (fun a : S => (a : G)) fun b : T => (b : G)) := by
  rintro ⟨g, a, b⟩ ⟨g', a', b'⟩ h
  obtain rfl : g = g' := congrFun h (false, false)
  obtain rfl : a = a' := Subtype.ext (mul_right_cancel (congrFun h (true, false)))
  obtain rfl : b = b' := Subtype.ext (mul_left_cancel (congrFun h (false, true)))
  rfl

/-- Property. Around each vertex there is one square for each pair of labels. -/
theorem existsUnique_square (s : Bool × Bool) (g : G) (e : A × B) :
    ∃! q : G × A × B, corner α β q s = g ∧ q.2 = e := by
  refine ⟨(cornerEquiv α β s).symm (g, e), ?_, fun q h => ?_⟩
  · have := (cornerEquiv α β s).apply_symm_apply (g, e)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · exact (Equiv.symm_apply_eq _).2 (Prod.ext h.1.symm h.2.symm) |>.symm

/-- Property. The entry of the local view at a vertex of a square, at the labels of this square, is
the letter on this square. -/
theorem localView_corner (x : G × A × B → F) (q : G × A × B) (s : Bool × Bool) :
    localView α β x s (corner α β q s) q.2 = x q :=
  congrArg x ((cornerEquiv α β s).symm_apply_apply q)

/-- Property. The local views at the vertices of the four copies of the group in formulas. -/
theorem localView_apply (x : G × A × B → F) (g : G) (a : A) (b : B) :
    localView α β x (false, false) g (a, b) = x (g, a, b) ∧
      localView α β x (true, false) g (a, b) = x ((α a)⁻¹ * g, a, b) ∧
      localView α β x (false, true) g (a, b) = x (g * (β b)⁻¹, a, b) ∧
      localView α β x (true, true) g (a, b) = x ((α a)⁻¹ * g * (β b)⁻¹, a, b) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Property. A word is determined by its local views at the vertices of one copy of the group. -/
theorem localView_injective (s : Bool × Bool) :
    Function.Injective fun x : G × A × B → F => localView α β x s := by
  intro x y h
  funext q
  rw [← localView_corner α β x q s, ← localView_corner α β y q s]
  exact congrFun (congrFun h _) _

end General

/-- The generator of the example: a rotation of three letters. -/
def rotation : Unit → Equiv.Perm (Fin 3) := fun _ => finRotate 3

/-- The generator of the example on the right: a transposition of three letters. -/
def transposition : Unit → Equiv.Perm (Fin 3) := fun _ => Equiv.swap 0 1

/-- The word of the example: it has on the square `(g, a, b)` the image of `0` under `g`. -/
def image : Equiv.Perm (Fin 3) × Unit × Unit → Fin 3 := fun q => q.1 0

/-- Example. Vertices of squares for permutations of three letters. -/
theorem corner_perm :
    corner rotation transposition (1, (), ()) (true, true) 0 = 2 ∧
      corner rotation transposition (1, (), ()) (true, false) 0 = 1 ∧
      corner rotation rotation (Equiv.swap 0 1, (), ()) (false, true) 0 = 0 ∧
      corner rotation rotation (Equiv.swap 0 1, (), ()) (true, false) 0 = 2 := by
  decide

/-- Example. The local views of the word at four vertices. -/
theorem localView_perm :
    localView rotation rotation image (false, false) (Equiv.swap 0 1) ((), ()) = 1 ∧
      localView rotation rotation image (true, false) (Equiv.swap 0 1) ((), ()) = 0 ∧
      localView rotation rotation image (false, true) (Equiv.swap 0 1) ((), ()) = 2 ∧
      localView rotation transposition image (true, true) (Equiv.swap 1 2) ((), ()) = 1 := by
  decide

/-- The symmetric set of generators `±1` of the cyclic group of order five. -/
def one : Fin 2 → Multiplicative (ZMod 5) := ![.ofAdd 1, .ofAdd (-1)]

/-- The symmetric set of generators `±2` of the cyclic group of order five. -/
def two : Fin 2 → Multiplicative (ZMod 5) := ![.ofAdd 2, .ofAdd (-2)]

/-- The word that has on each square its vertex in the copy `(+, +)` of the cyclic group. -/
def base : Multiplicative (ZMod 5) × Fin 2 × Fin 2 → ZMod 5 := fun q => q.1.toAdd

/-- Example. Two local views of a word for the cyclic group of order five. In the copy `(+, +)` the
four squares around the neutral element have the same letter, in the copy `(-, -)` they have the
four other letters. -/
theorem localView_cyclic :
    (localView one two base (false, false) 1 = fun _ => 0) ∧
      localView one two base (true, true) 1 = fun e => !![2, 1; 4, 3] e.1 e.2 := by
  decide

end LocalViewSanity

end Published.QuantumTanner
